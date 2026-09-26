//! Specifications and lemmas for formatting types into strings.
//!
//! ## `Display` and `Debug` support
//!
//! Currently. `vstd::std_specs::fmt` provides callability specifications for Rust's 
//! `format!` and `format_args!` macros.
//!
//! However, there remain gaps for fully specifying the results of the formatting operation:
//! - Specifying the formatting traits (e.g., `Display`, `Binary`) relies on 
//!   modeling `fmt::Formatter` and its methods, which are not done yet
//! - Specifying the format string relies on modeling `fmt::Arguments` and parsing 
//!   at verification time, which does not have a simple solution right now
//!
//! As a result, all standard format traits and methods/macros are under-specified 
//! w.r.t. to the result. That is, Verus recognizes:
//! ```rust
//! format!("{}, {:?}", 42i8, vec![32u16]);
//! ```
//! but it is currently not possible to prove anything about the results, even the most 
//! obvious facts like `format!("abc")@ == "abc"@`. Further, it is impossible to implement 
//! formatting traits on custom types without using external code.
//! 
//! Until the aforementioned gaps are somehow closed, Verge's formatting specs remain 
//! distinctively useful for reasoning about the formatting results and also verifying
//! custom format implementation.
//! It is advised that users stick to Verge's `fmt` specs until further progress in vstd.
//! 
//! In summary, here are the current YES-and-NOs regarding the formatting operation:
//! **YES**:
//! - using `#[derive(Debug)]` to introduce new `Debug` types
//! - (vstd) formatting built-in values with `format!`, or custom `Debug`/`Display` values after adding
//!   the corresponding vstd formatting `SpecImpl` (though the resulting text is left uninterpreted)
//! - (Verge) formatting `Display` values (by calling `to_string()`), where the result 
//!   is fully interpreted for a selection of types (via `to_string_from_display_ensures()`); 
//!   `Display` types not in that list can still be formatted, but the result 
//!   (`to_string_from_display_ensures`) is left uninterpreted
//! - (Verge) implementing `ToString` for custom types, without using `#[verifier::external_body]`; 
//!   the resulting text is also fully interpreted by `ToStringSpecImpl`
//! **NO**:
//! - Implementing `Debug`, `Display`, or other formatting traits manually without 
//!   `#[verifier::external_body]`
//! - Reasoning about the result of `format!`, `format_args!`, or `alloc::fmt::format`
//! - Specifically, bridging between vstd and Verge specs, e.g., 
//!   `assert(format!({:?}, v)@ == debug_format(v)@)`
//! - Reasoning about the result of `to_string()` on types that has a blanket `ToString` 
//!   implementation from `Display`, but not in Verge's modeled list of types;
//!   this can include a few minor types from `std` or types from third-party crates 

use super::*;
use crate::str::chars::CHAR_ZERO;
use alloc::format;
use alloc::boxed::Box;
use alloc::rc::Rc;
use alloc::string::{String, ToString};
use core::fmt::{Debug, Display};

/// This function defines the result of displaying `T` as a string.
pub use vstd::string::to_string_from_display_ensures;

verus! {

/// Specification extension for `ToString` implementations.
///
/// Implement `ToStringSpecImpl` for custom `ToString` types to define the
/// postcondition of `to_string()`. This complements vstd's blanket
/// `Display`-based spec and supports manual `ToString` impls that do not go
/// through `Display`. 
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(ToStringSpec via ToStringSpecImpl)]
pub trait ExToString {
    type ExternalTraitSpecificationFor: ToString;

    spec fn to_string_ensures(&self, s: String) -> bool;

    fn to_string(&self) -> (s: String)
        ensures
            self.to_string_ensures(s),
    ;
}

/// Blanket spec for `ToString` from the `Display` trait.
impl<T: Display + ?Sized> ToStringSpecImpl for T {
    open spec fn to_string_ensures(&self, s: String) -> bool {
        to_string_from_display_ensures::<T>(self, s)
    }
}

/// This lemma fully interprets `<bool as ToString>::to_string`. 
#[verifier::external_body]
pub broadcast axiom fn lemma_bool_to_string(b: &bool, s: String) 
    ensures
        #[trigger] to_string_from_display_ensures(b, s) == {
            &&& *b <==> s@ == seq!['t', 'r', 'u', 'e']
            &&& !*b <==> s@ == seq!['f', 'a', 'l', 's', 'e']
        },
;

/// This lemma fully interprets `<char as ToString>::to_string`.
#[verifier::external_body]
pub broadcast axiom fn lemma_char_to_string(c: &char, s: String) 
    ensures
        #[trigger] to_string_from_display_ensures(c, s) == {
            s@ == seq![*c]
        },
;

/// This lemma fully interprets `<iN|uN as ToString>::to_string`.
#[verifier::external_body]
pub broadcast axiom fn lemma_int_to_string<I: AsInt>(n: &I, s: String) 
    ensures
        #[trigger] to_string_from_display_ensures(n, s) == {
            s@ == spec_int_to_str(n.as_int())
        },
;

/// This lemma fully interprets `<String as ToString>::to_string`.
#[verifier::external_body]
pub broadcast axiom fn lemma_string_to_string(this: &String, s: String) 
    ensures
        #[trigger] to_string_from_display_ensures(this, s) == {
            this@ == s@
        },
;

/// This lemma fully interprets `<&T as ToString>::to_string`, where `T: Display + ?Sized` 
/// (blanket impl from `std`).
#[verifier::external_body]
pub broadcast axiom fn lemma_ref_to_string<T: Display + ?Sized>(t: &&T, s: String) 
    ensures
        #[trigger] to_string_from_display_ensures::<&T>(t, s) == to_string_from_display_ensures::<T>(&**t, s)
;

/// This lemma fully interprets `<&mut T as ToString>::to_string`, where `T: Display + ?Sized` 
/// (blanket impl from `std`).
#[verifier::external_body]
pub broadcast axiom fn lemma_mut_ref_to_string<T: Display + ?Sized>(t: &&mut T, s: String) 
    ensures
        &*final(*t) == &*old(*t),
        #[trigger] to_string_from_display_ensures::<&mut T>(t, s) == to_string_from_display_ensures::<T>(&*final(*t), s)
;

/// This lemma fully interprets `<Box<T> as ToString>::to_string`, where `T: Display + ?Sized` 
/// (blanket impl from `std`).
#[verifier::external_body]
pub broadcast axiom fn lemma_box_to_string<T: Display + ?Sized>(t: &Box<T>, s: String) 
    ensures
        #[trigger] to_string_from_display_ensures::<Box<T>>(t, s) == to_string_from_display_ensures::<T>(&*t, s)
;

/// This lemma fully interprets `<Rc<T> as ToString>::to_string`, where `T: Display + ?Sized` 
/// (blanket impl from `std`).
#[verifier::external_body]
pub broadcast axiom fn lemma_rc_to_string<T: Display + ?Sized>(t: &Rc<T>, s: String) 
    ensures
        #[trigger] to_string_from_display_ensures::<Rc<T>>(t, s) == to_string_from_display_ensures::<T>(&*t, s)
;

/// Helper trait for integer types that can be casted into `int` via `as`.
pub trait AsInt: vstd::prelude::Integer + core::fmt::Display {
    spec fn as_int(&self) -> int;
}

impl AsInt for i8 {
    #[verifier::inline]
    open spec fn as_int(&self) -> int 
        { *self as int }
}

impl AsInt for i16 {
    #[verifier::inline]
    open spec fn as_int(&self) -> int 
        { *self as int }
}

impl AsInt for i32 {
    #[verifier::inline]
    open spec fn as_int(&self) -> int 
        { *self as int }
}

impl AsInt for i64 {
    #[verifier::inline]
    open spec fn as_int(&self) -> int 
        { *self as int }
}

impl AsInt for i128 {
    #[verifier::inline]
    open spec fn as_int(&self) -> int 
        { *self as int }
}

impl AsInt for isize {
    #[verifier::inline]
    open spec fn as_int(&self) -> int 
        { *self as int }
}

impl AsInt for u8 {
    #[verifier::inline]
    open spec fn as_int(&self) -> int 
        { *self as int }
}

impl AsInt for u16 {
    #[verifier::inline]
    open spec fn as_int(&self) -> int 
        { *self as int }
}

impl AsInt for u32 {
    #[verifier::inline]
    open spec fn as_int(&self) -> int 
        { *self as int }
}

impl AsInt for u64 {
    #[verifier::inline]
    open spec fn as_int(&self) -> int 
        { *self as int }
}

impl AsInt for u128 {
    #[verifier::inline]
    open spec fn as_int(&self) -> int 
        { *self as int }
}

impl AsInt for usize {
    #[verifier::inline]
    open spec fn as_int(&self) -> int 
        { *self as int }
}

/// This function encodes displaying an (arbitrarily large) decimal `int` into a string.
#[verifier::opaque]
pub open spec fn spec_int_to_str(n: int) -> Seq<char> {
    if n == 0 {
        seq!['0']
    } else if n > 0 {
        spec_int_to_str_rec(n as nat)
    } else {
        seq!['-'] + spec_int_to_str_rec((-n) as nat)
    }
}

/// Recursive expansion for `spec_int_to_str`.
pub open spec fn spec_int_to_str_rec(n: nat) -> Seq<char> 
    decreases n,
{
    if n == 0 {
        seq![]
    } else {
        use vstd::arithmetic::div_mod::lemma_div_decreases;
        proof { lemma_div_decreases(n as int, 10) } // proof for `decreases`
        spec_int_to_str_rec(n / 10).push((n % 10 + CHAR_ZERO) as char)
    }
}

/// Enables formatting the value `t` as `Debug`.
#[verifier::external_body]
pub fn debug_format<T: Debug + ?Sized>(t: &T) -> (s: String) 
    ensures
        debug_format_ensures::<T>(t, s),
{
    format!("{:?}", t)
}

/// This function represents the result of formatting `T` as `Debug`.
///
/// However, the exact formatting is undefined, and this function always uninterpreted.
pub uninterp spec fn debug_format_ensures<T: Debug + ?Sized>(
    t: &T,
    s: String,
) -> bool;

} // verus!
