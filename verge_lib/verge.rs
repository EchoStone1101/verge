//! The Verge library for [Verus](https://github.com/verus-lang/verus).
//! Contains extensions of the `vstd` standard library in various domains.
//!
//! # Unix-Only Support
//! Because of the semantic difference in APIs across various targets, supporting multiple 
//! targets burdens specification. Verge is currently a Unix-only crate.
//!
//! # `std` Specification
//! A core part of Verge is exposing much more of the Rust standard library API 
//! to Verus than supported in `vstd`. This process is deliberately kept minimal:
//! Verge adds only *specification*, not *implementation*. 
//! 
//! # Tests as Examples
//! Verge specifications come with integration tests in the `verge_tests` crate, in the form of
//! private `exec fn`s that use the public Verge APIs to specify and prove properties
//! (automatically checked by Verus). These tests also double as examples, showing how the Verge
//! APIs can be used from a downstream crate.
//!
//! # Feature Flags
//! `std` is enabled by default and exposes operating-system APIs such as environment access,
//! filesystems, and I/O. `alloc` exposes allocation-backed APIs such as owning pointers,
//! `String`, and collection specifications without enabling the standard library. With both
//! features disabled, Verge provides only its `core`-compatible specifications and proofs.

#![allow(incomplete_features)]
#![allow(unused_parens)]
#![allow(unused_imports)]
#![allow(unused_doc_comments)]
#![allow(dead_code)]
#![allow(unused_attributes)]
#![allow(private_bounds)]
#![allow(rustdoc::invalid_rust_codeblocks)]
#![cfg_attr(not(feature = "std"), no_std)]
#![cfg_attr(feature = "alloc", feature(allocator_api))]
#![feature(sized_hierarchy)]
#![feature(pattern)]
#![feature(specialization)]
#![feature(slice_index_methods)]

#[cfg(all(feature = "std", not(unix)))]
compile_error!("Verge is a Unix-only library.");

#[cfg(feature = "alloc")]
extern crate alloc;

use vstd::prelude::*;
use vstd::std_specs::core::IndexSpec;

use core::marker::{PointeeSized, Tuple};

pub mod prelude;

#[macro_export]
macro_rules! impl_maybe_generic {
    // No generics
    ([] $($rest:tt)+) => {
        verus! { // needed for Verus syntax
        impl $($rest)+
        }
    };
    // With generics
    ([$($gen:tt)+] $($rest:tt)+) => {
        verus! { 
        impl<$($gen)+> $($rest)+
        }
    };
}

verus! {

/// Shared marker trait used to seal internal traits.
pub(crate) trait Sealed {}

pub mod clone;
pub mod cmp;
#[cfg(feature = "std")]
pub mod env;
pub mod error;
pub mod func;
#[cfg(feature = "std")]
pub mod fs;
#[cfg(feature = "std")]
pub mod io;
pub mod iter;
pub mod mem;
pub mod nt;
pub mod seq;
pub mod set;
pub mod str;

#[verifier::broadcast_use_by_default_when_this_crate_is_imported]
pub broadcast group group_verge_lemmas {
    cmp::group_ordering_eq, // for `verge_tests`
    str::group_str_axioms,
    seq::group_seq_additional_lemmas,
}

/// Enable the `AsRef` trait.
#[verifier::external_trait_specification]
pub trait ExAsRef<T: PointeeSized>: PointeeSized {
    type ExternalTraitSpecificationFor: core::convert::AsRef<T>;
}

/// Enable the `AsMut` trait.
#[verifier::external_trait_specification]
pub trait ExAsMut<T: PointeeSized>: PointeeSized {
    type ExternalTraitSpecificationFor: core::convert::AsMut<T>;
}

/// The `VergeView` trait adds the `view` method to a type that otherwise 
/// does not implement `vstd::View`. 
/// Semantically it is equivalent to implement `view` as part of the type's `impl` block, 
/// but `VergeView` has the advantage of working as a trait bound.
pub trait VergeView {
    type V;

    spec fn view(&self) -> Self::V;
}

/// Encodes whether an exec-mode function is deterministic in spec mode.
pub open spec fn is_deterministic<F, Args: Tuple>(f: F) -> bool
where
    F: FnMut<Args>,
    Args: Tuple,
{
    forall |args: Args, o1: <F as FnOnce<Args>>::Output, o2: <F as FnOnce<Args>>::Output|
        #![trigger call_ensures(f, args, o1), call_ensures(f, args, o2)]
        call_requires(f, args) && call_ensures(f, args, o1) && call_ensures(f, args, o2) ==> o1 == o2
}

/// Encodes whether an exec-mode function is total.
pub open spec fn is_total<F, Args: Tuple>(f: F) -> bool
where
    F: FnMut<Args>,
    Args: Tuple,
{
    forall |args: Args| #[trigger] call_requires(f, args)
}

/// A one-term trigger helper.
pub uninterp spec fn dummy<A>(a: A) -> ();

/// A two-term trigger helper.
pub uninterp spec fn dummy2<A, B>(a: A, b: B) -> ();

}

#[cfg(not(verus_verify_core))]
#[doc(hidden)]
pub use crate as verge;
