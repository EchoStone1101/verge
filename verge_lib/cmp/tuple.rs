//! Verified comparison impls for tuples.

use super::*;
use core::cmp::{Ord, Ordering, PartialEq, PartialOrd};

#[allow(unused_macros)]
macro_rules! tuple_cmp_transitive {
    ($a:ident, $b:ident, $c:ident; $idx:tt $T:ident, ) => {
        $T::lemma_cmp_transitive(&$a.$idx, &$b.$idx, &$c.$idx);
    };
    ($a:ident, $b:ident, $c:ident; $idx:tt $T:ident, $($rest_idx:tt $RestT:ident, )+) => {
        #[verifier::spec] let ab = <$T as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(
            &$a.$idx,
            &$b.$idx,
        );
        #[verifier::spec] let bc = <$T as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(
            &$b.$idx,
            &$c.$idx,
        );
        if vstd::prelude::equal(ab, Some(core::cmp::Ordering::Equal)) {
            $T::lemma_cmp_eq_consistent(&$a.$idx, &$b.$idx);
            if vstd::prelude::equal(bc, Some(core::cmp::Ordering::Equal)) {
                tuple_cmp_transitive!($a, $b, $c; $($rest_idx $RestT, )+);
            }
        } else if vstd::prelude::equal(bc, Some(core::cmp::Ordering::Equal)) {
            super::internal::lemma_cmp_eq_substitute_right(
                &$a.$idx,
                &$b.$idx,
                &$c.$idx,
            );
        } else {
            $T::lemma_cmp_transitive(&$a.$idx, &$b.$idx, &$c.$idx);
        }
    };
}

macro_rules! tuple_cmp_impl {
    () => {
        verus! {

        /// Linking lemmas for unit tuple comparison.
        pub broadcast group group_unit_ordering {
            lemma_unit_obeys_eq_spec,
            lemma_unit_eq_spec,
            lemma_unit_obeys_partial_cmp_spec,
            lemma_unit_partial_cmp_spec,
            lemma_unit_obeys_cmp_spec,
            lemma_unit_cmp_spec,
        }

        /// Enable unit tuple equality.
        pub assume_specification[ <() as PartialEq>::eq ](a: &(), b: &()) -> bool;

        /// Enable unit tuple inequality.
        pub assume_specification[ <() as PartialEq>::ne ](a: &(), b: &()) -> bool;

        /// Enable unit tuple partial comparison.
        pub assume_specification[ <() as PartialOrd>::partial_cmp ](a: &(), b: &()) -> Option<Ordering>;

        /// Enable unit tuple total comparison.
        pub assume_specification[ <() as Ord>::cmp ](a: &(), b: &()) -> Ordering;

        /// Proof that asserts unit tuple obeys `PartialEq`.
        pub broadcast axiom fn lemma_unit_obeys_eq_spec()
            ensures
                #[trigger] <() as PartialEqSpec>::obeys_eq_spec();

        /// Proof that unit tuple equality is always true.
        pub broadcast axiom fn lemma_unit_eq_spec(a: &(), b: &())
            ensures
                #![trigger <() as PartialEqSpec>::eq_spec(a, b)]
                <() as PartialEqSpec>::eq_spec(a, b);

        /// Proof that asserts unit tuple obeys `PartialOrd`.
        pub broadcast axiom fn lemma_unit_obeys_partial_cmp_spec()
            ensures
                #[trigger] <() as PartialOrdSpec>::obeys_partial_cmp_spec();

        /// Proof that unit tuple partial comparison is always equal.
        pub broadcast axiom fn lemma_unit_partial_cmp_spec(a: &(), b: &())
            ensures
                #![trigger <() as PartialOrdSpec>::partial_cmp_spec(a, b)]
                <() as PartialOrdSpec>::partial_cmp_spec(a, b) == Some(Ordering::Equal);

        /// Proof that asserts unit tuple obeys `Ord`.
        pub broadcast axiom fn lemma_unit_obeys_cmp_spec()
            ensures
                #[trigger] <() as OrdSpec>::obeys_cmp_spec();

        /// Proof that unit tuple total comparison is always equal.
        pub broadcast axiom fn lemma_unit_cmp_spec(a: &(), b: &())
            ensures
                #![trigger <() as OrdSpec>::cmp_spec(a, b)]
                <() as OrdSpec>::cmp_spec(a, b) == Ordering::Equal;

        impl PartialEqVerified for () {
            proof fn lemma_obeys_eq_spec() {
                broadcast use group_unit_ordering;
            }

            proof fn lemma_eq_symmetric(a: &Self, b: &Self) {
                broadcast use group_unit_ordering;
            }

            proof fn lemma_eq_transitive(a: &Self, b: &Self, c: &Self) {
                broadcast use group_unit_ordering;
            }
        }

        impl EqVerified for () {
            proof fn lemma_eq_reflexive(a: &Self) {
                broadcast use group_unit_ordering;
            }
        }

        impl PartialOrdVerified for () {
            proof fn lemma_obeys_partial_cmp_spec() {
                broadcast use group_unit_ordering;
            }

            proof fn lemma_cmp_eq_consistent(a: &Self, b: &Self) {
                broadcast use group_unit_ordering;
                assert forall|c: &Self| a.partial_cmp_spec(c) == b.partial_cmp_spec(c) by {
                    broadcast use group_unit_ordering;
                }
            }

            proof fn lemma_cmp_dual(a: &Self, b: &Self) {
                broadcast use group_unit_ordering;
            }

            proof fn lemma_cmp_transitive(a: &Self, b: &Self, c: &Self) {
                broadcast use group_unit_ordering;
            }
        }

        impl OrdVerified for () {
            proof fn lemma_obeys_cmp_spec() {
                broadcast use group_unit_ordering;
            }

            proof fn lemma_cmp_consistent(a: &Self, b: &Self) {
                broadcast use group_unit_ordering;
            }
        }

        }
    };
    ($($idx:tt $T:ident, )+) => {
        verus! {
        pub assume_specification<$($T: PartialEq),+>[ <($($T,)+) as PartialEq>::eq ](a: &($($T,)+), b: &($($T,)+)) -> bool;
        pub assume_specification<$($T: PartialEq),+>[ <($($T,)+) as PartialEq>::ne ](a: &($($T,)+), b: &($($T,)+)) -> bool;
        impl<$($T: PartialEqVerified),+> PartialEqVerified for ($($T,)+) {
            proof fn lemma_obeys_eq_spec() {
                $($T::lemma_obeys_eq_spec(); )+
            }
            proof fn lemma_eq_symmetric(a: &Self, b: &Self) {
                $($T::lemma_eq_symmetric(&a.$idx, &b.$idx); )+
            }
            proof fn lemma_eq_transitive(a: &Self, b: &Self, c: &Self) {
                $($T::lemma_eq_transitive(&a.$idx, &b.$idx, &c.$idx); )+
            }
        }
        impl<$($T: EqVerified),+> EqVerified for ($($T,)+) {
            proof fn lemma_eq_reflexive(a: &Self) {
                $($T::lemma_eq_reflexive(&a.$idx); )+
            }
        }
        // XXX(Verus): due to Verus's self-reference checks being overly conservative (#1487),
        // `partial_cmp`, `le`, and `ge` cannot be added.
        pub assume_specification<$($T: PartialOrd),+>[ <($($T,)+) as PartialOrd>::lt ](a: &($($T,)+), b: &($($T,)+)) -> bool;
        pub assume_specification<$($T: PartialOrd),+>[ <($($T,)+) as PartialOrd>::gt ](a: &($($T,)+), b: &($($T,)+)) -> bool;
        pub assume_specification<$($T: Ord),+>[ <($($T,)+) as Ord>::cmp ](a: &($($T,)+), b: &($($T,)+)) -> Ordering;
        impl<$($T: PartialOrdVerified),+> PartialOrdVerified for ($($T,)+) {
            proof fn lemma_obeys_partial_cmp_spec() {
                $($T::lemma_obeys_partial_cmp_spec(); )+
            }
            proof fn lemma_cmp_eq_consistent(a: &Self, b: &Self) {
                $($T::lemma_cmp_eq_consistent(&a.$idx, &b.$idx); )+
                $(<$T as PartialEqVerified>::lemma_eq_symmetric(&a.$idx, &b.$idx); )+
            }
            proof fn lemma_cmp_dual(a: &Self, b: &Self) {
                $($T::lemma_cmp_dual(&a.$idx, &b.$idx); )+
                $(<$T as PartialEqVerified>::lemma_eq_symmetric(&a.$idx, &b.$idx); )+
                $($T::lemma_cmp_eq_consistent(&a.$idx, &b.$idx); )+
                $($T::lemma_cmp_eq_consistent(&b.$idx, &a.$idx); )+
            }
            proof fn lemma_cmp_transitive(a: &Self, b: &Self, c: &Self) {
                tuple_cmp_transitive!(a, b, c; $($idx $T, )+);
            }
        }
        impl<$($T: OrdVerified),+> OrdVerified for ($($T,)+) {
            proof fn lemma_obeys_cmp_spec() {
                $($T::lemma_obeys_cmp_spec(); )+
            }
            proof fn lemma_cmp_consistent(a: &Self, b: &Self) {
                $($T::lemma_cmp_consistent(&a.$idx, &b.$idx); )+
            }
        }
        }
    };
}

tuple_cmp_impl!();
tuple_cmp_impl!(0 T, );
tuple_cmp_impl!(0 U, 1 T, );
tuple_cmp_impl!(0 V, 1 U, 2 T, );
tuple_cmp_impl!(0 W, 1 V, 2 U, 3 T, );
tuple_cmp_impl!(0 X, 1 W, 2 V, 3 U, 4 T, );
tuple_cmp_impl!(0 Y, 1 X, 2 W, 3 V, 4 U, 5 T, );
tuple_cmp_impl!(0 Z, 1 Y, 2 X, 3 W, 4 V, 5 U, 6 T, );
tuple_cmp_impl!(0 A, 1 Z, 2 Y, 3 X, 4 W, 5 V, 6 U, 7 T, );
tuple_cmp_impl!(0 B, 1 A, 2 Z, 3 Y, 4 X, 5 W, 6 V, 7 U, 8 T, );
tuple_cmp_impl!(0 C, 1 B, 2 A, 3 Z, 4 Y, 5 X, 6 W, 7 V, 8 U, 9 T, );
tuple_cmp_impl!(0 D, 1 C, 2 B, 3 A, 4 Z, 5 Y, 6 X, 7 W, 8 V, 9 U, 10 T, );
tuple_cmp_impl!(0 E, 1 D, 2 C, 3 B, 4 A, 5 Z, 6 Y, 7 X, 8 W, 9 V, 10 U, 11 T, );
