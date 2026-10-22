(** The rationals are the localisation of the integers at the positive
    integers. The positive integers are a multiplicative subset, and a
    fraction of [Numbers/Rationals] with its positive denominator is a
    fraction of [Localization] for that subset: the two maps between
    [Q] and the localisation are mutually inverse on classes by
    definition, the map to the localisation is a ring homomorphism, and
    a common positive factor cancels in the integers, so the
    localisation's identification of fractions is [Q]'s
    cross-multiplication. The localisation's universal property then
    makes [Q] initial: any two ring maps out of [Q] into a commutative
    ring agree, and [of_Q] is the only ring map from [Q] to an ordered
    field. That [of_int] is the only ring map out of [Int] is
    IntInitial.v.

    Original. The initiality of the rationals is Coq-HoTT
    Classes.interfaces.rationals ([rationals_initial] of the class
    [Rationals], with [rationals_to_field_mor]), read for the statement
    shapes; Mathlib's [RingHom.ext_rat] is the statement of
    [ringhom_Q_unique].

    Contents:
    1. The integers: positive integers are multiplicative
    2. [Q] is the localisation
    3. Ring maps out of [Q] are unique

    Layer: Algebra.
    Dependencies: RingHom, IntInitial, Localization, LocalizationRing,
    LocalizationRec; Numbers Int, IntRing, OfInt, Rationals,
    RationalsRing, OfQ; Hierarchy Operations, Notations, Monoid, Ring,
    Field, OrderedRing; HoTT Basics, Types, Truncations,
    Colimits.Quotient, Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field OrderedRing.
From Quince.Numbers Require Import Int IntRing OfInt Rationals RationalsRing OfQ.
From Quince.Algebra Require Import RingHom IntInitial Localization LocalizationRing LocalizationRec.

Local Open Scope hierarchy_scope.

(** * 1. The integers *)

Global Instance ismultiplicative_int_pos : IsMultiplicative int_pos
  := Build_IsMultiplicative _ _ _ int_pos tt int_pos_mul.

(** Ring maps out of [Int] are IntInitial.v's. *)

(** * 2. [Q] is the localisation *)

Definition QL : Type := loc_carrier int_pos.

Definition frac_fraction (q : Frac) : Fraction int_pos
  := Build_Fraction int_pos (Rationals.frac_num q) (Rationals.frac_den q) (frac_den_pos q).

Example frac_fraction_num : Localization.frac_num (frac_fraction (Build_Frac 3 4 tt)) = 3
  := idpath.

Definition fraction_frac (f : Fraction int_pos) : Frac
  := Build_Frac (Localization.frac_num f) (Localization.frac_den f) (frac_den_in f).

Example fraction_frac_den
  : Rationals.frac_den (fraction_frac (Build_Fraction int_pos 3 4 tt)) = 4 := idpath.

(** A positive common factor cancels. *)
Lemma fraction_eq_frac_eq (f g : Fraction int_pos) (e : fraction_eq int_pos f g)
  : frac_eq (fraction_frac f) (fraction_frac g).
Proof.
  destruct e as [x [px e]]. unfold frac_eq; cbn.
  apply (intdom_mult_cancel_l x _ _ (int_pos_ne_zero x px)).
  refine (_ @ e @ _); int_ring.
Qed.

Definition Q_to_loc : Q -> QL
  := Quotient_rec frac_eq QL (fun q => loc_class int_pos (frac_fraction q))
       (fun q r e => loc_path int_pos (frac_fraction q) (frac_fraction r) e).

Example Q_to_loc_half
  : Q_to_loc (frac 1 2 tt) = loc_class int_pos (Build_Fraction int_pos 1 2 tt) := idpath.

Definition loc_to_Q : QL -> Q
  := Quotient_rec (fraction_eq int_pos) Q (fun f => of_frac (fraction_frac f))
       (fun f g e => qglue (fraction_eq_frac_eq f g e)).

Example loc_to_Q_in_two : loc_to_Q (loc_in int_pos 2) = frac 2 1 tt := idpath.

Lemma loc_to_Q_to_loc (q : Q) : loc_to_Q (Q_to_loc q) = q.
Proof. revert q. srapply Quotient_ind_hprop. intros [n d p]. reflexivity. Qed.

Lemma Q_to_loc_to_Q (x : QL) : Q_to_loc (loc_to_Q x) = x.
Proof. revert x. srapply Quotient_ind_hprop. intros [n d p]. reflexivity. Qed.

Global Instance isequiv_Q_to_loc : IsEquiv Q_to_loc
  := isequiv_adjointify Q_to_loc loc_to_Q Q_to_loc_to_Q loc_to_Q_to_loc.

Global Instance isringhom_Q_to_loc : IsRingHom Q_to_loc.
Proof.
  constructor.
  - srapply Quotient_ind2_hprop. intros q r. reflexivity.
  - srapply Quotient_ind2_hprop. intros q r. reflexivity.
  - reflexivity.
Qed.

Global Instance isringhom_loc_to_Q : IsRingHom loc_to_Q := isringhom_inverse Q_to_loc.

Lemma loc_to_Q_in (a : Int) : loc_to_Q (loc_in int_pos a) = of_int a.
Proof. exact (Q_of_int_frac a)^. Qed.

(** * 3. Ring maps out of [Q] are unique *)

(** Both maps, read on the localisation, agree with [of_int] on the
    integers and invert the positive ones, so both are [loc_rec]. *)
Theorem ringhom_Q_unique {B : Type} `{IsCommutativeRing B} (g h : Q -> B)
  `{!IsRingHom g} `{!IsRingHom h} (q : Q) : g q = h q.
Proof.
  pose (u := fun s (ss : int_pos s) => g (frac 1 s ss)).
  assert (hu : forall s ss, of_int (A := B) s * u s ss = 1).
  { intros s ss. unfold u. rewrite <- (ringhom_of_int g s), <- (ringhom_mult g), (Q_of_int_frac s).
    refine (_ @ ringhom_one g). apply ap. apply qglue. unfold frac_eq; cbn.
    change (s * 1 * 1 = s + 0 + 0). int_ring. }
  assert (hg : forall a, g (loc_to_Q (loc_in int_pos a)) = of_int a)
    by (intro a; rewrite loc_to_Q_in; exact (ringhom_of_int g a)).
  assert (hh : forall a, h (loc_to_Q (loc_in int_pos a)) = of_int a)
    by (intro a; rewrite loc_to_Q_in; exact (ringhom_of_int h a)).
  refine ((ap g (loc_to_Q_to_loc q))^ @ _ @ ap h (loc_to_Q_to_loc q)).
  exact (loc_rec_unique int_pos of_int u hu (g o loc_to_Q) hg _
         @ (loc_rec_unique int_pos of_int u hu (h o loc_to_Q) hh _)^).
Qed.

Global Instance isringhom_of_Q {F : Type} `{IsOrderedField F} : IsRingHom (of_Q (F := F))
  := Build_IsRingHom _ _ _ _ _ _ _ _ _ of_Q_plus of_Q_mult of_Q_one.

Corollary of_Q_unique {F : Type} `{IsOrderedField F} (h : Q -> F) `{!IsRingHom h} (q : Q)
  : h q = of_Q q.
Proof. exact (ringhom_Q_unique h of_Q q). Qed.
