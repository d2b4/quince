(** The integers modulo [n]: [zmod n] is the quotient ring of [Int] by
    the ideal of multiples of [n], a commutative ring. Two classes are
    equal exactly when [n] divides the difference of their
    representatives. The kernel's quotient is effective only under
    Univalence; here the decision whether [n] divides [x - y] descends
    to a Boolean function of the class of [x], which proves
    effectiveness without it and gives a computable equality test and
    decidable paths.

    Original, with Mathlib [ZMod] ([ZMod.intCast_eq_intCast_iff_dvd_sub],
    [ZMod.intCast_zmod_eq_zero_iff_dvd]) and Rocq Stdlib
    ZArith.Znumtheory as the statement list only, over section 9's
    QuotientRing.

    Contents:
    1. The ring
    2. The equality test
    3. Equality of classes, without Univalence
    4. Decidable paths
    5. The additive group is the cyclic group

    Layer: NumberTheory.
    Dependencies: IntDivides; Algebra GroupHom, Subgroup,
    NormalSubgroup, QuotientGroup, Ideal, IdealGenerated, QuotientRing,
    Cyclic, Divisibility, CRingTactic; Numbers Int; Hierarchy
    Operations, Notations, Monoid, Ring, AlgebraStructures; HoTT Basics,
    Types, Truncations, Colimits.Quotient, Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring AlgebraStructures.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import GroupHom Subgroup NormalSubgroup QuotientGroup Ideal
  IdealGenerated QuotientRing Cyclic Divisibility CRingTactic.
From Quince.NumberTheory Require Import IntDivides.

Local Open Scope hierarchy_scope.

(** * 1. The ring *)

Definition zmod (n : Int) : Type := qr_carrier (multiples_of n).

Definition zmod_class (n x : Int) : zmod n := qr_class (multiples_of n) x.

(** The operations, named on [zmod n] so that inference finds them. *)
Global Instance plus_zmod (n : Int) : Plus (zmod n) := plus_qr (multiples_of n).
Global Instance mult_zmod (n : Int) : Mult (zmod n) := mult_qr (multiples_of n).
Global Instance zero_zmod (n : Int) : Zero (zmod n) := zero_qr (multiples_of n).
Global Instance one_zmod (n : Int) : One (zmod n) := one_qr (multiples_of n).
Global Instance neg_zmod (n : Int) : Neg (zmod n) := neg_qr (multiples_of n).

Global Instance iscommutativering_zmod (n : Int) : IsCommutativeRing (zmod n)
  := iscommutativering_qr (multiples_of n).

Definition zmod_class_surj (n : Int) (q : zmod n) : merely (hfiber (zmod_class n) q)
  := @center _ (issurj_qclass (op := plus) (inv := neg) (multiples_of n) q).

Example zmod_class_mult (n x y : Int) : zmod_class n x * zmod_class n y = zmod_class n (x * y)
  := idpath.

Section IntMod.

  Context (n : Int).

  (** * 2. The equality test *)

  Definition decb (P : Type) `{Decidable P} : Bool := if dec P then true else false.

  Lemma decb_iff (P Q : Type) `{Decidable P} `{Decidable Q} (e : P <-> Q) : decb P = decb Q.
  Proof.
    unfold decb. destruct (dec P) as [d | nd], (dec Q) as [d' | nd'].
    - reflexivity.
    - elim (nd' (fst e d)).
    - elim (nd (snd e d')).
    - reflexivity.
  Qed.

  Lemma zmod_rel_l (a b y : Int) (r : multiples_of n (- a + b))
    : multiples_of n (a - y) <-> multiples_of n (b - y).
  Proof.
    split; intro d.
    - refine (transport (multiples_of n) _ (multiples_of_plus n _ _ r d)). cring_paths.
    - refine (transport (multiples_of n) _ (multiples_of_minus n _ _ d r)). cring_paths.
  Qed.

  Lemma zmod_rel_r (a b y : Int) (r : multiples_of n (- a + b))
    : multiples_of n (y - a) <-> multiples_of n (y - b).
  Proof.
    split; intro d.
    - refine (transport (multiples_of n) _ (multiples_of_minus n _ _ d r)). cring_paths.
    - refine (transport (multiples_of n) _ (multiples_of_plus n _ _ d r)). cring_paths.
  Qed.

  (** [true] exactly when [n] divides the difference of representatives. *)
  Definition zmod_eqb : zmod n -> zmod n -> Bool
    := Quotient_rec2 _ Bool (fun x y => decb (multiples_of n (x - y)))
         (fun a a' b r => decb_iff _ _ (zmod_rel_l a a' b r))
         (fun a b b' r => decb_iff _ _ (zmod_rel_r b b' a r)).

  Example zmod_eqb_class (x y : Int)
    : zmod_eqb (zmod_class n x) (zmod_class n y) = decb (multiples_of n (x - y)) := idpath.

  (** * 3. Equality of classes, without Univalence *)

  Lemma zmod_eqb_true (x y : Int)
    : zmod_eqb (zmod_class n x) (zmod_class n y) = true -> multiples_of n (x - y).
  Proof.
    change (decb (multiples_of n (x - y)) = true -> multiples_of n (x - y)). unfold decb.
    destruct (dec (multiples_of n (x - y))) as [d | _]; [intros _; exact d |].
    intro e. elim (false_ne_true e).
  Qed.

  Lemma zmod_eqb_self (y : Int) : zmod_eqb (zmod_class n y) (zmod_class n y) = true.
  Proof.
    change (decb (multiples_of n (y - y)) = true). unfold decb.
    destruct (dec (multiples_of n (y - y))) as [_ | nd]; [reflexivity |].
    elim (nd (transport (multiples_of n) (int_add_neg_r y)^ (multiples_of_zero_r n))).
  Qed.

  Theorem zmod_path_iff (x y : Int) : zmod_class n x = zmod_class n y <-> multiples_of n (x - y).
  Proof.
    split.
    - intro p. refine (zmod_eqb_true x y (_ @ zmod_eqb_self y)).
      exact (ap (fun q => zmod_eqb q (zmod_class n y)) p).
    - intro d. apply qglue. unfold qrel, coset.
      refine (transport (multiples_of n) _ (multiples_of_neg n _ d)). cring_paths.
  Qed.

  Corollary zmod_zero_iff (x : Int) : zmod_class n x = 0 <-> multiples_of n x.
  Proof.
    refine (iff_compose (zmod_path_iff x 0) _).
    exact (transport (fun w => multiples_of n w <-> multiples_of n x) (int_add_0_r x)^
             (iff_reflexive _)).
  Qed.

  (** * 4. Decidable paths *)

  Lemma zmod_eqb_spec (q r : zmod n)
    : (zmod_eqb q r = true -> q = r) * (zmod_eqb q r = false -> q <> r).
  Proof.
    split.
    - intro e.
      pose proof (zmod_class_surj n q) as hq.
      pose proof (zmod_class_surj n r) as hr.
      strip_truncations. destruct hq as [x px], hr as [y py]. revert e. destruct px, py.
      intro e. exact (snd (zmod_path_iff x y) (zmod_eqb_true x y e)).
    - intros e p. destruct p.
      pose proof (zmod_class_surj n q) as hq.
      strip_truncations. destruct hq as [x px]. revert e. destruct px.
      intro e. exact (false_ne_true (e^ @ zmod_eqb_self x)).
  Qed.

  Global Instance decidablepaths_zmod : DecidablePaths (zmod n).
  Proof.
    intros q r. destruct (zmod_eqb_spec q r) as [t f]. destruct (zmod_eqb q r).
    - exact (inl (t idpath)).
    - exact (inr (f idpath)).
  Defined. (* data: an instance whose fields are computed with *)

End IntMod.

Example zmod_eqb_17_2 : zmod_eqb 5%int (zmod_class 5%int 17%int) (zmod_class 5%int 2%int) = true
  := idpath.

Example zmod_decide_17_3
  : decb (zmod_class 5%int 17%int = zmod_class 5%int 3%int) = false := idpath.

(** * 5. The additive group is the cyclic group *)

(** [zmod n] and [Algebra/Cyclic]'s [cyclic n] are one quotient of [Int]
    by [multiples_of n], with the same classes and zero, and sums that
    agree on classes: the identity is an isomorphism of groups. *)

Section CyclicGroup.

  Context (n : nat).

  Definition zmod_cyclic : zmod n -> cyclic n := idmap.

  Example zmod_cyclic_class (z : Int) : zmod_cyclic (zmod_class n z) = cyclic_in n z := idpath.

  Example zmod_cyclic_zero : zmod_cyclic 0 = group_unit (cyclic n) := idpath.

  Global Instance isgrouphom_zmod_cyclic
    : IsGroupHom (A := zmod n) plus (group_op (cyclic n)) zmod_cyclic.
  Proof. constructor. srapply Quotient_ind2_hprop. intros x y. reflexivity. Qed.

  Global Instance isequiv_zmod_cyclic : IsEquiv zmod_cyclic := isequiv_idmap _.

End CyclicGroup.
