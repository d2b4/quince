(** The laws of Rocq Stdlib's Raxioms.v at the real numbers [R] of
    Reals/Dedekind, projected from the instances of Reals/Structure:
    the ring and order laws, [INR_add], [archimedes], [Rmult_pos_apart]
    and [Rpos_inverse]. Each takes univalence where the cuts' equality
    needs it, and excluded middle only for the inverse and trichotomy.
    Reals/Axioms re-exports this file. Section 3 of Reals/Dedekind until
    2026-11-19 (known defect S2-21).

    Original over Reals/Structure, with the statements of Raxioms.v
    (shape only); nothing is ported.

    Layer: Reals.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)


From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field
  OrderedRing LtOrEqOrderedRing.
From Quince.Numbers Require Import CutsOrderAlg CutsRing CutsApartRing CutsConstructiveField
  CutsModel.
From Quince.Reals Require Import Dedekind Structure.
Local Open Scope hierarchy_scope.

(** Every constant of this file is monomorphic, as the axioms of
    Reals/Axioms were. A universe parameter of an operation would be
    fixed by a section [Context] over [R] above [Set], where a lemma
    proved with the structure asks for [Set]. *)
Local Unset Universe Polymorphism.

(** * The laws of Raxioms.v *)

(** Each takes univalence where the cuts' equality needs it, and
    excluded middle only for the inverse and trichotomy. *)
Definition Rplus_comm `{Univalence} : forall x y : R, x + y = y + x
  := abgroup_comm (IsAbGroup := R_plus_group).
Definition Rplus_assoc `{Univalence} : forall x y z : R, x + (y + z) = (x + y) + z
  := sg_assoc (IsSemiGroup := monoid_semigroup (IsMonoid := R_plus_monoid)).
Definition Rplus_0_l `{Univalence} : forall x : R, 0 + x = x
  := monoid_unit_l (IsMonoid := R_plus_monoid).
Definition Rplus_opp_l `{Univalence} : forall x : R, - x + x = 0
  := group_inv_l (IsGroup := abgroup_group (IsAbGroup := R_plus_group)).

Definition Rmult_comm `{Univalence} : forall x y : R, x * y = y * x
  := cring_mult_comm (IsCommutativeRing := R_cring).
Definition Rmult_assoc `{Univalence} : forall x y z : R, x * (y * z) = (x * y) * z
  := sg_assoc (IsSemiGroup := monoid_semigroup (IsMonoid := R_mult_monoid)).
Definition Rmult_1_l `{Univalence} : forall x : R, 1 * x = x
  := monoid_unit_l (IsMonoid := R_mult_monoid).

Definition Rmult_plus_distr_l `{Univalence} : forall x y z : R, x * (y + z) = x * y + x * z
  := ring_distr_l (IsRing := R_ring).

Definition Rinv_0 `{ExcludedMiddle} `{Univalence} : / (0 : R) = 0
  := decfield_inv_0 (IsDecField := R_decfield).
Definition Rinv_l `{ExcludedMiddle} `{Univalence} : forall x : R, x <> 0 -> x / x = 1
  := decfield_mult_inv (IsDecField := R_decfield).

Definition Rlt_trans : Transitive (A:=R) (<)
  := strict_order_transitive (IsStrictOrder := R_strict_order_cut).
Definition Rlt_irrefl : Irreflexive (A:=R) (<)
  := strict_order_irreflexive (IsStrictOrder := R_strict_order_cut).
Definition Rlt_trichotomy `{ExcludedMiddle} `{Univalence}
  : forall x y : R, (x < y) + (x = y) + (y < x)
  := ordered_field_trichotomy (IsOrderedField := R_ordered_field).

Definition Rplus_lt_compat_l `{Univalence} : forall x y z : R, y < z -> x + y < x + z
  := strict_ordered_ring_plus_lt_l.
Definition Rmult_lt_compat_l `{Univalence}
  : forall x y z : R, 0 < x -> y < z -> x * y < x * z
  := strict_ordered_ring_mult_lt_l (IsStrictOrderedRing := R_strict_ordered_ring).

Fixpoint INR (n : nat) : R :=
  match n with
  | O => 0
  | S n' => 1 + INR n'
  end.

Example INR_two : INR 2 = 1 + (1 + 0) := idpath.

Lemma INR_of_nat (n : nat) : INR n = of_nat n.
Proof.
  induction n as [| n IH].
  - reflexivity.
  - exact (ap (plus 1) IH).
Qed.

Lemma INR_add `{Univalence} (n m : nat) : INR (n + m) = INR n + INR m.
Proof.
  induction n as [| n IH].
  - exact (Rplus_0_l _)^.
  - change (1 + INR (n + m) = (1 + INR n) + INR m). rewrite IH. exact (Rplus_assoc _ _ _).
Qed.

(** The Archimedean property is the cuts' (Numbers/CutsOrderAlg), with
    no excluded middle: [INR n] is [of_nat n] at [R], which is the cuts'
    [of_nat n] along the operations' path, which is the cut of the
    rational [n] (Numbers/CutsRing's [of_nat_cut]). *)
Lemma archimedes `{Univalence} : forall x : R, merely (sig (fun n : nat => x < INR n)).
Proof.
  intro x.
  refine (Trunc_functor (-1) _ (cut_archimedean x)). intros [n p].
  exists n. refine (transport (fun w => x < w) (INR_of_nat n)^ _).
  refine (transport (fun w : R => x < w)
            (ap (fun ops : R_operations_type =>
                   @of_nat R (fst (fst (fst (fst ops)))) (snd (fst (fst ops))) (snd (fst ops)) n)
                R_operations.2)^ _).
  refine (transport (fun w : R => x < w) (of_nat_cut n)^ _).
  exact (Build_Rlt p).
Qed.

(** A positive product puts its first factor on one side of zero: the
    cuts' [cut_mult_pos_apart] (Numbers/CutsApartRing, the first half of
    the HoTT Book's Theorem 11.2.4), with no excluded middle. *)
Lemma Rmult_pos_apart (x y : R) : 0 < x * y -> (x < 0) + (0 < x).
Proof.
  intro h. pose proof (Rlt_cut h) as h'.
  change (R_cut_lt R0 (Rmult x y)) in h'. rewrite path_R0, path_Rmult in h'.
  destruct (cut_mult_pos_apart x y h') as [n | p]; [left | right]; apply Build_Rlt;
    change (R_cut_lt x R0) || change (R_cut_lt R0 x); rewrite path_R0; [exact n | exact p].
Qed.

(** A positive real has an inverse: the cuts' reciprocal of an element
    apart from zero (Numbers/CutsConstructiveField), with no excluded
    middle, unlike [Rinv], which is total. *)
Lemma Rpos_inverse `{Univalence} (x : R) : 0 < x -> {w : R & x * w = 1}.
Proof.
  intro h. pose proof (Rlt_cut h) as h'. change (R_cut_lt R0 x) in h'. rewrite path_R0 in h'.
  exists (cut_recip x (inr h')).
  change (Rmult x (cut_recip x (inr h')) = R1). rewrite path_Rmult, path_R1.
  exact (cut_mult_recip x (inr h')).
Qed.
