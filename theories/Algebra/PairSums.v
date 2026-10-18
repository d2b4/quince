(** Sums over pairs of places, for the sign of a permutation. The
    places of [Fin n] are compared through [fin_to_nat] by a Boolean
    test [a <? b] on the naturals, irreflexive, asymmetric and total on
    distinct numbers; [fin_to_nat] is injective and bounded by [n]. In a
    commutative monoid the sum over [Fin n] of a pointwise sum is the
    sum of the sums, and a double sum may be taken in either order. In
    the two-element group, a double sum of [P i j] with [P i i] false
    folds onto the pairs [i < j]: it is the double sum of
    [[i < j] ∧ (P i j ⊕ P j i)].

    Original; the sums are [sum_fin] of Combinatorics/ListSum.

    Contents:
    1. Comparing places
    2. Sums in a commutative monoid
    3. Folding a double sum in the two-element group

    Layer: Algebra.
    Dependencies: Combinatorics ListSum; Hierarchy Operations,
    Notations, Monoid; HoTT Basics, Types, Spaces.Nat, Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Combinatorics Require Import ListSum.
Local Open Scope hierarchy_scope.

(** * 1. Comparing places *)

Fixpoint nat_ltb (a b : nat) : Bool :=
  match b with
  | O => false
  | S b' => match a with O => true | S a' => nat_ltb a' b' end
  end.

Example nat_ltb_2_3 : nat_ltb 2 3 = true := idpath.

Lemma nat_ltb_irrefl (a : nat) : nat_ltb a a = false.
Proof. induction a as [| a IH]; [reflexivity | exact IH]. Qed.

Lemma nat_ltb_asym (a b : nat) : nat_ltb a b = true -> nat_ltb b a = false.
Proof.
  revert b. induction a as [| a IH]; intros [| b] p.
  - destruct (false_ne_true p).
  - reflexivity.
  - destruct (false_ne_true p).
  - exact (IH b p).
Qed.

Lemma nat_ltb_total (a b : nat) : a <> b -> xorb (nat_ltb a b) (nat_ltb b a) = true.
Proof.
  revert b. induction a as [| a IH]; intros [| b] n.
  - destruct (n idpath).
  - reflexivity.
  - reflexivity.
  - exact (IH b (fun q => n (ap S q))).
Qed.

Lemma nat_ltb_S_r (a b : nat) : nat_ltb a b = true -> nat_ltb a (S b) = true.
Proof.
  revert b. induction a as [| a IH]; intros [| b] p.
  - reflexivity.
  - reflexivity.
  - destruct (false_ne_true p).
  - exact (IH b p).
Qed.

Lemma nat_ltb_succ (a : nat) : nat_ltb a (S a) = true.
Proof. induction a as [| a IH]; [reflexivity | exact IH]. Qed.

Lemma nat_ltb_S_l_false (a b : nat) : nat_ltb a b = true -> nat_ltb (S b) a = false.
Proof.
  revert b. induction a as [| a IH]; intros [| b] p.
  - reflexivity.
  - reflexivity.
  - destruct (false_ne_true p).
  - exact (IH b p).
Qed.

Lemma fin_to_nat_bound {n : nat} (k : Fin n) : nat_ltb (fin_to_nat k) n = true.
Proof.
  induction n as [| n IH].
  - destruct k.
  - destruct k as [k | []].
    + exact (nat_ltb_S_r _ _ (IH k)).
    + exact (nat_ltb_succ n).
Qed.

Lemma fin_to_nat_inj {n : nat} (i j : Fin n) : fin_to_nat i = fin_to_nat j -> i = j.
Proof.
  induction n as [| n IH].
  - destruct i.
  - destruct i as [i | []], j as [j | []]; intro p.
    + exact (ap inl (IH i j p)).
    + pose proof (fin_to_nat_bound i) as b. change (fin_to_nat i = n) in p.
      rewrite p, nat_ltb_irrefl in b. destruct (false_ne_true b).
    + pose proof (fin_to_nat_bound j) as b. change (n = fin_to_nat j) in p.
      rewrite <- p, nat_ltb_irrefl in b. destruct (false_ne_true b).
    + reflexivity.
Qed.

(** * 2. Sums in a commutative monoid *)

Section Sums.

  Context {A : Type} `{Plus A, Zero A} `{!IsCommutativeMonoid (A := A) plus zero}.

  Lemma sum_fin_zero (n : nat) : sum_fin n (fun _ => 0) = 0.
  Proof.
    induction n as [| n IH]; [reflexivity |].
    exact (ap (fun w => w + 0) IH @ monoid_unit_l 0).
  Qed.

  Lemma sum_fin_plus (n : nat) (f g : Fin n -> A)
    : sum_fin n (fun k => f k + g k) = sum_fin n f + sum_fin n g.
  Proof.
    induction n as [| n IH].
    - exact (monoid_unit_l 0)^.
    - change (sum_fin n (fun k => f (inl k) + g (inl k)) + (f (inr tt) + g (inr tt))
              = (sum_fin n (fun k => f (inl k)) + f (inr tt))
                + (sum_fin n (fun k => g (inl k)) + g (inr tt))).
      rewrite IH. set (a := sum_fin n _). set (b := sum_fin n _).
      refine ((sg_assoc _ _ _)^ @ _ @ sg_assoc _ _ _). apply ap.
      refine (sg_assoc _ _ _ @ _ @ (sg_assoc _ _ _)^).
      exact (ap (fun w => w + _) (commonoid_comm _ _)).
  Qed.

  Lemma sum_fin_swap (n m : nat) (F : Fin n -> Fin m -> A)
    : sum_fin n (fun i => sum_fin m (fun j => F i j)) = sum_fin m (fun j => sum_fin n (fun i => F i j)).
  Proof.
    induction n as [| n IH].
    - exact (sum_fin_zero m)^.
    - change (sum_fin n (fun i => sum_fin m (fun j => F (inl i) j)) + sum_fin m (fun j => F (inr tt) j)
              = sum_fin m (fun j => sum_fin n (fun i => F (inl i) j) + F (inr tt) j)).
      rewrite (IH (fun i => F (inl i))). exact (sum_fin_plus m _ _)^.
  Qed.

End Sums.

(** * 3. Folding a double sum in the two-element group *)

#[local] Instance plus_bool_pairs : Plus Bool := xorb.
#[local] Instance zero_bool_pairs : Zero Bool := false.
#[local] Instance iscommutativemonoid_xorb_pairs : IsCommutativeMonoid (A := Bool) plus zero
  := Build_IsCommutativeMonoid _ _ _ (@group_monoid _ _ _ _ (@abgroup_group _ _ _ _ isabgroup_xorb))
       (@abgroup_comm _ _ _ _ isabgroup_xorb).

Definition fin_ltb {n : nat} (i j : Fin n) : Bool := nat_ltb (fin_to_nat i) (fin_to_nat j).

Example fin_ltb_last {n : nat} : @fin_ltb n.+1 fin_last fin_last = false := nat_ltb_irrefl n.

Lemma fin_ltb_total {n : nat} (i j : Fin n) : i <> j -> xorb (fin_ltb i j) (fin_ltb j i) = true.
Proof. intro d. apply nat_ltb_total. intro p. exact (d (fin_to_nat_inj i j p)). Qed.

Theorem fold_pairs (n : nat) (P : Fin n -> Fin n -> Bool) (diag : forall i, P i i = false)
  : sum_fin n (fun i => sum_fin n (fun j => andb (fin_ltb i j) (xorb (P i j) (P j i))))
    = sum_fin n (fun i => sum_fin n (fun j => P i j)).
Proof.
  transitivity (sum_fin n (fun i => sum_fin n (fun j => andb (fin_ltb i j) (P i j)))
                + sum_fin n (fun i => sum_fin n (fun j => andb (fin_ltb j i) (P i j)))).
  - refine (_ @ ap (plus (sum_fin n (fun i => sum_fin n (fun j => andb (fin_ltb i j) (P i j)))))
                  (sum_fin_swap n n (fun a b => andb (fin_ltb a b) (P b a)))).
    refine (_ @ sum_fin_plus n _ _). apply sum_fin_ext. intro i.
    refine (_ @ sum_fin_plus n _ _). apply sum_fin_ext. intro j.
    change (andb (fin_ltb i j) (xorb (P i j) (P j i))
            = xorb (andb (fin_ltb i j) (P i j)) (andb (fin_ltb i j) (P j i))).
    destruct (fin_ltb i j), (P i j), (P j i); reflexivity.
  - refine ((sum_fin_plus n _ _)^ @ _). apply sum_fin_ext. intro i.
    refine ((sum_fin_plus n _ _)^ @ _). apply sum_fin_ext. intro j.
    change (xorb (andb (fin_ltb i j) (P i j)) (andb (fin_ltb j i) (P i j)) = P i j).
    destruct (dec_paths i j) as [p | d].
    + destruct p. rewrite diag. destruct (fin_ltb i i); reflexivity.
    + pose proof (fin_ltb_total i j d) as t. revert t.
      destruct (fin_ltb i j), (fin_ltb j i), (P i j); intro t; try reflexivity; destruct (false_ne_true t).
Qed.
