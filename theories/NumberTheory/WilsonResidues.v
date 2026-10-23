(** The nonzero residues modulo a prime as a list. [residues p m] is
    the list of the classes of [m, m - 1, ..., 1] in [zmod p]; its
    product is the class of [m!]. For [m < p] it has no repetition, its
    members are nonzero, and for [m = p - 1] every nonzero class is a
    member.

    Original, the list on which Wilson.v pairs residues with their
    inverses; Mathlib [ZMod.prod_Ico_one_prime] for the shape.

    Contents:
    1. The list and its product
    2. Membership
    3. No repetition

    Layer: NumberTheory.
    Dependencies: IntDivides, IntResidue, PrimeDivides, IntMod,
    IntModFinite; Combinatorics ListSum, ListNoDup,
    Factorial; Algebra
    QuotientGroup, IdealGenerated, QuotientRing, Divisibility; Numbers
    Int, IntAbs; Hierarchy Operations, Notations; HoTT Basics, Types,
    Spaces.Nat, Spaces.Int, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core
  Spaces.Int Spaces.List.Core.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Combinatorics Require Import ListSum ListNoDup Factorial.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import QuotientGroup IdealGenerated QuotientRing Divisibility.
From Quince.Numbers Require Import IntAbs.
From Quince.NumberTheory Require Import IntDivides IntResidue PrimeDivides IntMod
  IntModFinite.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section Residues.

  Context (p : Prime).

  Local Notation P := (int_of_nat (nat_of_prime p)).
  Local Notation cls k := (zmod_class P (int_of_nat k)).

  (** * 1. The list and its product *)

  Fixpoint residues (m : nat) : list (zmod P)
    := match m with
       | O => nil
       | S k => cls (S k) :: residues k
       end.

  Lemma residues_prod (m : nat) : list_prod (residues m) = cls (factorial m).
  Proof.
    induction m as [| m IH]; [reflexivity |].
    refine (ap (mult (cls (S m))) IH @ _).
    exact (ap (zmod_class P) (int_nat_mul (S m) (factorial m))).
  Qed.

  (** * 2. Membership *)

  Lemma zmod_class_nonzero (k : nat) (hk : (0 < k)%nat) (hkp : (k < p)%nat) : cls k <> 0.
  Proof.
    intro e. pose proof (fst (zmod_zero_iff P _) e) as d.
    pose proof (multiples_of_int_abs_le _ _ d) as b. rewrite !int_abs_of_nat in b.
    refine (lt_irrefl _ (lt_lt_leq_trans hkp (b _))).
    intro z. pose proof (ap int_abs z) as z'. rewrite int_abs_of_nat in z'.
    destruct z'^. exact (lt_irrefl 0 hk).
  Qed.

  Lemma inlist_residues (m k : nat) (hk : (0 < k)%nat) (hkm : (k <= m)%nat)
    : InList (cls k) (residues m).
  Proof.
    induction m as [| m IH].
    - destruct k; [elim (lt_irrefl 0 hk) | elim (not_lt_zero_r _ hkm)].
    - destruct (equiv_leq_lt_or_eq hkm) as [l | e].
      + exact (inr (IH (leq_pred' l))).
      + exact (inl (ap (fun j => cls j) e^)).
  Qed.

  Lemma residues_inlist (m : nat) (y : zmod P) (i : InList y (residues m))
    : {k : nat & ((0 < k)%nat * (k <= m)%nat * (cls k = y))%type}.
  Proof.
    induction m as [| m IH]; [elim i |].
    destruct i as [e | j].
    - exact (S m; (_, leq_refl _, e)).
    - destruct (IH j) as [k [[hk hkm] e]]. exact (k; (hk, leq_succ_r hkm, e)).
  Qed.

  Lemma residues_nonzero (m : nat) (hm : (m < p)%nat) (y : zmod P) (i : InList y (residues m))
    : y <> 0.
  Proof.
    destruct (residues_inlist m y i) as [k [[hk hkm] []]].
    exact (zmod_class_nonzero k hk (lt_leq_lt_trans hkm hm)).
  Qed.

  Lemma residues_full (y : zmod P) (ny : y <> 0) : InList y (residues (nat_pred p)).
  Proof.
    pose (hp := lt_zero_prime p).
    pose (r := zmod_residue p hp y).
    refine (transport (fun w => InList w _) (zmod_of_residue p hp y) _).
    change (InList (cls r.1) (residues (nat_pred p))).
    apply inlist_residues.
    - assert (nz : r.1 <> 0%nat).
      { intro z. apply ny. refine ((zmod_of_residue p hp y)^ @ _).
        change (cls r.1 = 0). rewrite z. reflexivity. }
      revert nz. destruct r.1 as [| j]; intro nz; [elim (nz idpath) | exact _].
    - apply leq_pred'. rewrite (nat_succ_pred p hp). exact r.2.
  Qed.

  (** * 3. No repetition *)

  Lemma residues_nodup (m : nat) (hm : (m < p)%nat) : list_nodup (residues m).
  Proof.
    induction m as [| m IH]; [exact tt |].
    refine (_, IH (lt_trans _ hm)).
    intro i. destruct (residues_inlist m _ i) as [k [[hk hkm] e]].
    pose proof (fst (zmod_path_iff P _ _) e) as d.
    pose proof (nat_residue_unique p k (S m) (lt_leq_lt_trans hkm (lt_trans _ hm)) hm d) as z.
    exact (lt_irrefl m (transport (fun j => (j <= m)%nat) z hkm)).
  Qed.

End Residues.

Example residues_prod_7
  : zmod_eqb 7%int (list_prod (residues (7%nat; isprime_7) 6)) (- one) = true := idpath.
