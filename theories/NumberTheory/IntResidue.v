(** The least non-negative residue of an integer modulo a positive
    natural [n]: [int_residue n x] is the natural [r < n] with [n]
    dividing [x - r], and it is the only one. For a natural [m] it is
    the kernel's [m mod n]; for [- (m + 1)] it is
    [(n - (m + 1) mod n) mod n]. Two naturals below [n] whose
    difference [n] divides are equal.

    Original, with Rocq Stdlib 9.1.0 as the statement list only:
    [Z.mod_pos_bound] (ZArith/BinInt.v, line 789) and the case
    [0 <= r < b] of [Z.mod_unique] (Numbers/Integer/Abstract/
    ZDivFloor.v, line 100), with [n] dividing [x - r] in place of an
    explicit quotient. [Z.mod_divide] (Numbers/Integer/Abstract/
    ZLcm.v, line 89), that [x mod n = 0] exactly when [n] divides [x],
    is not proved here. Over Combinatorics/NatDivision
    ([nat_div_mod_spec''], [nat_mod_lt_r]).

    Contents:
    1. Residues below [n] are determined by their class
    2. The residue of an integer

    Layer: NumberTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  Spaces.Int.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid Group
  CRingTactic.
From Quince.Numbers Require Import Int IntOrder.
From Quince.Algebra Require Import IdealGenerated Divisibility.
From Quince.Numbers Require Import IntAbs.
From Quince.NumberTheory Require Import IntDivides.

Local Open Scope hierarchy_scope.

(** * 1. Residues below [n] are determined by their class *)

Lemma int_abs_sub_lt (n r s : nat) (hr : (r < n)%nat) (hs : (s < n)%nat)
  : (int_abs ((int_of_nat r - int_of_nat s)%hierarchy) < n)%nat.
Proof.
  destruct (leq_dichotomy s r) as [l | g].
  - refine (transport (fun k => (k < n)%nat) _ (lt_leq_lt_trans (leq_sub_l r s) hr)).
    exact ((int_abs_of_nat _)^ @ ap int_abs (int_nat_sub r s l)^).
  - refine (transport (fun k => (k < n)%nat) _ (lt_leq_lt_trans (leq_sub_l s r) hs)).
    refine ((int_abs_of_nat _)^ @ ap int_abs (int_nat_sub s r (leq_lt g))^ @ _).
    exact ((int_abs_neg _)^ @ ap int_abs (int_sub_neg _ _)^).
Qed.

Lemma nat_residue_unique (n r s : nat) (hr : (r < n)%nat) (hs : (s < n)%nat)
  (d : multiples_of (int_of_nat n) (int_of_nat r - int_of_nat s)) : r = s.
Proof.
  destruct (dec (int_of_nat r - int_of_nat s = 0)) as [z | nz].
  - exact ((int_abs_of_nat r)^ @ ap int_abs (group_eq_of_op_inv (op := plus) _ _ z)
           @ int_abs_of_nat s).
  - pose proof (multiples_of_int_abs_le _ _ d nz) as l. rewrite int_abs_of_nat in l.
    elim (lt_irrefl n (lt_leq_lt_trans l (int_abs_sub_lt n r s hr hs))).
Qed.

(** [n] divides [m - m mod n]. *)
Lemma nat_residue_spec (n m : nat)
  : multiples_of (int_of_nat n) (int_of_nat m - int_of_nat (m mod n)%nat).
Proof.
  refine (transport (multiples_of (int_of_nat n)) (int_nat_sub m _ (nat_mod_leq_l m n))^ _).
  refine (transport (fun k => multiples_of (int_of_nat n) (int_of_nat k))
            (nat_div_mod_spec'' m n)^ _).
  exact (tr (int_of_nat (m / n)%nat; int_mul_comm _ _ @ int_nat_mul n _)).
Qed.

(** * 2. The residue of an integer *)

Definition int_residue (n : nat) (x : Int) : nat
  := match x with
     | negS m => ((n - (S m) mod n) mod n)%nat
     | _ => (int_abs x mod n)%nat
     end.

Example int_residue_neg7 : int_residue 5 (- 7%int) = 3%nat := idpath.
Example int_residue_12 : int_residue 5 12%int = 2%nat := idpath.

Section Residue.

  Context (n : nat) (hn : (0 < n)%nat).

  Lemma int_residue_lt (x : Int) : (int_residue n x < n)%nat.
  Proof. destruct x; exact (nat_mod_lt_r _ _ hn). Qed.

  Lemma int_residue_spec (x : Int)
    : multiples_of (int_of_nat n) (x - int_of_nat (int_residue n x)).
  Proof.
    destruct x as [m | | m]; [| exact (nat_residue_spec n 0) | exact (nat_residue_spec n (S m))].
    change (multiples_of (int_of_nat n)
              (- int_of_nat (S m) - int_of_nat ((n - (S m) mod n) mod n)%nat)).
    pose proof (nat_residue_spec n (S m)) as a.
    pose proof (nat_residue_spec n (n - (S m) mod n)) as b.
    rewrite <- (int_nat_sub n _ (leq_lt (nat_mod_lt_r (S m) n hn))) in b.
    change (multiples_of (int_of_nat n) ((int_of_nat n - int_of_nat ((S m) mod n)%nat)
              - int_of_nat ((n - (S m) mod n) mod n)%nat)) in b.
    refine (transport (multiples_of (int_of_nat n)) _
              (multiples_of_minus _ _ _
                 (multiples_of_plus _ _ _ (multiples_of_neg _ _ a) b) (multiples_of_refl _))).
    cring_paths.
  Qed.

  Lemma int_residue_unique (x : Int) (r : nat) (hr : (r < n)%nat)
    (d : multiples_of (int_of_nat n) (x - int_of_nat r)) : int_residue n x = r.
  Proof.
    apply (nat_residue_unique n _ _ (int_residue_lt x) hr).
    refine (transport (multiples_of (int_of_nat n)) _
              (multiples_of_minus _ _ _ d (int_residue_spec x))).
    cring_paths.
  Qed.

End Residue.
