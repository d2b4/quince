(** Products and sums over [i < n] with one marked index: a product
    whose factors are [1] below [n] is [1] ([prod_range_all_one]); one
    whose factors are [1] off [j < n] is its [j]-th factor
    ([prod_range_pick]), and a sum whose terms are [0] off [j] is its
    [j]-th term ([sum_range_pick]); a product of [v]s with [u] at an
    index [j ≥ n] is a power of [v] ([prod_range_off]), and trading the
    [u] at [j < n] for a [v] multiplies by [u / v]
    ([prod_range_swap]). Statistics/CramerLower computes
    [E[e^{λSₙ}(Sₙ - nb)²]] with them. Until known defect S22-6 moved
    them here (2026-11-11), with their statements unchanged, they were a
    section of Statistics/CramerTilt.

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.Analysis Require Import InfiniteProduct.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Lemma prod_range_all_one (a : nat -> R) (n : nat) (h1 : forall i, (i < n)%nat -> a i = 1)
  : prod_range a n = 1.
Proof.
  induction n as [|m IH]; [reflexivity |].
  rewrite prod_range_S, IH, h1; [cring_paths | exact (leq_refl _) |].
  intros i hi. exact (h1 i (lt_succ_r hi)).
Qed.

(** A product whose factors are [1] off [j < n] is its [j]-th factor. *)
Lemma prod_range_pick (y : nat -> R) (j n : nat) (hj : (j < n)%nat)
  : prod_range (fun i => if dec (i = j) then y i else 1) n = y j.
Proof.
  induction n as [|m IH]; [destruct (not_lt_zero_r _ hj) |].
  rewrite prod_range_S. destruct (leq_succ_dichotomy hj) as [e | l].
  - pose proof (path_nat_succ _ _ e) as e'. destruct e'.
    rewrite prod_range_all_one.
    + destruct (dec (j = j)) as [_ | ne]; [cring_paths | destruct (ne idpath)].
    + intros i hi. destruct (dec (i = j)) as [p | _]; [| reflexivity].
      destruct p. destruct (lt_irrefl _ hi).
  - rewrite (IH l). destruct (dec (m = j)) as [p | _]; [| cring_paths].
    destruct p. destruct (lt_irrefl _ l).
Qed.

Lemma prod_range_off (u v : R) (j n : nat) (hj : (n <= j)%nat)
  : prod_range (fun i => if dec (i = j) then u else v) n = prod_range (fun _ => v) n.
Proof.
  apply fold_range_ext. intros i hi. destruct (dec (i = j)) as [p | _]; [| reflexivity].
  destruct p. destruct (lt_irrefl _ (leq_trans hi hj)).
Qed.

(** Trading the [j]-th factor [u] of a product of [v]s for a [v]. *)
Lemma prod_range_swap (u v : R) (j n : nat) (hj : (j < n)%nat)
  : prod_range (fun i => if dec (i = j) then u else v) n * v = u * prod_range (fun _ => v) n.
Proof.
  induction n as [|m IH]; [destruct (not_lt_zero_r _ hj) |].
  rewrite !prod_range_S. destruct (leq_succ_dichotomy hj) as [e | l].
  - pose proof (path_nat_succ _ _ e) as e'. destruct e'.
    rewrite (prod_range_off u v j j (leq_refl _)).
    destruct (dec (j = j)) as [_ | ne]; [cring_paths | destruct (ne idpath)].
  - destruct (dec (m = j)) as [p | _].
    + destruct p. destruct (lt_irrefl _ l).
    + transitivity ((prod_range (fun i => if dec (i = j) then u else v) m * v) * v);
        [cring_paths |].
      rewrite (IH l). cring_paths.
Qed.

Lemma sum_range_pick (u : R) (j n : nat) (hj : (j < n)%nat)
  : sum_range (fun k => if dec (k = j) then u else 0) n = u.
Proof.
  induction n as [|m IH]; [destruct (not_lt_zero_r _ hj) |].
  change (sum_range (fun k => if dec (k = j) then u else 0) m
          + (if dec (m = j) then u else 0) = u).
  destruct (leq_succ_dichotomy hj) as [e | l].
  - pose proof (path_nat_succ _ _ e) as e'. destruct e'.
    assert (z : sum_range (fun k => if dec (k = j) then u else 0) j = 0).
    { transitivity (sum_range (fun _ => 0) j).
      - apply fold_range_ext. intros i hi. destruct (dec (i = j)) as [p | _]; [| reflexivity].
        destruct p. destruct (lt_irrefl _ hi).
      - rewrite sum_range_const. cring_paths. }
    rewrite z. destruct (dec (j = j)) as [_ | ne]; [cring_paths | destruct (ne idpath)].
  - rewrite (IH l). destruct (dec (m = j)) as [p | _]; [| cring_paths].
    destruct p. destruct (lt_irrefl _ l).
Qed.

End Classical.
