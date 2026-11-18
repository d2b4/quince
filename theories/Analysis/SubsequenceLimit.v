(** The subsequence principle: a real sequence converges to [l] when
    every subsequence has a further subsequence converging to [l]
    ([Un_cv_of_subseq]). [Sequences.Un_cv_subseq] is the converse.

    If [u] does not converge to [l], then for some [ε > 0] every [N]
    has an [n ≥ N] with [|u n - l| ≥ ε]; [BoundedSearch.minimal_n]
    picks one, decided by excluded middle, and iterating the choice
    ([iterate_index]) gives a subsequence staying [ε] away from [l],
    which no further subsequence can make converge to [l].

    Original. Avigad, Hölzl and Serafin, "A formally verified proof of
    the central limit theorem", arXiv 1405.7012v3, section 4.4, p. 30,
    use this principle, in words, in steps 2 and 6 of their outline of
    Lévy's continuity theorem.

    Contents:
    1. An index from a choice of later terms
    2. The subsequence principle
    3. Examples

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Order Inequalities Dist.
From Quince.Combinatorics Require Import BoundedSearch.
From Quince.Analysis Require Import Sequences MonotoneSubsequence.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. An index from a choice of later terms *)

(** Given [g] with [n ≤ g n], the index [g 0, g (g 0 + 1), ...]: each
    term is [g] of one more than the last. *)
Fixpoint iterate_index (g : nat -> nat) (k : nat) : nat
  := match k with
     | O => g O
     | S k => g (S (iterate_index g k))
     end.

Lemma iterate_index_increasing (g : nat -> nat) (hg : forall n, (n <= g n)%nat)
  : increasing_index (iterate_index g).
Proof. intros k. exact (hg (S (iterate_index g k))). Qed.

(** Every term of [iterate_index g] is a value of [g]. *)
Lemma iterate_index_range (g : nat -> nat) (P : nat -> Type) (hP : forall n, P (g n)) (k : nat)
  : P (iterate_index g k).
Proof. destruct k; apply hP. Qed.

(** * 2. The subsequence principle *)

Theorem Un_cv_of_subseq (u : nat -> R) (l : R)
  (h : forall φ, increasing_index φ
       -> merely {ψ : nat -> nat & increasing_index ψ * Un_cv (fun k => u (φ (ψ k))) l})
  : Un_cv u l.
Proof.
  intros eps he.
  destruct (LEM (merely {N : nat & forall n : nat, (N <= n)%nat -> Rdist (u n) l < eps}) _)
    as [y | nc]; [exact y |].
  (* Past every [N], a term at least [ε] from [l]. *)
  pose (P := fun N n => ((N <= n)%nat * (eps ≤ Rdist (u n) l))).
  assert (far : forall N, {n : nat & P N n}).
  { intros N. apply minimal_n.
    - intros n. exact _.
    - intros n. exact _.
    - destruct (LEM (hexists (P N)) _) as [e | ne]; [exact e |].
      refine (Empty_rec (nc (tr (N; fun n hn => _)))).
      destruct (Rle_lt_dec eps (Rdist (u n) l)) as [b | b]; [| exact b].
      destruct (ne (tr (n; (hn, b)))). }
  pose (g := fun N => (far N).1).
  assert (hg : forall N, (N <= g N)%nat) by exact (fun N => fst (far N).2).
  refine (Trunc_rec _ (h _ (iterate_index_increasing g hg))). intros [ψ [_ cv]].
  refine (Trunc_rec _ (cv eps he)). intros [N hN].
  destruct (Rlt_not_le _ _ (hN N (leq_refl N))
              (iterate_index_range g (fun n => eps ≤ Rdist (u n) l) (fun n => snd (far n).2) (ψ N))).
Qed.

(** * 3. Examples *)

(** Doubling from [0]: [0], then [2 (0 + 1) = 2], then [2 (2 + 1) = 6]. *)
Example iterate_index_double : iterate_index (fun n => (n + n)%nat) 2 = 6%nat.
Proof. reflexivity. Qed.

Example iterate_index_identity (k : nat) : iterate_index (fun n => n) k = k.
Proof. destruct k; [reflexivity |]. induction k; [reflexivity |]. exact (ap S IHk). Qed.

End Classical.
