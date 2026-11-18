(** A growing sequence of reals that is bounded above converges, to the
    least upper bound of its terms. The statement implies the limited
    principle of omniscience, so it is proved under [ExcludedMiddle]
    as a section hypothesis: excluded middle decides whether some term
    comes within [eps] of the bound, and if none does the bound was not
    least. A sequence growing at each step grows between any two
    indices, and one shrinking at each step shrinks; one growing from
    some index on stays above its term there, and one shrinking stays
    below.

    Original. The statements follow Rocq Stdlib's Rseries.v and
    SeqProp.v in name ([Un_growing], [EUn], [growing_cv]) with the
    truncated existential in place of Stdlib's [exists]; nothing is
    copied.

    Contents:
    1. Growing and shrinking sequences and their terms
    2. Monotone convergence

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Dist Completeness.
From Quince.Analysis Require Import Sequences.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Growing and shrinking sequences and their terms *)

Definition Un_growing (u : nat -> R) : Type := forall n : nat, u n ≤ u (S n).

Definition EUn (u : nat -> R) (x : R) : HProp := Build_HProp (merely {n : nat & x = u n}).

Example Un_growing_const : Un_growing (fun _ => 0) := fun _ => Rle_refl 0.

Lemma Un_growing_le (u : nat -> R) (g : Un_growing u) (n m : nat) : (n <= m)%nat -> u n ≤ u m.
Proof.
  intro h. induction h as [| m h IH].
  - exact (Rle_refl _).
  - exact (Rle_trans _ _ _ IH (g m)).
Qed.

Definition Un_decreasing (u : nat -> R) : Type := forall n : nat, u (S n) ≤ u n.

Example Un_decreasing_const (c : R) : Un_decreasing (fun _ => c) := fun n => Rle_refl c.

Lemma Un_decreasing_le (u : nat -> R) (d : Un_decreasing u) (n m : nat) : (n <= m)%nat -> u m ≤ u n.
Proof.
  intro h. induction h as [| m h IH].
  - exact (Rle_refl _).
  - exact (Rle_trans _ _ _ (d m) IH).
Qed.

Example Un_decreasing_le_const (c : R) : c ≤ c
  := Un_decreasing_le (fun _ => c) (Un_decreasing_const c) 1 3 _.

(** Growing, or shrinking, from [T] on: every later term is beyond the
    term at [T]. *)
Lemma growing_from (u : nat -> R) (T : nat) (g : forall k, (T <= k)%nat -> u k ≤ u (S k))
  (k : nat) : (T <= k)%nat -> u T ≤ u k.
Proof.
  intro h. induction h as [| m h IH].
  - exact (Rle_refl _).
  - exact (Rle_trans _ _ _ IH (g m h)).
Qed.

Lemma shrinking_from (u : nat -> R) (T : nat) (g : forall k, (T <= k)%nat -> u (S k) ≤ u k)
  (k : nat) : (T <= k)%nat -> u k ≤ u T.
Proof.
  intro h. induction h as [| m h IH].
  - exact (Rle_refl _).
  - exact (Rle_trans _ _ _ (g m h) IH).
Qed.

(** * 2. Monotone convergence *)

Theorem growing_cv (u : nat -> R)
  : Un_growing u -> bound (EUn u) -> {l : R & Un_cv u l}.
Proof.
  intros g hb.
  destruct (completeness (EUn u) hb (tr (u 0%nat; tr (0%nat; idpath)))) as [l [ub least]].
  exists l. intros eps Heps.
  assert (le : l - eps < l).
  { refine (Rlt_rewrite_r _ (Rlt_plus_pos (l - eps) eps Heps)). cring_paths. }
  destruct (LEM (merely {n : nat & l - eps < u n}) _) as [y | n].
  - refine (Trunc_functor (-1) _ y). intros [N hN]. exists N. intros m hm.
    apply Rdist_lt_of_bounds.
    + exact (Rlt_le_trans _ _ _ hN (Un_growing_le u g N m hm)).
    + exact (Rle_lt_trans _ _ _ (ub (u m) (tr (m; idpath))) (Rlt_plus_pos l eps Heps)).
  - refine (Empty_rec (Rlt_not_le _ _ le (least (l - eps) _))).
    intros x ex. refine (Trunc_rec _ ex). intros [k e]. destruct e^.
    destruct (Rle_lt_dec (u k) (l - eps)) as [h | h]; [exact h |].
    exact (Empty_rec (n (tr (k; h)))).
Qed.

End Classical.
