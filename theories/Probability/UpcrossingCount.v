(** The upcrossing count of Probability/Upcrossings grows. For [a < b]
    the count is increasing, a time at which [y ≤ a] finds the automaton
    in, and from in a later time at which [b ≤ y] completes an
    upcrossing. So a sequence crossing [[a, b]] often in the sense of
    Probability/Oscillation has an unbounded count, and a bounded count
    rules such crossing out.

    Re-proved from FormalML ProbTheory/MartingaleConvergence
    ([upcrossing_var_incr], [upcrossing_times_none_bounds] and the
    pointwise step of [martingale_convergence]; the module names no
    author; IBM's FormalML project).
    Changes: stated for the two-state automaton of Probability/Upcrossings
    rather than the upcrossing times; the count unbounded along a crossing
    sequence by induction on the bound.

    Contents:
    1. The count increases
    2. Crossings raise the count
    3. A bounded count

    Layer: Probability.

    Provenance: FormalML; module ProbTheory/MartingaleConvergence
    (`upcrossing_var_incr`, `upcrossing_times_none_bounds`, lines 2460-2480
    and 2748-2756 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 3763
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Probability Require Import Upcrossings Oscillation.

Local Open Scope hierarchy_scope.

Section UpcrossingCount.

  Context (a b : R) (hab : a < b) (y : nat -> R).

  (** * 1. The count increases *)

  Lemma upc_count_succ `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : upc_count a b y n ≤ upc_count a b y (S n).
  Proof.
    clear hab. cbn. destruct (upc_in a b y n); [destruct (Rle_lt_dec b (y (S n))) |];
      pose proof Rlt_0_1; linarith.
  Qed.

  Lemma upc_count_mono `{lem : ExcludedMiddle} `{ua : Univalence} (n n' : nat) (h : (n <= n')%nat)
    : upc_count a b y n ≤ upc_count a b y n'.
  Proof.
    induction h as [| n' h IH]; [exact (Rle_refl _) |].
    exact (Rle_trans _ _ _ IH (upc_count_succ n')).
  Qed.

  Lemma upc_count_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : 0 ≤ upc_count a b y n.
  Proof. exact (upc_count_mono O n (leq_zero_l n)). Qed.

  Example upc_count_one `{lem : ExcludedMiddle} `{ua : Univalence}
      : upc_count a b y O ≤ upc_count a b y 1 := upc_count_succ O.

  (** * 2. Crossings raise the count *)

  Lemma upc_in_low `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (h : y n ≤ a) : upc_in a b y n = true.
  Proof.
    destruct n as [| n]; cbn.
    - destruct (Rle_lt_dec (y O) a) as [_ | l]; [reflexivity | apply Empty_rec; linarith].
    - destruct (upc_in a b y n).
      + destruct (Rle_lt_dec b (y (S n))) as [l | _]; [apply Empty_rec; linarith | reflexivity].
      + destruct (Rle_lt_dec (y (S n)) a) as [_ | l]; [reflexivity | apply Empty_rec; linarith].
  Qed.

  Lemma upc_cross `{lem : ExcludedMiddle} `{ua : Univalence}
      (m n : nat) (i : upc_in a b y n = true) (h : b ≤ y (S (m + n)))
    : upc_count a b y n + 1 ≤ upc_count a b y (S (m + n)).
  Proof.
    revert n i h. induction m as [| m IH]; intros n i h.
    - cbn. cbn in h. rewrite i. destruct (Rle_lt_dec b (y (S n))) as [_ | l];
        [exact (Rle_refl _) | apply Empty_rec; linarith].
    - destruct (Rle_lt_dec b (y (S n))) as [l | l].
      + refine (Rle_trans _ _ _ _ (upc_count_mono (S n) _ (leq_succ (leq_add_l n (S m))))).
        cbn. rewrite i. destruct (Rle_lt_dec b (y (S n))) as [_ | l'];
          [exact (Rle_refl _) | apply Empty_rec; linarith].
      + assert (i' : upc_in a b y (S n) = true).
        { cbn. rewrite i. destruct (Rle_lt_dec b (y (S n))) as [l' | _];
            [apply Empty_rec; linarith | reflexivity]. }
        assert (e : upc_count a b y (S n) = upc_count a b y n).
        { cbn. rewrite i. destruct (Rle_lt_dec b (y (S n))) as [l' | _];
            [apply Empty_rec; linarith | cring_paths]. }
        rewrite <- e. change (b ≤ y (S (S (m + n)))) in h.
        change (upc_count a b y (S n) + 1 ≤ upc_count a b y (S (S (m + n)))).
        rewrite <- (nat_add_succ_r m n) in h |- *. exact (IH (S n) i' h).
  Qed.

  Lemma lt_split (n n' : nat) (h : (n < n')%nat) : {m : nat & n' = S (m + n)}.
  Proof.
    induction h as [| n' h IH]; [exact (O; idpath) |].
    destruct IH as [m e]. exact (S m; ap S e).
  Qed.

  Theorem upc_count_unbounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : crosses_often y a b) (k : nat)
    : merely {n : nat & INR k ≤ upc_count a b y n}.
  Proof.
    induction k as [| k IH]; [exact (tr (O; Rle_refl 0)) |].
    strip_truncations. destruct IH as [n0 h0].
    refine (Trunc_functor (-1) _ (c n0)). intros [n [n' [[[hn hn'] la] lb]]].
    exists n'. destruct (lt_split n n' hn') as [m e]. destruct e^.
    pose proof (upc_cross m n (upc_in_low n la) lb).
    pose proof (upc_count_mono n0 n hn). change (INR (S k)) with (1 + INR k). linarith.
  Qed.

  (** * 3. A bounded count *)

  Corollary not_crosses_often `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) (hc : forall n, upc_count a b y n ≤ c)
    : ~ crosses_often y a b.
  Proof.
    intros co. pose proof (archimedes c) as t. strip_truncations. destruct t as [k hk].
    pose proof (upc_count_unbounded co k) as u. strip_truncations. destruct u as [n hn].
    pose proof (hc n). linarith.
  Qed.

End UpcrossingCount.
