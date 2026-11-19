(** Dyadic step functions below a real [a ≥ 0]:
    [dyadic_step m a = Σ_{k < 4ᵐ} 2⁻ᵐ 1{(k + 1) 2⁻ᵐ < a}], a finite sum
    of indicators of the strict superlevels [a > (k + 1) 2⁻ᵐ]. Each is
    nonnegative and at most [a] ([dyadic_step_le]), they increase with
    [m] ([dyadic_step_mono]: the levels of [m] are the odd-numbered
    levels of [m + 1]), and they come within [ε] of [a]
    ([dyadic_step_approx]), so [of_real a] is their supremum in
    [ennreal] ([le_sup_dyadic_step]). Differential/DiffeoLsc integrates
    them, one open superlevel set at a time. The levels are
    Topology/Dyadic's [dyadic (k + 1) m]. Examples: [level_step 0 1],
    [dyadic_count 2], [step_sum] of one term, [dyadic_step 0].

    Original; the dyadic approximation of a function from below, here
    by strict superlevels so that a lower semicontinuous function gives
    open sets.

    Contents:
    1. Steps
    2. Bounds
    3. Increase with the level
    4. Approximation and the supremum
    5. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import NatDouble.
From Quince.Analysis Require Import HalfPow.
From Quince.Topology Require Import Dyadic.
From Quince.Measure Require Import ExtendedReal ExtendedSeries ExtendedArith ExtendedSup
  ExtendedScaling.

Local Open Scope hierarchy_scope.

(** * 1. Steps *)

(** [level_step t a] is [1] when [t < a], else [0]. *)
Definition level_step `{lem : ExcludedMiddle} `{ua : Univalence} (t a : R) : R
  := match Rle_lt_dec a t with inl _ => 0 | inr _ => 1 end.

Lemma level_step_in `{lem : ExcludedMiddle} `{ua : Univalence}
  (t a : R) (p : t < a) : level_step t a = 1.
Proof.
  unfold level_step. destruct (Rle_lt_dec a t) as [l | l]; [| reflexivity].
  apply Empty_rec. linarith.
Qed.

Lemma level_step_out `{lem : ExcludedMiddle} `{ua : Univalence}
  (t a : R) (p : a ≤ t) : level_step t a = 0.
Proof.
  unfold level_step. destruct (Rle_lt_dec a t) as [l | l]; [reflexivity |].
  apply Empty_rec. linarith.
Qed.

Lemma level_step_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (t a : R) : 0 ≤ level_step t a.
Proof.
  unfold level_step.
  destruct (Rle_lt_dec a t); [exact (Rle_refl 0) | exact (Rlt_le_incl _ _ Rlt_0_1)].
Qed.

Lemma level_step_le_one `{lem : ExcludedMiddle} `{ua : Univalence} (t a : R) : level_step t a ≤ 1.
Proof.
  unfold level_step.
  destruct (Rle_lt_dec a t); [exact (Rlt_le_incl _ _ Rlt_0_1) | exact (Rle_refl 1)].
Qed.

Lemma level_step_anti `{lem : ExcludedMiddle} `{ua : Univalence}
  (t t' a : R) (p : t ≤ t') : level_step t' a ≤ level_step t a.
Proof.
  destruct (Rle_lt_dec a t) as [l | l].
  - rewrite (level_step_out t' a (Rle_trans _ _ _ l p)), (level_step_out t a l).
    exact (Rle_refl 0).
  - rewrite (level_step_in t a l). exact (level_step_le_one t' a).
Qed.

(** [4ᵐ] levels at stage [m], so that the top level [2ᵐ] grows. *)
Fixpoint dyadic_count (m : nat) : nat
  := match m with 0%nat => 1%nat | S m => nat_double (nat_double (dyadic_count m)) end.

(** The first [N] levels [(k + 1) 2⁻ᵐ], each of weight [2⁻ᵐ]. *)
Definition step_sum `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (a : R) (N : nat) : R
  := sum_range (fun k => half_pow m * level_step (dyadic (S k) m) a) N.

Definition dyadic_step `{lem : ExcludedMiddle} `{ua : Univalence}
  (m : nat) (a : R) : R := step_sum m a (dyadic_count m).

(** * 2. Bounds *)

Lemma step_sum_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
  (m : nat) (a : R) (N : nat) : 0 ≤ step_sum m a N.
Proof.
  apply sum_range_nonneg. intros k _.
  exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (half_pow_pos m)) (level_step_nonneg _ _)).
Qed.

Lemma step_sum_le_dyadic `{lem : ExcludedMiddle} `{ua : Univalence}
  (m : nat) (a : R) (N : nat) : step_sum m a N ≤ dyadic N m.
Proof.
  induction N as [| N IH].
  - change (0 ≤ INR 0 * half_pow m). assert (e : INR 0 * half_pow m = 0) by (cbn; cring_paths).
    rewrite e. exact (Rle_refl 0).
  - change (step_sum m a N + half_pow m * level_step (dyadic (S N) m) a ≤ dyadic (S N) m).
    pose proof (dyadic_S N m) as d. pose proof (level_step_le_one (dyadic (S N) m) a) as l1.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (half_pow_pos m)) l1) as l2.
    assert (e : half_pow m * 1 = half_pow m) by cring_paths. rewrite e in l2. linarith.
Qed.

Lemma step_sum_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (m : nat) (a : R) (N : nat) (ha : 0 ≤ a) : step_sum m a N ≤ a.
Proof.
  induction N as [| N IH]; [exact ha |].
  change (step_sum m a N + half_pow m * level_step (dyadic (S N) m) a ≤ a).
  destruct (Rle_lt_dec a (dyadic (S N) m)) as [l | l].
  - rewrite (level_step_out _ _ l). assert (e : half_pow m * 0 = 0) by cring_paths.
    rewrite e. linarith.
  - rewrite (level_step_in _ _ l). pose proof (step_sum_le_dyadic m a N).
    pose proof (dyadic_S N m). assert (e : half_pow m * 1 = half_pow m) by cring_paths.
    rewrite e. linarith.
Qed.

Corollary dyadic_step_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
  (m : nat) (a : R) : 0 ≤ dyadic_step m a.
Proof. exact (step_sum_nonneg m a _). Qed.

Corollary dyadic_step_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (m : nat) (a : R) (ha : 0 ≤ a) : dyadic_step m a ≤ a.
Proof. exact (step_sum_le m a _ ha). Qed.

(** Either every level so far lies below [a], or the sum is within one
    step of [a]. *)
Lemma step_sum_lower `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (a : R) (N : nat)
  : (dyadic N m ≤ step_sum m a N) + (a - half_pow m ≤ step_sum m a N).
Proof.
  induction N as [| N IH].
  - left. change (INR 0 * half_pow m ≤ 0).
    assert (e : INR 0 * half_pow m = 0) by (cbn; cring_paths). rewrite e. exact (Rle_refl 0).
  - change ((dyadic (S N) m ≤ step_sum m a N + half_pow m * level_step (dyadic (S N) m) a)
            + (a - half_pow m ≤ step_sum m a N + half_pow m * level_step (dyadic (S N) m) a)).
    pose proof (dyadic_S N m) as d.
    destruct (Rle_lt_dec a (dyadic (S N) m)) as [l | l].
    + rewrite (level_step_out _ _ l). assert (e : half_pow m * 0 = 0) by cring_paths.
      rewrite e. right. destruct IH as [i | i]; linarith.
    + rewrite (level_step_in _ _ l). assert (e : half_pow m * 1 = half_pow m) by cring_paths.
      rewrite e. pose proof (half_pow_pos m). destruct IH as [i | i]; [left | right]; linarith.
Qed.

(** * 3. Increase with the level *)

Lemma sum_range_double `{ua : Univalence} (f : nat -> R) (N : nat)
  : sum_range f (nat_double N) = sum_range (fun k => f (nat_double k) + f (S (nat_double k))) N.
Proof.
  induction N as [| N IH]; [reflexivity |].
  change (sum_range f (nat_double N) + f (nat_double N) + f (S (nat_double N))
          = sum_range (fun k => f (nat_double k) + f (S (nat_double k))) N
            + (f (nat_double N) + f (S (nat_double N)))).
  rewrite IH. cring_paths.
Qed.

(** Level [k] of stage [m] is level [2k + 1] of stage [m + 1], and level
    [2k] there lies below it. *)
Theorem dyadic_step_mono `{lem : ExcludedMiddle} `{ua : Univalence}
  (m : nat) (a : R) : dyadic_step m a ≤ dyadic_step (S m) a.
Proof.
  unfold dyadic_step, step_sum.
  refine (transitivity _ (sum_range_le_length _ _ _ _
                            (nat_le_double (nat_double (dyadic_count m))))).
  2:{ intros k.
      exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (half_pow_pos _)) (level_step_nonneg _ _)). }
  rewrite sum_range_double. apply sum_range_le. intros k _.
  pose proof (dyadic_double (S k) m) as e.
  change (nat_double (S k)) with (S (S (nat_double k))) in e.
  change (half_pow m * level_step (dyadic (S k) m) a
          ≤ half_pow (S m) * level_step (dyadic (S (nat_double k)) (S m)) a
            + half_pow (S m) * level_step (dyadic (S (S (nat_double k))) (S m)) a).
  rewrite e. pose proof (dyadic_S (S (nat_double k)) (S m)) as d. rewrite e in d.
  assert (l : dyadic (S (nat_double k)) (S m) ≤ dyadic (S k) m)
    by (pose proof (half_pow_pos (S m)); linarith).
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (half_pow_pos (S m)))
                (level_step_anti _ _ a l)) as q.
  pose proof (half_pow_halves m) as hh.
  assert (r : half_pow m * level_step (dyadic (S k) m) a
              = half_pow (S m) * level_step (dyadic (S k) m) a
                + half_pow (S m) * level_step (dyadic (S k) m) a).
  { rewrite <- hh. cring_paths. }
  rewrite r. linarith.
Qed.

(** * 4. Approximation and the supremum *)

(** The top level [2ᵐ] of stage [m] is at least [m + 1]. *)
Lemma dyadic_count_top `{lem : ExcludedMiddle} `{ua : Univalence}
  (m : nat) : 1 + INR m ≤ dyadic (dyadic_count m) m.
Proof.
  induction m as [| m IH].
  - unfold dyadic. cbn. assert (e : (1 + 0) * 1 = 1 + (0 : R)) by cring_paths.
    rewrite e. exact (Rle_refl _).
  - change (dyadic (nat_double (nat_double (dyadic_count m))) (S m)) with
      (dyadic (nat_double (nat_double (dyadic_count m))) (S m)).
    rewrite dyadic_double. unfold dyadic in *. rewrite INR_double.
    change (1 + (1 + INR m) ≤ 2 * INR (dyadic_count m) * half_pow m).
    pose proof (INR_nonneg m).
    assert (e : 2 * INR (dyadic_count m) * half_pow m = 2 * (INR (dyadic_count m) * half_pow m))
      by cring_paths.
    rewrite e. change (2 : R) with (1 + 1 : R). linarith.
Qed.

Lemma half_pow_add_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (n k : nat) : half_pow (n + k) ≤ half_pow k.
Proof.
  induction n as [| n IH]; [exact (Rle_refl _) |].
  pose proof (half_pow_halves (n + k)) as e. pose proof (half_pow_pos (S (n + k))).
  change (half_pow (S (n + k)) ≤ half_pow k). linarith.
Qed.

Theorem dyadic_step_approx `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : R) (ha : 0 ≤ a) (eps : R) (pe : 0 < eps)
  : merely {m : nat & a - eps ≤ dyadic_step m a}.
Proof.
  pose proof (half_pow_small eps pe) as s. pose proof (archimedes a) as t.
  strip_truncations. destruct s as [m1 s], t as [n t].
  apply tr. exists (n + m1)%nat.
  pose proof (half_pow_add_le n m1). pose proof (dyadic_count_top (n + m1)).
  pose proof (INR_le _ _ (leq_add_r n m1)).
  destruct (step_sum_lower (n + m1) a (dyadic_count (n + m1))) as [l | l];
    unfold dyadic_step; linarith.
Qed.

(** [a] is the supremum of its dyadic steps, in [ennreal]. *)
Theorem le_sup_dyadic_step `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (a : R) (ha : 0 ≤ a)
  : of_real a ≤ sup_seq (fun m => of_real (dyadic_step m a)).
Proof.
  apply le_of_frac. intros k.
  change (inl (frac k)) with (fin (frac k).1 (frac k).2).
  rewrite <- of_real_fin, (of_real_mult_nonneg _ _ (frac k).2).
  destruct (Rle_lt_dec a 0) as [l | l].
  - refine (transitivity (of_real_le _ _ _) (le_sup_seq _ 0%nat)).
    rewrite (Rle_antisym _ _ l ha). assert (e : (frac k).1 * 0 = 0) by cring_paths.
    rewrite e. exact (dyadic_step_nonneg 0 0).
  - pose proof (Rmult_lt_0_compat _ _ l (Rinv_pos _ (INR_S_pos k))) as pe.
    pose proof (dyadic_step_approx a ha _ pe) as s. strip_truncations. destruct s as [m s].
    refine (transitivity (of_real_le _ _ _) (le_sup_seq _ m)).
    assert (e : (frac k).1 * a = a - a * / INR (S k)) by (rewrite frac_eq; cring_paths).
    rewrite e. exact s.
Qed.

(** * 5. Examples *)

Example level_step_below `{lem : ExcludedMiddle} `{ua : Univalence}
  : level_step 0 1 = 1 := level_step_in 0 1 Rlt_0_1.

Example dyadic_count_two : dyadic_count 2 = 16%nat := idpath.

Example step_sum_one `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (a : R)
  : step_sum m a 1 = 0 + half_pow m * level_step (dyadic 1 m) a := idpath.

Example dyadic_step_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : R) : dyadic_step 0 a = step_sum 0 a 1 := idpath.
