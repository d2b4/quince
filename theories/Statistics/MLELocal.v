(** Local tools for the asymptotic normality of maximum likelihood
    (MLENormal). With [Δ = θ̂ - θ₀], the score sum [S₀] at [θ₀], the sum
    [D] of second derivatives at [θ₀] and a scale [c], the factor
    [h = (- D + (S₀ + Δ D) / Δ) / c²] ([mle_factor]) satisfies
    [c Δ h = S₀ / c] whenever [Δ = 0] forces [S₀ = 0]
    ([mle_factor_mult]), and stays within
    [|- D / c² - 1| + |Δ| r / c²] of [1] when [|S₀ + Δ D| ≤ Δ² r]
    ([mle_factor_dist]); at [Δ = 0] the quotient is [/ 0 = 0]. It is
    measurable in measurable [S₀], [D] and [Δ] ([measurable_mle_factor],
    through MeasurableInverse). The second-order Taylor bound of
    TaylorLocal, summed over a sample, bounds the score sum's remainder
    near [θ₀] by [(θ - θ₀)² Σ M(Y k)] ([score_sum_taylor]). Mutually
    independent observations are pairwise independent in WaldSample's
    sense ([pairwise_of_independent_seq], by Independence's
    [mutual_pairwise]).

    Original; tools for steps 3 and 4 of the route in the repository's
    hints for section 22, "Maximum likelihood (b)".

    Contents:
    1. The factor
    2. The Taylor bound for the score sum
    3. Examples

    Layer: Statistics.
    Dependencies: FisherInformation, WaldSample; Probability
    Independence, IndependentSample; Measure SigmaAlgebra,
    MeasurableMap, Borel, MeasurableReal, MeasurableInverse; Analysis
    Derivatives, TaylorLocal, AbsoluteSeries; Reals Axioms, Derived,
    Ring, Order, Inequalities, Abs, AbsTriangle, Dist; Numbers Linarith;
    Hierarchy Operations, Notations, Subsets, RangeSum, OrderedSquares;
    HoTT Basics, Types, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Subsets RangeSum OrderedSquares.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Derivatives TaylorLocal AbsoluteSeries.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal MeasurableInverse.
From Quince.Probability Require Import Independence IndependentSample.
From Quince.Statistics Require Import FisherInformation WaldSample.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The factor *)

(** [(- d + (s₀ + Δ d) / Δ) / c²]; at [Δ = 0] the quotient is [0]. *)
Definition mle_factor (s0 d dl c : R) : R := (- d + (s0 + dl * d) * / dl) * / (c * c).

Lemma mle_factor_mult `{ExcludedMiddle} (s0 d dl c : R) (hc : c <> 0) (h0 : dl = 0 -> s0 = 0)
  : c * dl * mle_factor s0 d dl c = s0 * / c.
Proof.
  unfold mle_factor. destruct (dec (dl = 0)) as [z | z].
  - rewrite (h0 z), z. ring_paths.
  - assert (cc : c * c <> 0) by (intro e; exact (hc (square_zero c e))).
    assert (e1 : dl * (- d + (s0 + dl * d) * / dl) = s0 + (dl / dl - 1) * (s0 + dl * d))
      by ring_paths.
    assert (e2 : c * dl * ((- d + (s0 + dl * d) * / dl) * / (c * c))
                 = (dl * (- d + (s0 + dl * d) * / dl)) * (c * / (c * c))) by ring_paths.
    assert (e3 : c * / (c * c) = (c / c) * (c * / (c * c))) by (rewrite (Rinv_l c hc); ring_paths).
    assert (e4 : (c / c) * (c * / (c * c)) = / c * ((c * c) / (c * c))) by ring_paths.
    rewrite e2, e1, (Rinv_l dl z), e3, e4, (Rinv_l _ cc). ring_paths.
Qed.

Lemma mle_factor_dist `{ExcludedMiddle} (s0 d dl c r : R) (hr : 0 ≤ r)
  (ht : Rabs (s0 + dl * d) ≤ dl * dl * r)
  : Rdist (mle_factor s0 d dl c) 1 ≤ Rdist (- d * / (c * c)) 1 + Rabs dl * (r * / (c * c)).
Proof.
  set (q := (s0 + dl * d) * / dl).
  assert (hq : Rabs q ≤ Rabs dl * r).
  { unfold q. destruct (dec (dl = 0)) as [z | z].
    - rewrite z, Rinv_0. assert (e : (s0 + 0 * d) * 0 = 0) by ring_paths. rewrite e, Rabs_R0.
      assert (e2 : 0 * r = 0) by ring_paths. rewrite e2. exact (Rle_refl 0).
    - rewrite Rabs_mult, (Rabs_inv _ z).
      assert (pz : 0 < Rabs dl) by exact (Rabs_pos_lt _ z).
      assert (sq : dl * dl * r = Rabs dl * Rabs dl * r).
      { rewrite <- Rabs_mult. rewrite (Rabs_pos_eq (dl * dl) (Rle_0_sqr dl)). reflexivity. }
      rewrite sq in ht.
      assert (az : Rabs dl <> 0) by (intro e; rewrite e in pz; exact (Rlt_irrefl 0 pz)).
      assert (e : Rabs dl * r = (Rabs dl * Rabs dl * r) * / Rabs dl).
      { assert (e1 : Rabs dl * Rabs dl * r * / Rabs dl = (Rabs dl / Rabs dl) * (Rabs dl * r))
          by ring_paths.
        rewrite e1, (Rinv_l _ az). ring_paths. }
      rewrite e. exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ pz)) ht). }
  assert (ic : 0 ≤ / (c * c)).
  { destruct (dec (c * c = 0)) as [z | z].
    - rewrite z, Rinv_0. exact (Rle_refl 0).
    - apply Rlt_le_incl, Rinv_pos. apply Rsqr_pos. intro e. apply z. rewrite e. ring_paths. }
  assert (e : mle_factor s0 d dl c - 1 = (- d * / (c * c) - 1) + q * / (c * c))
    by (unfold mle_factor, q; ring_paths).
  unfold Rdist. rewrite e.
  refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
  apply Rplus_le_compat_l. rewrite Rabs_mult, (Rabs_pos_eq _ ic).
  assert (e3 : Rabs dl * (r * / (c * c)) = Rabs dl * r * / (c * c)) by ring_paths. rewrite e3.
  exact (Rmult_le_compat_r _ _ _ ic hq).
Qed.

Lemma measurable_mle_factor `{Univalence} `{ExcludedMiddle} {Om : Type} `{IsSigmaAlgebra Om}
  (a b e : Om -> R) `{!IsMeasurableMap a} `{!IsMeasurableMap b} `{!IsMeasurableMap e} (c : R)
  : IsMeasurableMap (fun w => mle_factor (a w) (b w) (e w) c).
Proof.
  pose proof (measurable_real_inv e) as ie.
  pose proof (measurable_real_mult e b) as eb.
  pose proof (measurable_real_plus a (fun w => e w * b w)) as s1.
  pose proof (measurable_real_mult (fun w => a w + e w * b w) (fun w => / e w)) as s2.
  pose proof (measurable_real_opp b) as nb.
  pose proof (measurable_real_plus (fun w => - b w) (fun w => (a w + e w * b w) * / e w)) as s3.
  exact (measurable_real_mult _ (fun _ => / (c * c))).
Qed.

(** Mutual independence of the observations gives the pairwise form of
    WaldSample's strong law. *)
Lemma pairwise_of_independent_seq `{Univalence} {Om X : Type} `{Measurable X}
  `{!IsSigmaAlgebra X} (P : (Om -> HProp) -> R) (Y : nat -> Om -> X) (hind : IndependentSeq P Y)
  : PairwiseIndependentObs P Y.
Proof.
  intros i j ne A B mA mB.
  pose (C := fun k => if dec (k = i) then A else if dec (k = j) then B else (⊤ : X -> HProp)).
  assert (mC : forall k, is_measurable (C k)).
  { intro k. unfold C. destruct (dec (k = i)); [exact mA |].
    destruct (dec (k = j)); [exact mB | exact measurable_top]. }
  pose proof (mutual_pairwise P _ (hind C mC) i j ne) as k.
  assert (ci : C i = A).
  { unfold C. destruct (dec (i = i)) as [_ | n]; [reflexivity | exact (Empty_rec (n idpath))]. }
  assert (cj : C j = B).
  { unfold C. destruct (dec (j = i)) as [e | _]; [exact (Empty_rec (ne e^)) |].
    destruct (dec (j = j)) as [_ | n]; [reflexivity | exact (Empty_rec (n idpath))]. }
  change (IndependentEvents P (preimage (Y i) (C i)) (preimage (Y j) (C j))) in k.
  rewrite ci, cj in k. exact k.
Qed.


(** * 2. The Taylor bound for the score sum *)

Section ScoreTaylor.

  Context `{ExcludedMiddle} {X : Type} (p p' : R -> X -> R) (th0 : R)
    (l2 l3 : R -> X -> R) (M : X -> R) (delta : R)
    (hd1 : forall th x, Rabs (th - th0) < delta -> derivable_pt_lim (fun s => score p p' s x) th (l2 th x))
    (hd2 : forall th x, Rabs (th - th0) < delta -> derivable_pt_lim (fun s => l2 s x) th (l3 th x))
    (hM : forall th x, Rabs (th - th0) < delta -> Rabs (l3 th x) ≤ M x)
    {Om : Type} (Y : nat -> Om -> X).

  (** Near [θ₀], the score sum is within [(θ - θ₀)² Σ M(Y k)] of its
      tangent line at [θ₀]. *)
  Lemma score_sum_taylor (n : nat) (th : R) (ht : Rabs (th - th0) < delta) (w : Om)
    : Rabs (sum_range (fun k => score p p' th (Y k w)) (S n)
            - sum_range (fun k => score p p' th0 (Y k w)) (S n)
            - (th - th0) * sum_range (fun k => l2 th0 (Y k w)) (S n))
      ≤ (th - th0) * (th - th0) * sum_range (fun k => M (Y k w)) (S n).
  Proof.
    rewrite <- !sum_range_minus, !sum_range_mult_l, <- sum_range_minus.
    refine (Rle_trans _ _ _ (Rabs_sum_range_le _ _) (sum_range_le _ _ _ _)).
    intros k _. rewrite (Rmult_comm _ (M (Y k w))).
    exact (taylor_local (fun s => score p p' s (Y k w)) (fun s => l2 s (Y k w))
             (fun s => l3 s (Y k w)) th0 delta (M (Y k w)) (fun t => hd1 t _) (fun t => hd2 t _)
             (fun t => hM t _) th ht).
  Qed.


End ScoreTaylor.

(** * 3. Examples *)

(** At [Δ = 0] the factor is [- d / c²]. *)
Example mle_factor_zero (s0 d c : R) : mle_factor s0 d 0 c = - d * / (c * c).
Proof. unfold mle_factor. rewrite Rinv_0. ring_paths. Qed.
