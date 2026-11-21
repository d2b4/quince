(** The theorem of Jaakkola, Jordan and Singh for a contraction in a
    weighted maximum norm. For positive
    weights [W], the weighted norm of [v] is [max_j |W_j v_j|]. When the
    drift [Fₜ] contracts in that norm, [|W_i Fₜ(i)| ≤ γ ‖xₜ‖_W], and the
    conditional variance of the noise is at most [A (1 + ‖xₜ‖_W)²], the
    rescaled process [W_i xₜ(i)] satisfies the hypotheses of
    [MDP/JaakkolaEventually] in the plain maximum norm, with drift
    [W_i Fₜ(i)], noise [W_i wₜ(i)] and variance constant
    [A (max_j W_j)²]; it tends to 0, and so does [xₜ(i)].

    Re-proved from FormalML (QLearn/jaakkola_vector,
    [Jaakkola_alpha_beta_unbounded_uniformly_W],
    [Jaakkola_alpha_beta_unbounded_uniformly_W_final], lines 5326-5806
    and 5922-5996 read; the module names no author; IBM's FormalML project).
    Changes: the drift and the noise given apart, the contraction for
    each coordinate of the drift, as in [MDP/JaakkolaEventually]; the
    weights real numbers with a positivity hypothesis in place of
    [posreal]; coordinates [Fin n] for any [n], so upstream's separate
    statements for dimension [S N] and [N] are one; upstream's
    finiteness of the expectations of the rescaled drift and its
    conditional expectation not needed; [Σ αₜ² < ∞] given as tails, as
    in [MDP/JaakkolaEventually].
    Against Theorem 1 of the paper (Jaakkola, Jordan and Singh, Neural
    Computation 6(6), 1994; pp. 6 and 15 of the authors' copy), stated
    in a weighted maximum norm: [βₜ ≤ αₜ] at every point almost surely
    in place of [E{βₙ | Pₙ} ≤ E{αₙ | Pₙ}]; the step sizes at most 1 and
    the tails of the sums of squares bounded from a given [N], or the
    sums converging uniformly, in place of [Σ αₙ², Σ βₙ² < ∞] w.p.1;
    the noise square integrable.

    Contents:
    1. The weighted maximum norm
    2. The rescaled process
    3. The weighted theorem
    4. Examples

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/jaakkola_vector
    (`Jaakkola_alpha_beta_unbounded_uniformly_W`,
    `Jaakkola_alpha_beta_unbounded_uniformly_W_final`, lines 5326-5806 and
    5922-5996 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 7583
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations Orders RangeSum
  Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Ring.
From Quince.Analysis Require Import Sequences LimitAlgebra ProductDivergent.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap
  Borel ExtendedReal ExtendedSeries MeasurableReal AlmostEverywhere
  LpIntegrable LpSpace L2Hilbert CondExpL2 CondExpPos CondExpPosFactor
  UniformAE MeasurableExtended.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import DvoretzkyL2 TsitsiklisNorm JaakkolaEventually.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The weighted maximum norm *)

(** [max_j |W_j v_j|]. *)
Definition wmax_abs `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (W v : Fin n -> R) : R := vmax_abs n (fun j => W j * v j).

(** * 2. The rescaled process *)

Section Weighted.
  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context {n : nat} (W : Fin n -> R) (hW : forall i, 0 < W i) (x alpha beta w Fd : nat -> Fin n -> X -> R)
    (g A : R) (hg0 : 0 < g) (hg1 : g < 1) (hA : 0 ≤ A)
    (hrec : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z + beta t i z * (Fd t i z + w t i z)).

  (** The variance constant of the rescaled noise. *)
  Local Notation AW := (A * (vmax_abs n W * vmax_abs n W)).

  Lemma weighted_A_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} : 0 ≤ AW.
  Proof. exact (Rmult_le_pos _ _ hA (Rle_0_sqr _)). Qed.

  Lemma weighted_mx0 `{lem : ExcludedMiddle} `{ua : Univalence}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (i : Fin n) : @IsMeasurableMap X R (F 0%nat) _ (fun z => W i * x 0%nat i z).
  Proof.
    exact (@measurable_real_scal X (F 0%nat) (filtration_sigma 0%nat) _ _ (W i) (x 0%nat i) (mx0 i)).
  Qed.

  Lemma weighted_mF `{lem : ExcludedMiddle} `{ua : Univalence}
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (t : nat) (i : Fin n) : @IsMeasurableMap X R (F (S t)) _ (fun z => W i * Fd t i z).
  Proof.
    exact (@measurable_real_scal X (F (S t)) (filtration_sigma (S t)) _ _ (W i) (Fd t i) (mF t i)).
  Qed.

  Lemma weighted_mw `{lem : ExcludedMiddle} `{ua : Univalence}
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (t : nat) (i : Fin n) : @IsMeasurableMap X R (F (S t)) _ (fun z => W i * w t i z).
  Proof.
    exact (@measurable_real_scal X (F (S t)) (filtration_sigma (S t)) _ _ (W i) (w t i) (mw t i)).
  Qed.

  Lemma weighted_hce `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (t : nat) (i : Fin n)
    : cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
        (l2_class (pmeasure P) (fun z => W i * w t i z)) = zero_l2 (pmeasure P).
  Proof.
    refine (cond_exp_scalar (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t) (W i)
              (l2_class (pmeasure P) (w t i)) @ ap (lp_scal (pmeasure P) 2 (W i)) (hce t i)
              @ lp_class_eq (pmeasure P) 2 _ _ (ae_of_all (pmeasure P) _ (fun z => _))).
    cbn. cring_paths.
  Qed.

  Lemma weighted_hv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (hv : forall t i, {h : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) h)
                           (ae (pmeasure P) (fun z => h z ≤ of_real
                              (A * ((1 + wmax_abs n W (fun j => x t j z))
                                    * (1 + wmax_abs n W (fun j => x t j z))))))})
      (t : nat) (i : Fin n)
    : {h : X -> ennreal
       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (W i * w t i z * (W i * w t i z))) h)
           (ae (pmeasure P) (fun z => h z ≤ of_real
              (AW * ((1 + vmax_abs n (fun j => W j * x t j z)) * (1 + vmax_abs n (fun j => W j * x t j z))))))}.
  Proof.
    destruct (hv t i) as [h [hh hb]].
    assert (hWi : W i * W i ≤ vmax_abs n W * vmax_abs n W).
    { pose proof (vmax_abs_ge n W i) as e. rewrite (Rabs_right (W i) (Rlt_le_incl _ _ (hW i))) in e.
      exact (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (hW i)) e)
               (Rmult_le_compat_r _ _ _ (vmax_abs_nonneg n W) e)). }
    pose (c := (W i * W i; Rle_0_sqr (W i)) : nonneg_real).
    assert (mww : IsMeasurableMap (fun z => w t i z * w t i z)) by exact (measurable_real_mult _ _).
    pose proof (@cond_exp_pos_scale X _ _ (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t) (fun z => of_real (w t i z * w t i z)) h _
                  _ _ (measurable_of_real _) hh c) as hs.
    exists (fun z => inl c * h z). split.
    - refine (transport (fun f => is_cond_exp_pos (pmeasure P) (F t) f (fun z => inl c * h z))
                (path_forall _ _ (fun z => _)) hs).
      refine ((of_real_scale c _)^ @ ap of_real _). cbn. cring_paths.
    - refine (ae_mono _ _ _ (fun z hz => _) hb).
      transitivity (inl c * of_real (A * ((1 + wmax_abs n W (fun j => x t j z))
                                          * (1 + wmax_abs n W (fun j => x t j z))))).
      { exact (ennreal_mult_le_compat_l _ _ _ hz). }
      rewrite <- (of_real_scale c _).
      refine (of_real_le _ _ _). cbn.
      refine (Rle_rewrite_r _ (Rmult_le_compat_r _ _ _ (Rmult_le_pos _ _ hA (Rle_0_sqr _)) hWi)).
      unfold wmax_abs. cring_paths.
  Qed.

  Lemma weighted_hrec `{ua : Univalence} (t : nat) (i : Fin n) (z : X)
    : W i * x (S t) i z = (1 - alpha t i z) * (W i * x t i z) + beta t i z * (W i * Fd t i z + W i * w t i z).
  Proof.
    rewrite (hrec t i z). cring_paths.
  Qed.

  Lemma weighted_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (z : X) (h : forall i, Un_cv (fun t => W i * x t i z) 0) (i : Fin n)
    : Un_cv (fun t => x t i z) 0.
  Proof.
    pose proof (CV_scal (/ W i) _ _ (h i)) as e.
    refine (Un_cv_ext _ _ _ (fun t => _) (transport (Un_cv _) (ltac:(cring_paths) : / W i * 0 = 0) e)).
    exact (Rmult_assoc _ _ _ @ ap (fun r => r * x t i z) (Rinv_l_left _ (Rlt_neq _ (hW i))) @ Rmult_1_l _).
  Qed.

  (** * 3. The weighted theorem *)

  Theorem jaakkola_weighted_eventually `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mb : forall i, IsAdapted F (fun t => beta t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (ha0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ alpha t i z))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hv : forall t i, {h : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) h)
                           (ae (pmeasure P) (fun z => h z ≤ of_real
                              (A * ((1 + wmax_abs n W (fun j => x t j z))
                                    * (1 + wmax_abs n W (fun j => x t j z))))))})
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (W i * Fd t i z) ≤ g * wmax_abs n W (fun j => x t j z)))
      (N : nat) (eps : R)
    (ha1 : ae (pmeasure P) (fun z => forall t i, (N <= t)%nat -> alpha t i z ≤ 1))
    (hT : forall i, ae (pmeasure P) (fun z => forall M, sum_range (fun k => beta (k + N)%nat i z
                                                                       * beta (k + N)%nat i z) M ≤ eps))
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) 0).
  Proof.
    pose proof (jaakkola_eventually P F (fun t i z => W i * x t i z) alpha beta (fun t i z => W i * w t i z)
                  (fun t i z => W i * Fd t i z) g AW hg0 hg1 weighted_A_nonneg
                  (hw := fun t i => islp_scal (pmeasure P) 2 (W i) (w t i)) (weighted_mx0 mx0) ma mb (weighted_mF mF)
                  (weighted_mw mw) ha0 hb0 hba ha (weighted_hce hce) (weighted_hv hv) hF weighted_hrec N eps ha1 hT) as h.
    exact (ae_mono _ _ _ (fun z hz => weighted_cv z hz) h).
  Qed.

  Theorem jaakkola_weighted_uniformly `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mb : forall i, IsAdapted F (fun t => beta t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (ha0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ alpha t i z))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hv : forall t i, {h : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) h)
                           (ae (pmeasure P) (fun z => h z ≤ of_real
                              (A * ((1 + wmax_abs n W (fun j => x t j z))
                                    * (1 + wmax_abs n W (fun j => x t j z))))))})
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (W i * Fd t i z) ≤ g * wmax_abs n W (fun j => x t j z)))
      (La Lb : Fin n -> X -> R)
    (hLa : forall i, uniform_ae_cv (pmeasure P) (fun m z => sum_range (fun k => alpha k i z * alpha k i z) m) (La i))
    (hLb : forall i, uniform_ae_cv (pmeasure P) (fun m z => sum_range (fun k => beta k i z * beta k i z) m) (Lb i))
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) 0).
  Proof.
    pose proof (jaakkola_uniformly P F (fun t i z => W i * x t i z) alpha beta (fun t i z => W i * w t i z)
                  (fun t i z => W i * Fd t i z) g AW hg0 hg1 weighted_A_nonneg
                  (hw := fun t i => islp_scal (pmeasure P) 2 (W i) (w t i)) (weighted_mx0 mx0) ma mb (weighted_mF mF)
                  (weighted_mw mw) ha0 hb0 hba ha (weighted_hce hce) (weighted_hv hv) hF weighted_hrec La Lb hLa hLb) as h.
    exact (ae_mono _ _ _ (fun z hz => weighted_cv z hz) h).
  Qed.
End Weighted.

(** * 4. Examples *)

(** With weights [1] and [2], [max(|1 · 1|, |2 · (-1)|) = 2]. *)
Example wmax_abs_two `{lem : ExcludedMiddle} `{ua : Univalence}
  : wmax_abs 2 (fun i => match i with inl _ => 1 | inr _ => 1 + 1 end)
      (fun i => match i with inl _ => 1 | inr _ => - (1 : R) end) = 1 + 1.
Proof.
  refine (ap (vmax_abs 2) (path_forall _ _ (fun i => _)) @ vmax_abs_two).
  destruct i as [i | []]; cbn; [cring_paths | cring_paths].
Qed.

(** Unit weights give the maximum norm. *)
Example wmax_abs_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (v : Fin n -> R) : wmax_abs n (fun _ => 1) v = vmax_abs n (fun j => 1 * v j)
  := idpath.
