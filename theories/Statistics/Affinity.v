(** The affinity of two densities and a truncated Gibbs inequality.
    For positive densities [q], [q₀] over a measure [μ], each of integral
    [1], the affinity [A = ∫ √(q q₀) dμ] ([hellinger_affinity]) is at most [1]
    ([affinity_le_one]), since [√(a b) ≤ (a + b)/2]; it equals [1] only
    when [q = q₀] [μ]-almost everywhere ([affinity_one_ae]), since then
    [∫ ((q + q₀)/2 - √(q q₀)) = 0] with a non-negative integrand.

    From [ln w ≤ 2 (√w - 1)] ([ln_le_sqrt]), for every [c > 0] the
    log-likelihood ratio truncated below at [ln c] has mean under [q₀]
    at most [2 (A - 1 + √c)] ([truncated_gibbs]). Choosing
    [√c = (1 - A)/2] makes the bound [A - 1], negative when [q ≠ q₀] on a
    set of positive measure ([truncated_gibbs_gap]). This is the strict
    Gibbs inequality that Wald's consistency proof needs, in a form that
    never meets an infinite Kullback–Leibler divergence: the truncation
    keeps every mean finite.

    Original, for Wald's consistency theorem as Wellner states it
    (Statistics 581 handout "Revision of Section 4.4: Consistency of
    Maximum Likelihood Estimates", 2001-11-30, Theorem 3, p. 5, where
    [g(θ) = -K(P_θ₀, P_θ) < 0] is cited without proof); the affinity
    (Hellinger) route is this file's own.

    Contents:
    1. Measurability of [ln] on positive functions
    2. The affinity
    3. The truncated Gibbs inequality
    4. Examples

    Layer: Statistics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs MinMax.
From Quince.Analysis Require Import Exp Ln Sqrt ExpDerivative.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries
  ExtendedArith Measure MeasurableReal Integral IntegralScaling Integrable IntegralLinear
  AlmostEverywhere IntegralAE MeasurableExtended MeasurableSqrt.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Measurability of [ln] on positive functions *)

Section Measurability.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}.

  Lemma measurable_ln_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) `{!IsMeasurableMap f} (hf : forall x, 0 < f x)
    : IsMeasurableMap (fun x => ln (f x)).
  Proof.
    apply measurable_real_of_gt; intro t.
    refine (measurable_ext (level_gt f (exp t)) _ _ _ (measurable_real_gt f (exp t))).
    - intros x h; cbn in *. rewrite <- (ln_exp t). exact (ln_increasing _ _ (exp_pos t) h).
    - intros x h; cbn in *. rewrite <- (exp_ln (f x) (hf x)). exact (exp_increasing _ _ h).
  Qed.

End Measurability.

(** [√(a b) ≤ (a + b)/2]. *)
Lemma sqrt_le_mean `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : R) (ha : 0 ≤ a) (hb : 0 ≤ b) : sqrt (a * b) ≤ (a + b) / 2.
Proof.
  rewrite (sqrt_mult_nonneg _ _ ha hb).
  pose proof (sqrt_sqrt a ha) as ea. pose proof (sqrt_sqrt b hb) as eb.
  set (sa := sqrt a) in *. set (sb := sqrt b) in *.
  assert (d : (a + b) / 2 - sa * sb = (sa - sb) * (sa - sb) / 2).
  { rewrite <- ea, <- eb. cfield_paths. apply Rlt_neq; exact Rlt_0_2. }
  assert (z : 0 ≤ (sa - sb) * (sa - sb) / 2).
  { apply Rmult_le_pos; [exact (Rle_0_sqr _) | apply Rlt_le_incl, Rinv_pos, Rlt_0_2]. }
  rewrite <- d in z. linarith.
Qed.

(** [ln w ≤ 2 (√w - 1)]. *)
Lemma ln_le_sqrt `{lem : ExcludedMiddle} `{ua : Univalence}
  (w : R) (hw : 0 < w) : ln w ≤ 2 * (sqrt w - 1).
Proof.
  pose proof (ln_le_sub1 _ (sqrt_lt_pos _ hw)) as h. rewrite (ln_sqrt _ hw) in h.
  assert (e : ln w = 2 * (ln w / 2)). { cfield_paths. apply Rlt_neq; exact Rlt_0_2. }
  rewrite e. apply Rmult_le_compat_l; [apply Rlt_le_incl, Rlt_0_2 | exact h].
Qed.

(** [max (ln u) (ln c) ≤ 2 (√u + √c - 1)]. *)
Lemma ln_trunc_le `{lem : ExcludedMiddle} `{ua : Univalence} (u c : R) (hu : 0 < u) (hc : 0 < c)
  : Rmax (ln c) (ln u) ≤ 2 * (sqrt u + sqrt c - 1).
Proof.
  pose proof (ln_le_sqrt _ hu). pose proof (ln_le_sqrt _ hc).
  pose proof (sqrt_pos u). pose proof (sqrt_pos c).
  apply Rmax_lub; linarith.
Qed.

Section Affinity.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal).

  (** * 2. The affinity *)

  (** [A(q, q₀) = ∫ √(q q₀) dμ]. *)
  Definition hellinger_affinity `{lem : ExcludedMiddle} `{ua : Univalence}
    (q q0 : X -> R) : R := integral mu (fun x => sqrt (q x * q0 x)).

  Context (q q0 : X -> R) (hq : forall x, 0 < q x) (hq0 : forall x, 0 < q0 x).

  Lemma measurable_q `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsIntegrable0 : !IsIntegrable mu q} : IsMeasurableMap q.
  Proof. exact (@integrable_measurable _ _ mu _ _ q _). Qed.

  Lemma measurable_q0 `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsIntegrable1 : !IsIntegrable mu q0} : IsMeasurableMap q0.
  Proof. exact (@integrable_measurable _ _ mu _ _ q0 _). Qed.

  #[local] Existing Instances measurable_q measurable_q0.

  Lemma integrable_affinity `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    `{IsIntegrable0 : !IsIntegrable mu q} `{IsIntegrable1 : !IsIntegrable mu q0}
    : IsIntegrable mu (fun x => sqrt (q x * q0 x)).
  Proof.
    assert (hm : IsMeasurableMap (fun x => sqrt (q x * q0 x))).
    { exact (measurable_sqrt (fun x => q x * q0 x)). }
    refine (integrable_dominated mu _ (fun x => q x + q0 x) _).
    intro x. pose proof (sqrt_le_mean _ _ (Rlt_le_incl _ _ (hq x)) (Rlt_le_incl _ _ (hq0 x))).
    pose proof (sqrt_pos (q x * q0 x)). pose proof (hq x). pose proof (hq0 x).
    rewrite (Rabs_pos_eq _ (sqrt_pos _)), Rabs_pos_eq by linarith.
    linarith.
  Qed.

  #[local] Existing Instance integrable_affinity.

  Lemma integral_mean `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    `{IsIntegrable0 : !IsIntegrable mu q} `{IsIntegrable1 : !IsIntegrable mu q0}
    (tq : integral mu q = 1) (tq0 : integral mu q0 = 1)
    : integral mu (fun x => / 2 * (q x + q0 x)) = 1.
  Proof.
    rewrite (integral_scal mu (/ 2) (fun x => q x + q0 x)).
    rewrite (integral_plus mu q q0), tq, tq0.
    cfield_paths. apply Rlt_neq; exact Rlt_0_2.
  Qed.

  Lemma affinity_le_one `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    `{IsIntegrable0 : !IsIntegrable mu q} `{IsIntegrable1 : !IsIntegrable mu q0}
    (tq : integral mu q = 1) (tq0 : integral mu q0 = 1) : hellinger_affinity q q0 ≤ 1.
  Proof.
    rewrite <- (integral_mean tq tq0). refine (integral_mono mu _ _ _).
    intro x. pose proof (sqrt_le_mean _ _ (Rlt_le_incl _ _ (hq x)) (Rlt_le_incl _ _ (hq0 x))).
    assert (e : (q x + q0 x) / 2 = / 2 * (q x + q0 x)) by cring_paths. rewrite <- e. assumption.
  Qed.

  (** An affinity of [1] forces [q = q₀] almost everywhere. *)
  Lemma affinity_one_ae `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    `{IsIntegrable0 : !IsIntegrable mu q} `{IsIntegrable1 : !IsIntegrable mu q0}
    (tq : integral mu q = 1) (tq0 : integral mu q0 = 1)
    (h1 : hellinger_affinity q q0 = 1) : ae mu (fun x => q x = q0 x).
  Proof.
    set (h := fun x => / 2 * (q x + q0 x) + - sqrt (q x * q0 x)).
    assert (hn : forall x, 0 ≤ h x).
    { intro x. pose proof (sqrt_le_mean _ _ (Rlt_le_incl _ _ (hq x)) (Rlt_le_incl _ _ (hq0 x))).
      unfold h. linarith. }
    assert (hi : integral mu h = 0).
    { unfold h.
      rewrite (integral_plus mu (fun x => / 2 * (q x + q0 x)) (fun x => - sqrt (q x * q0 x))).
      rewrite (integral_mean tq tq0), integral_opp. unfold hellinger_affinity in h1. rewrite h1.
      cring_paths. }
    assert (hm : IsMeasurableMap h) by (unfold h; exact _).
    assert (hl : lintegral mu (fun x => of_real (h x)) = 0).
    { apply to_real_le_zero.
      - pose proof (@integrable_finite _ _ mu _ _ h _) as f.
        assert (e : (fun x => of_real (Rabs (h x))) = (fun x => of_real (h x))).
        { apply path_forall; intro x. rewrite (Rabs_pos_eq _ (hn x)). reflexivity. }
        rewrite e in f. exact f.
      - rewrite <- (integral_nonneg_eq mu h hn), hi. apply Rle_refl. }
    refine (ae_mono mu _ _ _ (ae_zero_of_lintegral mu (fun x => of_real (h x)) hl)).
    intros x e.
    pose proof (of_real_inj (h x) 0 (hn x) (Rle_refl 0) (e @ of_real_zero^)) as z. unfold h in z.
    pose proof (Rlt_le_incl _ _ (hq x)) as a. pose proof (Rlt_le_incl _ _ (hq0 x)) as b.
    rewrite (sqrt_mult_nonneg _ _ a b) in z.
    pose proof (sqrt_sqrt _ a) as ea. pose proof (sqrt_sqrt _ b) as eb.
    set (sa := sqrt (q x)) in *. set (sb := sqrt (q0 x)) in *.
    assert (d : (sa - sb) * (sa - sb) = 0).
    { rewrite <- ea, <- eb in z.
      transitivity (2 * (/ 2 * (sa * sa + sb * sb) - sa * sb)).
      { cfield_paths. apply Rlt_neq; exact Rlt_0_2. }
      rewrite z. cring_paths. }
    pose proof (square_zero _ d) as w.
    assert (s : sa = sb) by (pose proof w; linarith).
    rewrite <- ea, <- eb, s. reflexivity.
  Qed.

  (** * 3. The truncated Gibbs inequality *)

  Lemma trunc_upper `{lem : ExcludedMiddle} `{ua : Univalence} (c : R) (hc : 0 < c) (x : X)
    : Rmax (ln c) (ln (q x) - ln (q0 x)) * q0 x
      ≤ 2 * sqrt (q x * q0 x) + 2 * sqrt c * q0 x + - (2 * q0 x).
  Proof.
    pose proof (hq x) as a. pose proof (hq0 x) as b.
    assert (r : 0 < q x / q0 x) by exact (Rmult_lt_0_compat _ _ a (Rinv_pos _ b)).
    assert (e : ln (q x) - ln (q0 x) = ln (q x / q0 x)).
    { rewrite (ln_mult _ _ a (Rinv_pos _ b)), (ln_Rinv _ b). reflexivity. }
    rewrite e.
    assert (s : sqrt (q x / q0 x) * q0 x = sqrt (q x * q0 x)).
    { transitivity (sqrt (q x / q0 x) * sqrt (q0 x * q0 x)).
      { rewrite (sqrt_square (q0 x) (Rlt_le_incl _ _ b)). reflexivity. }
      rewrite <- (sqrt_mult_nonneg _ _ (Rlt_le_incl _ _ r) (Rle_0_sqr _)). apply ap.
      cfield_paths. exact (Rlt_neq _ b). }
    pose proof (Rmult_le_compat_r (q0 x) _ _ (Rlt_le_incl _ _ b) (ln_trunc_le _ _ r hc)) as k.
    assert (t : 2 * (sqrt (q x / q0 x) + sqrt c - 1) * q0 x
                = 2 * sqrt (q x * q0 x) + 2 * sqrt c * q0 x - 2 * q0 x).
    { rewrite <- s. cring_paths. }
    rewrite t in k. exact k.
  Qed.

  Lemma trunc_lower `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : R) (x : X) : ln c * q0 x ≤ Rmax (ln c) (ln (q x) - ln (q0 x)) * q0 x.
  Proof. exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (hq0 x)) (Rmax_l _ _)). Qed.

  (** The log-likelihood ratio truncated below at [ln c], weighted by [q₀]. *)
  Lemma integrable_truncated `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu}
    `{IsIntegrable0 : !IsIntegrable mu q} `{IsIntegrable1 : !IsIntegrable mu q0}
    (c : R) (hc : 0 < c)
    : IsIntegrable mu (fun x => Rmax (ln c) (ln (q x) - ln (q0 x)) * q0 x).
  Proof.
    pose proof (measurable_ln_pos q hq). pose proof (measurable_ln_pos q0 hq0).
    refine (integrable_dominated mu _ (fun x => Rabs (ln c) * q0 x + 2 * sqrt (q x * q0 x)
                                                + 2 * sqrt c * q0 x + 2 * q0 x) _).
    intro x. pose proof (trunc_upper c hc x). pose proof (trunc_lower c x).
    pose proof (hq0 x) as b. pose proof (sqrt_pos (q x * q0 x)).
    pose proof (Rmult_le_pos _ _ (Rabs_pos (ln c)) (Rlt_le_incl _ _ b)).
    assert (z : 0 ≤ 2 * sqrt c * q0 x).
    { apply Rmult_le_pos; [apply Rmult_le_pos; [apply Rlt_le_incl, Rlt_0_2 | exact (sqrt_pos c)]
                          | exact (Rlt_le_incl _ _ b)]. }
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ b) (Rle_abs (- ln c))) as k.
    rewrite Rabs_Ropp in k.
    assert (e : - ln c * q0 x = - (ln c * q0 x)) by cring_paths. rewrite e in k.
    rewrite (Rabs_pos_eq (Rabs (ln c) * q0 x + 2 * sqrt (q x * q0 x) + 2 * sqrt c * q0 x
                          + 2 * q0 x)) by linarith.
    apply Rabs_le; linarith.
  Qed.

  #[local] Existing Instance integrable_truncated.

  Theorem truncated_gibbs `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    `{IsIntegrable0 : !IsIntegrable mu q} `{IsIntegrable1 : !IsIntegrable mu q0}
    (tq0 : integral mu q0 = 1)
    (c : R) (hc : 0 < c)
    : integral mu (fun x => Rmax (ln c) (ln (q x) - ln (q0 x)) * q0 x)
      ≤ 2 * (hellinger_affinity q q0 - 1 + sqrt c).
  Proof.
    pose proof (integrable_truncated c hc).
    refine (Rle_trans _ _ _ (integral_mono mu _ (fun x => 2 * sqrt (q x * q0 x)
                                + 2 * sqrt c * q0 x + - (2 * q0 x)) (trunc_upper c hc)) _).
    rewrite (integral_plus mu (fun x => 2 * sqrt (q x * q0 x) + 2 * sqrt c * q0 x)
               (fun x => - (2 * q0 x))).
    rewrite (integral_plus mu (fun x => 2 * sqrt (q x * q0 x)) (fun x => 2 * sqrt c * q0 x)).
    rewrite integral_opp, (integral_scal mu 2 (fun x => sqrt (q x * q0 x))),
      (integral_scal mu (2 * sqrt c) q0), (integral_scal mu 2 q0), tq0.
    unfold hellinger_affinity. linarith.
  Qed.

  (** Unless [q = q₀] almost everywhere, some truncation level leaves a
      negative mean. *)
  Theorem truncated_gibbs_gap `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu}
    `{IsIntegrable0 : !IsIntegrable mu q} `{IsIntegrable1 : !IsIntegrable mu q0}
    (tq : integral mu q = 1) (tq0 : integral mu q0 = 1)
    (hne : ~ ae mu (fun x => q x = q0 x))
    : {c : R & prod (0 < c) (integral mu (fun x => Rmax (ln c) (ln (q x) - ln (q0 x)) * q0 x) < 0)}.
  Proof.
    pose proof (affinity_le_one tq tq0) as h1.
    assert (hl : hellinger_affinity q q0 < 1).
    { destruct (Rle_lt_dec 1 (hellinger_affinity q q0)) as [k | k]; [| exact k].
      destruct (hne (affinity_one_ae tq tq0 (Rle_antisym _ _ h1 k))). }
    set (s := (1 - hellinger_affinity q q0) / 2).
    assert (sp : 0 < s) by (unfold s; linarith).
    exists (s * s). split; [exact (Rmult_lt_0_compat _ _ sp sp) |].
    pose proof (truncated_gibbs tq0 (s * s) (Rmult_lt_0_compat _ _ sp sp)) as k.
    rewrite (sqrt_square _ (Rlt_le_incl _ _ sp)) in k.
    assert (e : 2 * (hellinger_affinity q q0 - 1 + s) = hellinger_affinity q q0 - 1).
    { unfold s; cfield_paths. apply Rlt_neq; exact Rlt_0_2. }
    rewrite e in k. linarith.
  Qed.

End Affinity.

(** * 4. Examples *)

(** A density's affinity with itself is its integral. *)
Example affinity_self `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  (mu : (X -> HProp) -> ennreal) (q : X -> R) (hq : forall x, 0 ≤ q x)
  : hellinger_affinity mu q q = integral mu q.
Proof.
  unfold hellinger_affinity. apply ap, path_forall; intro x. exact (sqrt_square _ (hq x)).
Qed.
