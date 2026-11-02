(** The characteristic function of a probability measure on [R],
    [φ(t) = ∫ e^{itx} Q(dx)], kept as its real and imaginary parts,
    [E cos (t x)] and [E sin (t x)], packed in Analysis/Complex's [C]
    ([char_fn]), so that no complex integral is needed. It satisfies
    [φ(0) = 1] ([char_fn_0]) and [|φ(t)| ≤ 1] ([char_fn_bound]): with
    [a = Re φ(t)] and [b = Im φ(t)], [a² + b² = E (a cos + b sin)], and
    [a cos + b sin ≤ √(a² + b²)] pointwise by Cauchy–Schwarz. The
    characteristic function of an independent sum is the product
    ([char_fn_add]), by the addition formulas for [cos] and [sin] and
    [E (u v) = E u E v] for independent bounded [u], [v]
    (Probability/IndependentProduct). Under weak convergence,
    [φₙ(t) → φ(t)] for every [t] ([char_fn_weak]), as [cos (t ·)] and
    [sin (t ·)] are bounded and continuous. [φ] is continuous
    ([char_fn_re_continuous], [char_fn_im_continuous]): given [ε],
    choose [M] with [Q (|x| > M) < ε/4] from the distribution
    function's tails; on [|x| ≤ M], [|cos (s x) - cos (t x)| ≤ |s - t| M]
    as [cos] and [sin] are 1-Lipschitz ([cos_lipschitz],
    [sin_lipschitz], by monotonicity of [x ± cos x] and [x ± sin x]),
    and beyond [M] the difference is at most [2].

    Original, following Avigad, Hölzl and Serafin, "A formally verified
    proof of the central limit theorem", arXiv 1405.7012v3, section 4.2,
    pp. 26–27: [continuous_char], [char_zero], [cmod_char_le_1] and
    [char_distr_sum], for the statements; the normal's characteristic
    function is a separate map row.

    Contents:
    1. Bounded trigonometric functions
    2. The characteristic function
    3. Independent sums
    4. Weak limits
    5. Continuity
    6. Examples

    Layer: Statistics.
    Dependencies: Probability Slutsky, WeakConverse,
    DistributionFunction, WeakConvergence, IndependentProduct,
    IndependentSimple, Independence, LebesgueExpectation, RandomVariable,
    ProbabilityMeasure; Measure IndicatorReal, Integrable,
    MeasurableReal, Borel, MeasurableMap, SigmaAlgebra; Analysis
    MeanValue, Derivatives, TrigDerivative, TrigIdentities, TrigSeries,
    ComplexModulus, Complex, Sqrt, Continuity, Sequences; Numbers
    Linarith; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    AbsTriangle, Dist; Hierarchy Operations, Notations; HoTT Basics,
    Types, Truncations.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Continuity Sqrt Complex ComplexModulus TrigSeries
  TrigIdentities TrigDerivative Derivatives MeanValue.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable LebesgueExpectation
  Independence IndependentSimple IndependentProduct WeakConvergence DistributionFunction
  WeakConverse Slutsky.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section CharFn.

  Context `{Univalence} `{ExcludedMiddle}.

  (** * 1. Bounded trigonometric functions *)

  Lemma cos_abs_le (y : R) : Rabs (cos y) ≤ 1.
  Proof.
    rewrite <- sqrt_1. apply abs_le_sqrt.
    pose proof (sin2_cos2 y). pose proof (Rle_0_sqr (sin y)). linarith.
  Qed.

  Lemma sin_abs_le (y : R) : Rabs (sin y) ≤ 1.
  Proof.
    rewrite <- sqrt_1. apply abs_le_sqrt.
    pose proof (sin2_cos2 y). pose proof (Rle_0_sqr (cos y)). linarith.
  Qed.

  (** A function whose derivative is bounded by [1] is 1-Lipschitz:
      [x - g x] and [x + g x] are nondecreasing. *)
  Lemma lipschitz_of_deriv (g d : R -> R) (hd : forall x, derivable_pt_lim g x (d x))
    (hb : forall x, Rabs (d x) ≤ 1) (a b : R)
    : Rabs (g a - g b) ≤ Rabs (a - b).
  Proof.
    assert (side : forall u v, u ≤ v -> Rabs (g u - g v) ≤ v - u).
    { intros u v uv.
      assert (dl : forall x, - 1 ≤ d x)
        by (intro x; pose proof (Rabs_opp_le (d x)); pose proof (hb x); linarith).
      assert (du : forall x, d x ≤ 1) by (intro x; exact (Rle_trans _ _ _ (Rle_abs _) (hb x))).
      pose proof (increasing_of_deriv (fun y => y - g y) (fun y => 1 - d y)
                    (fun x => derivable_pt_lim_minus idmap g x 1 (d x) (derivable_pt_lim_id x)
                                (hd x))
                    u v (fun x _ _ => ltac:(pose proof (du x); cbn beta; linarith)) uv) as k1.
      pose proof (increasing_of_deriv (fun y => y + g y) (fun y => 1 + d y)
                    (fun x => derivable_pt_lim_plus idmap g x 1 (d x) (derivable_pt_lim_id x)
                                (hd x))
                    u v (fun x _ _ => ltac:(pose proof (dl x); cbn beta; linarith)) uv) as k2.
      cbn beta in k1, k2. apply Rabs_le; linarith. }
    destruct (Rle_lt_dec a b) as [l | l].
    - pose proof (side a b l). assert (e : b - a = Rabs (a - b)).
      { rewrite <- Rabs_minus_sym. symmetry. apply Rabs_pos_eq. linarith. }
      rewrite <- e. assumption.
    - pose proof (side b a ltac:(linarith)). rewrite Rabs_minus_sym.
      assert (e : a - b = Rabs (a - b)) by (symmetry; apply Rabs_pos_eq; linarith).
      rewrite <- e. assumption.
  Qed.

  Lemma cos_lipschitz (a b : R) : Rabs (cos a - cos b) ≤ Rabs (a - b).
  Proof.
    refine (lipschitz_of_deriv cos (fun y => - sin y) derivable_pt_lim_cos _ a b).
    intro x. rewrite Rabs_Ropp. exact (sin_abs_le x).
  Qed.

  Lemma sin_lipschitz (a b : R) : Rabs (sin a - sin b) ≤ Rabs (a - b).
  Proof. exact (lipschitz_of_deriv sin cos derivable_pt_lim_sin cos_abs_le a b). Qed.

  (** [x ↦ g (t x)] is continuous where [g] is. *)
  Lemma continuity_pt_scale (g : R -> R) (cg : forall y, continuity_pt g y) (t x : R)
    : continuity_pt (fun x => g (t * x)) x.
  Proof.
    refine (continuity_pt_comp (fun x => t * x) g x _ (cg _)).
    exact (continuity_pt_mult (fun _ => t) idmap x (continuity_pt_const t x)
             (continuity_pt_id x)).
  Qed.

  Lemma measurable_cos_scale (t : R) : IsMeasurableMap (fun x : R => cos (t * x)).
  Proof.
    exact (borel_continuous_R _
             (IsContinuous0 := iscontinuous_of_pt _ (continuity_pt_scale cos continuity_pt_cos t))).
  Qed.

  Lemma measurable_sin_scale (t : R) : IsMeasurableMap (fun x : R => sin (t * x)).
  Proof.
    exact (borel_continuous_R _
             (IsContinuous0 := iscontinuous_of_pt _ (continuity_pt_scale sin continuity_pt_sin t))).
  Qed.

  (** [c g] is integrable for a measurable [g] bounded by [1]. *)
  Lemma integrable_scal_bounded {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
    `{!IsProbabilityMeasure P} (c : R) (g : X -> R) `{!IsMeasurableMap g}
    (hg : forall x, Rabs (g x) ≤ 1)
    : IsIntegrable (pmeasure P) (fun x => c * g x).
  Proof.
    refine (integrable_bounded P _ (IsMeasurableMap0 := measurable_real_scal c g) (Rabs c) _).
    intro x. rewrite Rabs_mult.
    pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos c) (hg x)) as k.
    assert (e : Rabs c * 1 = Rabs c) by ring_paths. rewrite e in k. exact k.
  Qed.

  (** * 2. The characteristic function *)

  (** [φ(t) = E cos (t x) + i E sin (t x)]. *)
  Definition char_fn (Q : (R -> HProp) -> R) (t : R) : C
    := Build_C (expectation Q (fun x => cos (t * x))) (expectation Q (fun x => sin (t * x))).

  Lemma char_fn_0 (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} : char_fn Q 0 = 1.
  Proof.
    unfold char_fn.
    assert (ec : (fun x : R => cos (0 * x)) = (fun _ => 1)).
    { apply path_forall; intro x. assert (z : 0 * x = 0) by ring_paths. rewrite z. exact cos_0. }
    assert (es : (fun x : R => sin (0 * x)) = (fun _ => 0)).
    { apply path_forall; intro x. assert (z : 0 * x = 0) by ring_paths. rewrite z. exact sin_0. }
    rewrite ec, es, !expectation_const.
    1: reflexivity. all: exact _.
  Qed.

  Lemma char_fn_bound (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} (t : R)
    : Cmod (char_fn Q t) ≤ 1.
  Proof.
    set (a := Re (char_fn Q t)). set (b := Im (char_fn Q t)).
    set (s := a * a + b * b).
    assert (s0 : 0 ≤ s)
      by (pose proof (Rle_0_sqr a); pose proof (Rle_0_sqr b); unfold s; linarith).
    pose proof (measurable_cos_scale t). pose proof (measurable_sin_scale t).
    pose proof (integrable_scal_bounded Q a (fun x => cos (t * x)) (fun x => cos_abs_le _)) as ic.
    pose proof (integrable_scal_bounded Q b (fun x => sin (t * x)) (fun x => sin_abs_le _)) as is.
    (* [a² + b² = E (a cos + b sin)]. *)
    assert (e : s = expectation Q (fun x => a * cos (t * x) + b * sin (t * x))).
    { rewrite expectation_plus, !expectation_scal. 1: reflexivity. all: exact _. }
    (* [a cos + b sin ≤ √(a² + b²)], by Cauchy–Schwarz. *)
    assert (pt : forall x, a * cos (t * x) + b * sin (t * x) ≤ sqrt s).
    { intro x. refine (Rle_trans _ _ _ (Rle_abs _) (abs_le_sqrt _ _ _)).
      pose proof (sin2_cos2 (t * x)) as p.
      pose proof (Rle_0_sqr (a * sin (t * x) - b * cos (t * x))).
      assert (q : (a * cos (t * x) + b * sin (t * x)) * (a * cos (t * x) + b * sin (t * x))
                  + (a * sin (t * x) - b * cos (t * x)) * (a * sin (t * x) - b * cos (t * x))
                  = s * (sin (t * x) * sin (t * x) + cos (t * x) * cos (t * x)))
        by (unfold s; ring_paths).
      rewrite p in q. assert (s1 : s * 1 = s) by ring_paths. linarith. }
    pose proof (integrable_plus (pmeasure Q) (fun x => a * cos (t * x))
                  (fun x => b * sin (t * x))) as isum.
    pose proof (integrable_bounded Q (fun _ : R => sqrt s)
                  (IsMeasurableMap0 := measurable_real_const (sqrt s)) (Rabs (sqrt s))
                  (fun _ => Rle_refl _)) as icst.
    pose proof (expectation_mono Q _ _ pt) as m. rewrite expectation_const, <- e in m.
    2: exact _.
    (* [r² ≤ r] with [r = √(a² + b²) ≥ 0] gives [r ≤ 1]. *)
    change (sqrt s ≤ 1). pose proof (sqrt_sqrt s s0) as r2. pose proof (sqrt_pos s) as r0.
    set (r := sqrt s) in *.
    destruct (Rle_lt_dec r 1) as [l | l]; [exact l|].
    pose proof (Rmult_lt_compat_l _ _ _ (Rlt_trans _ _ _ Rlt_0_1 l) l) as k.
    assert (r1 : r * 1 = r) by ring_paths. linarith.
  Qed.

  (** * 3. Independent sums *)

  Section Sum.

    Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
      (f g : X -> R) `{!IsMeasurableMap f} `{!IsMeasurableMap g} (hfg : IndependentRV P f g).

    (** The characteristic function of an independent sum is the
        product. *)
    Theorem char_fn_add (t : R)
      : char_fn (law P (fun x => f x + g x)) t = char_fn (law P f) t * char_fn (law P g) t.
    Proof.
      assert (ec : (fun x => cos (t * (f x + g x)))
                   = (fun x => cos (t * f x) * cos (t * g x) + - (sin (t * f x) * sin (t * g x)))).
      { apply path_forall; intro x.
        assert (z : t * (f x + g x) = t * f x + t * g x) by ring_paths.
        rewrite z. exact (snd (sin_cos_plus _ _)). }
      assert (es : (fun x => sin (t * (f x + g x)))
                   = (fun x => sin (t * f x) * cos (t * g x) + cos (t * f x) * sin (t * g x))).
      { apply path_forall; intro x.
        assert (z : t * (f x + g x) = t * f x + t * g x) by ring_paths.
        rewrite z. exact (fst (sin_cos_plus _ _)). }
      (* Each measurability proof is built where it is used: one shared
         between an independence and an integrability fixes universes
         that the two cannot both meet. *)
      unfold char_fn.
      rewrite (expectation_law P (fun x => f x + g x)
                 (IsMeasurableMap0 := measurable_real_plus f g)
                 _ (IsMeasurableMap1 := measurable_cos_scale t)),
        (expectation_law P (fun x => f x + g x) (IsMeasurableMap0 := measurable_real_plus f g)
                 _ (IsMeasurableMap1 := measurable_sin_scale t)),
        (expectation_law P f _ (IsMeasurableMap1 := measurable_cos_scale t)),
        (expectation_law P f _ (IsMeasurableMap1 := measurable_sin_scale t)),
        (expectation_law P g _ (IsMeasurableMap1 := measurable_cos_scale t)),
        (expectation_law P g _ (IsMeasurableMap1 := measurable_sin_scale t)).
      rewrite ec, es.
      assert (itrig : forall (h : X -> R) (k : R -> R), IsMeasurableMap h -> IsMeasurableMap k
                      -> (forall y, Rabs (k y) ≤ 1)
                      -> IsIntegrable (pmeasure P) (fun x => k (h x))).
      { intros h k mh mk hk.
        exact (integrable_bounded P _ (IsMeasurableMap0 := measurable_compose h k) 1
                 (fun x => hk _)). }
      pose proof (itrig f _ _ (measurable_cos_scale t) (fun y => cos_abs_le _)) as icf.
      pose proof (itrig g _ _ (measurable_cos_scale t) (fun y => cos_abs_le _)) as icg.
      pose proof (itrig f _ _ (measurable_sin_scale t) (fun y => sin_abs_le _)) as isf.
      pose proof (itrig g _ _ (measurable_sin_scale t) (fun y => sin_abs_le _)) as isg.
      destruct (independent_product P _ _ (IsIntegrable0 := icf) (IsIntegrable1 := icg)
                  (independent_compose P f g hfg _ _ (IsMeasurableMap0 := measurable_cos_scale t)
                     (IsMeasurableMap1 := measurable_cos_scale t))) as [i1 e1].
      destruct (independent_product P _ _ (IsIntegrable0 := isf) (IsIntegrable1 := isg)
                  (independent_compose P f g hfg _ _ (IsMeasurableMap0 := measurable_sin_scale t)
                     (IsMeasurableMap1 := measurable_sin_scale t))) as [i2 e2].
      destruct (independent_product P _ _ (IsIntegrable0 := isf) (IsIntegrable1 := icg)
                  (independent_compose P f g hfg _ _ (IsMeasurableMap0 := measurable_sin_scale t)
                     (IsMeasurableMap1 := measurable_cos_scale t))) as [i3 e3].
      destruct (independent_product P _ _ (IsIntegrable0 := icf) (IsIntegrable1 := isg)
                  (independent_compose P f g hfg _ _ (IsMeasurableMap0 := measurable_cos_scale t)
                     (IsMeasurableMap1 := measurable_sin_scale t))) as [i4 e4].
      cbn beta in *.
      pose proof (integrable_opp (pmeasure P) (fun x => sin (t * f x) * sin (t * g x))) as i2'.
      rewrite (expectation_plus P _ _ (IsIntegrable0 := i1) (IsIntegrable1 := i2')).
      rewrite (expectation_plus P _ _ (IsIntegrable0 := i3) (IsIntegrable1 := i4)).
      rewrite expectation_opp, e1, e2, e3, e4.
      refine (ap011 Build_C _ _ : _ = C_mult _ _); cbn [Re Im]; ring_paths.
    Qed.

  End Sum.

  (** * 4. Weak limits *)

  Theorem char_fn_weak (Q : nat -> (R -> HProp) -> R) (Q0 : (R -> HProp) -> R)
    (w : weak_conv Q Q0) (t : R)
    : Un_cv (fun n => Re (char_fn (Q n) t)) (Re (char_fn Q0 t))
      * Un_cv (fun n => Im (char_fn (Q n) t)) (Im (char_fn Q0 t)).
  Proof.
    split.
    - exact (w _ (continuity_pt_scale cos continuity_pt_cos t) 1 (fun x => cos_abs_le _)).
    - exact (w _ (continuity_pt_scale sin continuity_pt_sin t) 1 (fun x => sin_abs_le _)).
  Qed.

  (** * 5. Continuity *)

  (** A probability measure puts less than [ε] beyond some [M]. *)
  Lemma tail_small (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} (eps : R) (he : 0 < eps)
    : merely {M : R & ((0 ≤ M) * (Q (level_gt (fun x => Rabs x) M) < eps))%type}.
  Proof.
    assert (h2 : 0 < eps / 2) by exact (Rdiv_pos _ _ he Rlt_0_2).
    pose proof (left_tail Q _ h2) as hl. pose proof (right_tail Q _ h2) as hr.
    strip_truncations. destruct hl as [lo [lo0 flo]], hr as [hi [hi0 fhi]].
    apply tr. exists (hi - lo). split; [linarith|].
    pose proof (prob_abs_gt_le Q idmap _ (hi - lo) lo hi ltac:(linarith) ltac:(linarith)) as k.
    unfold distribution_function, ray_le in flo, fhi.
    assert (e : eps / 2 + eps / 2 = eps) by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
    cbn in k |- *. linarith.
  Qed.

  (** [s ↦ E g (s x)] is continuous for a continuous, 1-Lipschitz [g]
      bounded by [1]: on [|x| ≤ M] the integrand moves by at most
      [|s - t| M], and beyond [M] by at most [2]. *)
  Lemma expectation_scale_continuous (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q}
    (g : R -> R) (cg : forall y, continuity_pt g y) (gb : forall y, Rabs (g y) ≤ 1)
    (gl : forall a b, Rabs (g a - g b) ≤ Rabs (a - b)) (t : R)
    : continuity_pt (fun s => expectation Q (fun x => g (s * x))) t.
  Proof.
    intros eps he.
    assert (h2 : 0 < eps / 2) by exact (Rdiv_pos _ _ he Rlt_0_2).
    assert (h4 : 0 < eps / 2 / 2) by exact (Rdiv_pos _ _ h2 Rlt_0_2).
    refine (Trunc_rec _ (tail_small Q _ h4)). intros [M [M0 tM]].
    assert (hM : 0 < M + 1) by (pose proof Rlt_0_1; linarith).
    apply tr. exists (eps / 2 / (M + 1)). split; [exact (Rdiv_pos _ _ h2 hM)|].
    intros s _ hs. unfold Rdist in *.
    set (A := level_gt (fun x : R => Rabs x) M).
    pose proof (measurable_abs_gt idmap _ M : is_measurable A) as mA.
    pose proof (integrable_prind Q A mA). pose proof (measurable_rind A mA).
    pose proof (integrable_bounded Q (fun x => g (s * x))
                  (IsMeasurableMap0 := borel_continuous_R _
                     (IsContinuous0 := iscontinuous_of_pt _ (continuity_pt_scale g cg s))) 1
                  (fun x => gb _)) as i1.
    pose proof (integrable_bounded Q (fun x => g (t * x))
                  (IsMeasurableMap0 := borel_continuous_R _
                     (IsContinuous0 := iscontinuous_of_pt _ (continuity_pt_scale g cg t))) 1
                  (fun x => gb _)) as i2.
    set (c := Rabs (s - t) * M).
    assert (rb : forall x, Rabs (rind A x) ≤ 1).
    { intro x. pose proof Rlt_0_1. destruct (LEM (A x) _) as [a | n].
      - rewrite (rind_in A x a). apply Rabs_le; linarith.
      - rewrite (rind_out A x n). apply Rabs_le; linarith. }
    pose proof (integrable_scal_bounded Q 2 (rind A) rb) as i3.
    pose proof (integrable_plus (pmeasure Q) (fun _ : R => c) (fun x => 2 * rind A x)) as i4.
    (* [|g (s x) - g (t x)| ≤ |s - t| M + 2 [|x| > M]]. *)
    refine (Rle_lt_trans _ _ _ (expectation_dist_le Q _ _ (fun x => c + 2 * rind A x) _) _).
    { intro x. pose proof (Rabs_pos (s - t)) as p0.
      pose proof (Rmult_le_compat_l _ _ _ p0 M0) as c0.
      assert (z : Rabs (s - t) * 0 = 0) by ring_paths. rewrite z in c0.
      destruct (LEM (A x) _) as [a | n].
      - rewrite (rind_in A x a).
        pose proof (Rabs_triang (g (s * x)) (- g (t * x))) as k. rewrite Rabs_Ropp in k.
        pose proof (gb (s * x)). pose proof (gb (t * x)). cbn in k |- *. unfold c; linarith.
      - rewrite (rind_out A x n).
        assert (xM : Rabs x ≤ M).
        { destruct (Rle_lt_dec (Rabs x) M) as [l | l]; [exact l | destruct (n l)]. }
        refine (Rle_trans _ _ _ (gl _ _) _).
        assert (e : s * x - t * x = (s - t) * x) by ring_paths. rewrite e, Rabs_mult.
        pose proof (Rmult_le_compat_l _ _ _ p0 xM).
        assert (z2 : (2 : R) * 0 = 0) by ring_paths. rewrite z2. unfold c. linarith. }
    rewrite (expectation_plus Q (fun _ => c) (fun x => 2 * rind A x)), expectation_const,
      expectation_scal, (expectation_rind Q A mA).
    2-4: exact _.
    pose proof (scaled_small M (Rabs (s - t)) (eps / 2) M0 (Rabs_pos _) hs) as k.
    assert (e : eps / 2 / 2 + eps / 2 / 2 = eps / 2)
      by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
    assert (e2 : eps / 2 + eps / 2 = eps) by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
    assert (k2 : Rabs (s - t) * M = M * Rabs (s - t)) by ring_paths.
    unfold c. rewrite k2. linarith.
  Qed.

  (** [φ] is continuous: both its parts are. *)
  Theorem char_fn_re_continuous (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} (t : R)
    : continuity_pt (fun s => Re (char_fn Q s)) t.
  Proof.
    exact (expectation_scale_continuous Q cos continuity_pt_cos cos_abs_le cos_lipschitz t).
  Qed.

  Theorem char_fn_im_continuous (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} (t : R)
    : continuity_pt (fun s => Im (char_fn Q s)) t.
  Proof.
    exact (expectation_scale_continuous Q sin continuity_pt_sin sin_abs_le sin_lipschitz t).
  Qed.

End CharFn.

(** * 6. Examples *)

Section Examples.

  Context `{Univalence} `{ExcludedMiddle} (Q : (R -> HProp) -> R).

  (** The parts of [φ(t)] are the expectations of [cos (t x)] and
      [sin (t x)]. *)
  Example char_fn_re (t : R) : Re (char_fn Q t) = expectation Q (fun x => cos (t * x))
    := idpath.

  Example char_fn_im (t : R) : Im (char_fn Q t) = expectation Q (fun x => sin (t * x))
    := idpath.

  (** At [t = 0] the parts are the expectations of [cos 0] and
      [sin 0]. *)
  Example char_fn_at_0 : char_fn Q 0 = Build_C (expectation Q (fun x => cos (0 * x)))
                                               (expectation Q (fun x => sin (0 * x)))
    := idpath.

End Examples.
