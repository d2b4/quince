(** The cosine and sine expectations of the standard normal law:
    [E cos (t Z) = e^{-t²/2}] ([normal_expect_cos]) and [E sin (t Z) = 0]
    ([normal_expect_sin]). Write [ψ(t) = E cos (t Z)] and
    [χ(t) = E sin (t Z)]. Stein's identity
    [E [Z u(Z)] = E [u'(Z)]], for [u] bounded by [1] with a bounded
    continuous derivative ([stein_identity]), is integration by parts
    against the density [φ], whose derivative is [- x φ(x)]: [u φ] is a
    primitive of [(u' - x u) φ] and tends to [0] at both ends. It gives
    [E [Z sin (t Z)] = t ψ(t)] ([stein_sin]) and
    [E [Z cos (t Z)] = - t χ(t)] ([stein_cos]). Differentiating under the
    integral (Measure/DerivableIntegral), with [1 + x²] dominating
    [|x sin (s x)|] and [|x cos (s x)|], gives [ψ'(t) = - E [Z sin (t Z)]]
    and [χ'(t) = E [Z cos (t Z)]], so [ψ' = - t ψ] and [χ' = - t χ]
    ([normal_cos_derivative], [normal_sin_derivative]). A solution of
    [y' = - t y] is [y(0) e^{-t²/2}] ([gaussian_ode]), since
    [y(t) e^{t²/2}] has derivative [0]; with [ψ(0) = 1] and [χ(0) = 0]
    this is the formula. Countable choice ([HasTrChoice 0 nat]) enters
    through [derivable_integral] and [dprob]. This lives here, not with
    the characteristic function in Statistics/CharFnNormal, because
    Fourier/Gaussian needs it and Fourier/ does not import Statistics/.

    Original, following Avigad, Hölzl and Serafin, "A formally verified
    proof of the central limit theorem", arXiv 1405.7012v3, section 4.2,
    p. 28, for the statement; they compute it from the moments of the
    normal law, following Billingsley, while the route here, through the
    differential equation and Stein's identity, is the repository's own.

    Contents:
    1. The Gaussian differential equation
    2. Integrability under the standard normal law
    3. Stein's identity
    4. The derivatives of the two parts
    5. The two expectations
    6. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Derivatives ChainRule MeanValue Exp ExpDerivative
  TrigSeries TrigDerivative TrigBounds ImproperLine.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  MeasurableTrig DerivableIntegral.
From Quince.Probability Require Import ProbabilityMeasure Density LebesgueExpectation
  WeakConvergence NormalDensity SteinBounded SteinSolution DensityMeasure DensityIntegrable.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The Gaussian differential equation *)

Section GaussianODE.


  (** A solution of [y' = - t y] is [y(0) e^{-t²/2}]. *)
  Lemma gaussian_ode `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R -> R) (hd : forall t, derivable_pt_lim y t (- (t * y t))) (t : R)
    : y t = y 0 * exp (- (t * t / 2)).
  Proof.
    pose (k := fun s => y s * exp (/ 2 * (s * s))).
    assert (hk : forall s, derivable_pt_lim k s 0).
    { intro s.
      pose proof (derivable_pt_lim_scal (/ 2) (fun u => u * u) s _
                    (derivable_pt_lim_mult _ _ s _ _ (derivable_pt_lim_id s)
                       (derivable_pt_lim_id s))) as q.
      pose proof (derivable_pt_lim_mult _ _ s _ _ (hd s) (derivable_pt_lim_exp_comp _ s _ q)) as m.
      refine (transport (derivable_pt_lim k s) _ m). cbv beta.
      cfield_paths. apply Rlt_neq; exact Rlt_0_2. }
    pose proof (deriv_zero_const k hk t) as c. unfold k in c.
    assert (z : / 2 * ((0 : R) * 0) = 0) by cring_paths. rewrite z, exp_0 in c.
    assert (p : exp (/ 2 * (t * t)) * exp (- (t * t / 2)) = 1).
    { refine ((exp_plus _ _)^ @ ap exp _ @ exp_0). cfield_paths.
      apply Rlt_neq; exact Rlt_0_2. }
    transitivity (y t * exp (/ 2 * (t * t)) * exp (- (t * t / 2))).
    { refine (_ @ ap (fun r => y t * r) p^ @ _); cring_paths. }
    rewrite c. cring_paths.
  Qed.

End GaussianODE.

Section NormalTrig.

  Context `{HasTrChoice 0 nat}.

  #[local] Instance measurable_std_normal_density `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsMeasurableMap (dens (normal_density 0 1 Rlt_0_1))
    := measurable_continuous_R _ (continuity_normal 0 1 Rlt_0_1).

  Local Notation N := (dprob (normal_density 0 1 Rlt_0_1)).

  (** * 2. Integrability under the standard normal law *)

  Lemma integrable_normal_sq `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsIntegrable (pmeasure N) (fun x => x * x).
  Proof.
    pose proof (measurable_continuous_R (fun x => x * x)
                  (fun x => continuity_pt_mult _ _ x (continuity_pt_id x) (continuity_pt_id x))).
    refine (integrable_dprob _ (fun x => x * x) (fun x => Rle_0_sqr x) (1 * 1) _).
    assert (e : (fun x : R => (x - 0) * (x - 0)) = (fun x => x * x)).
    { apply path_forall. intro x. cring_paths. }
    rewrite <- e. exact (snd (normal_variance 0 1 Rlt_0_1)).
  Qed.

  Lemma integrable_normal_dom `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsIntegrable (pmeasure N) (fun x => 1 + x * x).
  Proof.
    pose proof integrable_normal_sq.
    pose proof (integrable_bounded N (fun _ => 1) 1
                  (fun _ => transport (fun r => r ≤ 1) Rabs_R1^ (Rle_refl 1))).
    exact _.
  Qed.

  Lemma abs_le_dom `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : Rabs x ≤ 1 + x * x.
  Proof.
    pose proof (Rabs_pos x) as a. pose proof (Rle_0_sqr (Rabs x - 1)) as b.
    assert (e : (Rabs x - 1) * (Rabs x - 1) = x * x - 2 * Rabs x + 1).
    { assert (sq : Rabs x * Rabs x = x * x).
      { rewrite <- (Rabs_mult x x). exact (Rabs_pos_eq _ (Rle_0_sqr x)). }
      rewrite <- sq. cring_paths. }
    rewrite e in b. linarith.
  Qed.

  (** [x u(x)] is integrable for a measurable [u] with [|u| ≤ 1]. *)
  Lemma integrable_normal_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : R -> R) `{!IsMeasurableMap u}
    (hu : forall x, Rabs (u x) ≤ 1)
    : IsIntegrable (pmeasure N) (fun x => x * u x).
  Proof.
    pose proof (measurable_continuous_R (fun x => x) continuity_pt_id).
    pose proof integrable_normal_dom.
    refine (integrable_dominated _ _ (fun x => 1 + x * x) _).
    intro x. rewrite Rabs_mult.
    refine (Rle_trans _ _ _ _ (Rle_abs _)).
    refine (Rle_trans _ _ _ _ (abs_le_dom x)).
    pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos x) (hu x)) as m.
    rewrite Rmult_1_r in m. exact m.
  Qed.

  (** * 3. Stein's identity *)

  (** [E [Z u(Z)] = E [u'(Z)]] for [u] bounded by [1] with a continuous
      derivative bounded by [B]. *)
  Theorem stein_identity `{lem : ExcludedMiddle} `{ua : Univalence}
      (u u' : R -> R) (hd : forall x, derivable_pt_lim u x (u' x))
    (cu' : forall x, continuity_pt u' x) (B : R) (hu : forall x, Rabs (u x) ≤ 1)
    (hu' : forall x, Rabs (u' x) ≤ B)
    : expectation N (fun x => x * u x) = expectation N u'.
  Proof.
    pose proof (fun x => derivable_continuous_pt _ x _ (hd x)) as cu.
    pose proof (measurable_continuous_R u cu). pose proof (measurable_continuous_R u' cu').
    pose proof (integrable_normal_mult u hu).
    pose proof (integrable_bounded N u' B hu').
    pose (w := fun x => u' x - x * u x).
    assert (cw : forall x, continuity_pt (fun x => w x * std_normal x) x).
    { intro x. unfold w.
      refine (continuity_pt_mult _ _ x (continuity_pt_minus _ _ x (cu' x) _)
                (continuity_std_normal x)).
      exact (continuity_pt_mult _ _ x (continuity_pt_id x) (cu x)). }
    assert (dw : forall x, derivable_pt_lim (fun y => u y * std_normal y) x (w x * std_normal x)).
    { intro x.
      refine (transport (derivable_pt_lim _ x) _
                (derivable_pt_lim_mult _ _ x _ _ (hd x) (derivable_std_normal x))).
      unfold w. cring_paths. }
    pose proof (bounded_times_normal u 1 hu) as [l1 l2].
    pose proof (improper_of_limits _ _ cw dw 0 0 l1 l2) as hi.
    assert (gi : IsIntegrable (pmeasure N) w) by (unfold w; exact _).
    pose proof (expectation_density (normal_density 0 1 Rlt_0_1) w (gi := gi) (0 - 0) hi) as e.
    unfold w in e. rewrite (expectation_plus N u' (fun x => - (x * u x))), expectation_opp in e.
    assert (z : (0 : R) - 0 = 0) by cring_paths. rewrite z in e.
    linarith.
  Qed.

  (** [E [Z sin (t Z)] = t E cos (t Z)]. *)
  Lemma stein_sin `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : expectation N (fun x => x * sin (t * x))
                             = t * expectation N (fun x => cos (t * x)).
  Proof.
    pose proof (measurable_cos_scale t).
    refine (stein_identity (fun x => sin (t * x)) (fun x => t * cos (t * x)) _ _ (Rabs t) _ _
            @ expectation_scal N t _).
    - intro x. refine (transport (derivable_pt_lim _ x) _
                         (derivable_pt_lim_comp (fun y => t * y) sin x _ _
                            (derivable_pt_lim_scal t _ x _ (derivable_pt_lim_id x))
                            (derivable_pt_lim_sin (t * x)))).
      cring_paths.
    - intro x. exact (continuity_pt_mult _ _ x (continuity_pt_const t x)
                        (continuity_pt_scale cos continuity_pt_cos t x)).
    - intro x. exact (sin_abs_le _).
    - intro x. rewrite Rabs_mult.
      pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos t) (cos_abs_le (t * x))) as m.
      rewrite Rmult_1_r in m. exact m.
  Qed.

  (** [E [Z cos (t Z)] = - t E sin (t Z)]. *)
  Lemma stein_cos `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : expectation N (fun x => x * cos (t * x))
                             = - (t * expectation N (fun x => sin (t * x))).
  Proof.
    pose proof (measurable_sin_scale t).
    refine (stein_identity (fun x => cos (t * x)) (fun x => - (t * sin (t * x))) _ _ (Rabs t) _ _
            @ _).
    - intro x. refine (transport (derivable_pt_lim _ x) _
                         (derivable_pt_lim_comp (fun y => t * y) cos x _ _
                            (derivable_pt_lim_scal t _ x _ (derivable_pt_lim_id x))
                            (derivable_pt_lim_cos (t * x)))).
      cring_paths.
    - intro x. exact (continuity_pt_opp _ x (continuity_pt_mult _ _ x (continuity_pt_const t x)
                        (continuity_pt_scale sin continuity_pt_sin t x))).
    - intro x. exact (cos_abs_le _).
    - intro x. rewrite Rabs_Ropp, Rabs_mult.
      pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos t) (sin_abs_le (t * x))) as m.
      rewrite Rmult_1_r in m. exact m.
    - rewrite expectation_opp, (expectation_scal N t); [reflexivity | exact _].
  Qed.

  (** * 4. The derivatives of the two parts *)

  Lemma abs_mult_le_dom `{lem : ExcludedMiddle} `{ua : Univalence}
      (v x : R) (hv : Rabs v ≤ 1) : Rabs (v * x) ≤ 1 + x * x.
  Proof.
    rewrite Rabs_mult. refine (Rle_trans _ _ _ _ (abs_le_dom x)).
    pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos x) hv) as m.
    rewrite Rmult_1_l in m. exact m.
  Qed.

  Lemma derivable_trig_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      (g g' : R -> R) (hg : forall y, derivable_pt_lim g y (g' y)) (s x : R)
    : derivable_pt_lim (fun u => g (u * x)) s (g' (s * x) * x).
  Proof.
    refine (transport (derivable_pt_lim _ s) _
              (derivable_pt_lim_comp (fun u => u * x) g s _ _
                 (derivable_pt_lim_mult (fun u => u) (fun _ => x) s _ _ (derivable_pt_lim_id s)
                    (derivable_pt_lim_const x s))
                 (hg (s * x)))).
    cring_paths.
  Qed.

  (** [ψ'(t) = - t ψ(t)] for [ψ(t) = E cos (t Z)]. *)
  Theorem normal_cos_derivative `{lem : ExcludedMiddle} `{ua : Univalence} (t : R)
    : derivable_pt_lim (fun s => expectation N (fun x => cos (s * x))) t
        (- (t * expectation N (fun x => cos (t * x)))).
  Proof.
    pose proof integrable_normal_dom.
    pose proof (fun s => integrable_bounded N (fun x => cos (s * x))
                           (IsMeasurableMap0 := measurable_cos_scale s) 1
                           (fun x => cos_abs_le _)) as hf.
    pose proof (derivable_integral (pmeasure N) (fun s x => cos (s * x))
                  (fun s x => - sin (s * x) * x) t hf
                  (fun s x => derivable_trig_scale cos (fun y => - sin y) derivable_pt_lim_cos s x)
                  (fun x => 1 + x * x) 1 Rlt_0_1
                  (fun s x _ => abs_mult_le_dom _ x
                                  (transport (fun r => r ≤ 1) (Rabs_Ropp _)^ (sin_abs_le _))))
      as [_ d].
    refine (transport (derivable_pt_lim _ t) _ d).
    change (expectation N (fun x => - sin (t * x) * x)
            = - (t * expectation N (fun x => cos (t * x)))).
    rewrite <- stein_sin, <- expectation_opp. apply ap. apply path_forall. intro x. cring_paths.
  Qed.

  (** [χ'(t) = - t χ(t)] for [χ(t) = E sin (t Z)]. *)
  Theorem normal_sin_derivative `{lem : ExcludedMiddle} `{ua : Univalence} (t : R)
    : derivable_pt_lim (fun s => expectation N (fun x => sin (s * x))) t
        (- (t * expectation N (fun x => sin (t * x)))).
  Proof.
    pose proof integrable_normal_dom.
    pose proof (fun s => integrable_bounded N (fun x => sin (s * x))
                           (IsMeasurableMap0 := measurable_sin_scale s) 1
                           (fun x => sin_abs_le _)) as hf.
    pose proof (derivable_integral (pmeasure N) (fun s x => sin (s * x))
                  (fun s x => cos (s * x) * x) t hf
                  (fun s x => derivable_trig_scale sin cos derivable_pt_lim_sin s x)
                  (fun x => 1 + x * x) 1 Rlt_0_1
                  (fun s x _ => abs_mult_le_dom _ x (cos_abs_le _)))
      as [_ d].
    refine (transport (derivable_pt_lim _ t) _ d).
    change (expectation N (fun x => cos (t * x) * x)
            = - (t * expectation N (fun x => sin (t * x)))).
    rewrite <- stein_cos. apply ap. apply path_forall. intro x. cring_paths.
  Qed.

  (** * 5. The two expectations *)

  Local Lemma normal_expect_at_0 `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) : expectation N (fun x => g (0 * x)) = g 0.
  Proof.
    assert (e : (fun x : R => g (0 * x)) = (fun _ => g 0)).
    { apply path_forall; intro x. assert (z : 0 * x = 0) by cring_paths. rewrite z. reflexivity. }
    rewrite e. exact (expectation_const N (g 0)).
  Qed.

  Theorem normal_expect_cos `{lem : ExcludedMiddle} `{ua : Univalence} (t : R)
    : expectation N (fun x => cos (t * x)) = exp (- (t * t / 2)).
  Proof.
    refine (gaussian_ode (fun s => expectation N (fun x => cos (s * x))) normal_cos_derivative t
            @ _).
    cbv beta. rewrite (normal_expect_at_0 cos), cos_0. cring_paths.
  Qed.

  Theorem normal_expect_sin `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : expectation N (fun x => sin (t * x)) = 0.
  Proof.
    refine (gaussian_ode (fun s => expectation N (fun x => sin (s * x))) normal_sin_derivative t
            @ _).
    cbv beta. rewrite (normal_expect_at_0 sin), sin_0. cring_paths.
  Qed.

  (** * 6. Examples *)

  (** [E cos Z = e^{-1/2}]. *)
  Example normal_cos_one `{lem : ExcludedMiddle} `{ua : Univalence}
      : expectation N (fun x => cos (1 * x)) = exp (- (1 * 1 / 2))
    := normal_expect_cos 1.

End NormalTrig.
