(** The square wave: [1] where [sin t > 0], [-1] where [sin t < 0], and [0] where [sin t = 0].
    It is measurable, bounded, of period [2π] and odd. An even continuous function integrates
    to [0] against it, by the two halves of the circle ([even_square_integral]), and it carries
    a one-sided limit across a jump.

    Original over [Measure/RealSign], [Fourier/CircleWindow] and [Fourier/KernelProperties]. No text
    is followed.

    Contents:
    1. The square wave
    2. Against the Dirichlet kernel
    3. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity TrigSeries TrigIdentities TrigDerivative Pi CosZero
  Tan Derivatives Primitive Integral IntegralLinear IntegralContinuous IntegrationRules ExtremeValue.
From Quince.Measure Require Import MeasurableMap Borel Integrable IntegralLinear MeasurableReal
  IndicatorReal LebesgueRiemann LebesgueContinuous LebesgueBorel WithDensity AlmostEverywhere
  IntegralAE RealSign.
From Quince.Fourier Require Import TrigIntegrals FejerKernel KernelProperties Periodic
  CircleMeasure CircleWindow CircleReflect.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section SquareWave.

  Context `{HasTrChoice 0 nat}.

  (** * 1. The square wave *)

  Definition square_wave `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : R := real_sign (sin t).

  Global Instance measurable_square_wave `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasurableMap square_wave.
  Proof.
    pose proof (measurable_of_continuity_pt sin continuity_pt_sin).
    exact (measurable_compose sin real_sign).
  Qed.

  Lemma square_wave_periodic `{lem : ExcludedMiddle} `{ua : Univalence} : periodic square_wave.
  Proof.
    intros t. exact (ap real_sign (fst (sin_cos_two_pi t))).
  Qed.

  Lemma square_wave_odd `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : square_wave (- t) = - square_wave t.
  Proof.
    unfold square_wave. rewrite (fst (sin_cos_neg t)). exact (real_sign_opp _).
  Qed.

  Lemma square_wave_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : Rabs (square_wave t) ≤ 1.
  Proof. exact (real_sign_abs _). Qed.

  Global Instance integrable_square_wave `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsIntegrable circle_measure square_wave.
  Proof.
    pose proof (integrable_circle_continuous (fun _ => 1) (continuity_pt_const 1)).
    refine (integrable_dominated circle_measure _ (fun _ => 1) _).
    intros t. rewrite Rabs_R1. exact (square_wave_abs t).
  Qed.

  (** * 2. Against the Dirichlet kernel *)

  Lemma dirichlet_square_integrable `{lem : ExcludedMiddle} `{ua : Univalence} (N : nat)
    : IsIntegrable circle_measure (fun t => dirichlet N t * square_wave t).
  Proof.
    exact (integrable_circle_kernel (dirichlet N) (continuity_pt_dirichlet N)
             (dirichlet_periodic N) square_wave).
  Qed.

  Local Lemma sin_pos_half_period `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (h0 : 0 < t) (h1 : t < pi) : 0 < sin t.
  Proof.
    pose proof (snd pi_bounds) as pu. pose proof Rlt_0_2.
    assert (e : t = t / 2 + t / 2) by cfield_lra.
    rewrite e, (fst (sin_cos_plus (t / 2) (t / 2))).
    pose proof (sin_pos_02 (t / 2) ltac:(linarith) ltac:(linarith)) as s.
    pose proof (cos_pos_pi_half (t / 2) ltac:(linarith) ltac:(linarith)) as c.
    pose proof (Rmult_lt_0_compat _ _ s c) as m.
    assert (e2 : sin (t / 2) * cos (t / 2) + cos (t / 2) * sin (t / 2)
                 = 2 * (sin (t / 2) * cos (t / 2))) by cring_paths.
    rewrite e2. exact (Rmult_lt_0_compat _ _ Rlt_0_2 m).
  Qed.

  Lemma square_wave_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (h0 : 0 < t) (h1 : t < pi) : square_wave t = 1.
  Proof. exact (real_sign_pos _ (sin_pos_half_period t h0 h1)). Qed.

  Lemma square_wave_neg `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (h0 : - pi < t) (h1 : t < 0) : square_wave t = - (1).
  Proof.
    pose proof (sin_pos_half_period (- t) ltac:(linarith) ltac:(linarith)) as s.
    rewrite (fst (sin_cos_neg t)) in s.
    exact (real_sign_neg (sin t) ltac:(linarith)).
  Qed.

  (** An even continuous function has the same integral over the two halves of the circle. *)
  Local Lemma riemann_even_halves `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (hg : forall x, continuity_pt g x)
    (he : forall t, g (- t) = g t) (p : Riemann_integrable g (- pi) 0)
    (q : Riemann_integrable g 0 pi)
    : RiemannInt g (- pi) 0 p = RiemannInt g 0 pi q.
  Proof.
    pose proof pi_pos as hpi.
    assert (l : - pi ≤ 0) by linarith.
    assert (cn : continuous_on (fun t => g (0 - t) * - (1)) (- pi) 0).
    { intros t _ _. apply continuity_pt_mult; [| apply continuity_pt_const].
      apply (continuity_pt_comp (fun y => 0 - y) g t); [| exact (hg _)].
      exact (continuity_pt_minus _ _ t (continuity_pt_const _ t) (continuity_pt_id t)). }
    pose (pn := continuity_implies_RiemannInt _ _ _ l cn).
    assert (dphi : forall t, - pi ≤ t -> t ≤ 0 -> derivable_pt_lim (fun y => 0 - y) t (- (1))).
    { intros t _ _.
      refine (transport (derivable_pt_lim _ t) _
                (derivable_pt_lim_minus _ _ t _ _ (derivable_pt_lim_const 0 t)
                   (derivable_pt_lim_id t))).
      cring_paths. }
    pose proof (RiemannInt_substitution g hg _ _ _ _ dphi pn) as s.
    cbn beta in s.
    assert (e1 : 0 - - pi = pi) by cring_paths.
    assert (e2 : 0 - 0 = (0 : R)) by cring_paths.
    rewrite e1, e2, (primitive_lt g hg pi 0 hpi q) in s.
    assert (cm : continuous_on (fun t => - g t) (- pi) 0).
    { intros t _ _. exact (continuity_pt_opp _ t (hg t)). }
    assert (op : RiemannInt (fun t => g (0 - t) * - (1)) (- pi) 0 pn
                 = - RiemannInt g (- pi) 0 p).
    { refine (_ @ RiemannInt_opp _ _ _ p (continuity_implies_RiemannInt _ _ _ l cm)).
      apply RiemannInt_ext. intros y.
      assert (e3 : 0 - y = - y) by cring_paths.
      rewrite e3, he. cring_paths. }
    rewrite op in s. linarith.
  Qed.

  (** Off [0] and [-π], the square wave on the circle is the difference of the two halves. *)
  Local Lemma square_circle_pieces `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (t : R) (n1 : t <> - pi) (n2 : t <> 0)
    : g t * square_wave t * rind circle_set t = piece g 0 pi t - piece g (- pi) 0 t.
  Proof.
    pose proof pi_pos as hpi. unfold piece, circle_set.
    destruct (Rle_lt_dec (- pi) t) as [a | a].
    - assert (a' : - pi < t).
      { destruct (Rle_lt_dec t (- pi)) as [c | c]; [| exact c].
        destruct (n1 (Rle_antisym _ _ c a)). }
      destruct (Rle_lt_dec 0 t) as [b | b].
      + assert (b' : 0 < t).
        { destruct (Rle_lt_dec t 0) as [c | c]; [| exact c].
          destruct (n2 (Rle_antisym _ _ c b)). }
        destruct (Rle_lt_dec pi t) as [c | c].
        * rewrite (rind_ico_ge (- pi) pi t c), (rind_ico_ge 0 pi t c), (rind_ico_ge (- pi) 0 t b).
          cring_paths.
        * rewrite (rind_ico_in (- pi) pi t a c), (rind_ico_in 0 pi t b c),
            (rind_ico_ge (- pi) 0 t b), (square_wave_pos t b' c).
          cring_paths.
      + rewrite (rind_ico_in (- pi) pi t a ltac:(linarith)), (rind_ico_lt 0 pi t b),
          (rind_ico_in (- pi) 0 t a b), (square_wave_neg t a' b).
        cring_paths.
    - rewrite (rind_ico_lt (- pi) pi t a), (rind_ico_lt 0 pi t ltac:(linarith)),
        (rind_ico_lt (- pi) 0 t a).
      cring_paths.
  Qed.

  Theorem even_square_integral `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (hg : forall x, continuity_pt g x)
    (he : forall t, g (- t) = g t)
    : integral circle_measure (fun t => g t * square_wave t) = 0.
  Proof.
    pose proof pi_pos as hpi.
    pose proof (measurable_of_continuity_pt g hg) as mg.
    pose proof (locally_bounded_continuous g hg) as lb.
    pose proof (integrable_piece g lb 0 pi) as i1.
    pose proof (integrable_piece g lb (- pi) 0) as i2.
    assert (l1 : - pi ≤ 0) by linarith.
    assert (l2 : 0 ≤ pi) by linarith.
    pose (p := continuity_implies_RiemannInt g _ _ l1 (fun t _ _ => hg t)).
    pose (q := continuity_implies_RiemannInt g _ _ l2 (fun t _ _ => hg t)).
    pose proof (lebesgue_riemann g lb 0 pi q) as e1.
    pose proof (lebesgue_riemann g lb (- pi) 0 p) as e2.
    pose proof (riemann_even_halves g hg he p q) as e3.
    refine (integral_with_density lebesgue (rind circle_set) (rind_nonneg circle_set) _ @ _).
    refine (integral_ae_eq lebesgue _ (fun t => piece g 0 pi t + - piece g (- pi) 0 t)
              (ae_mono lebesgue _ _ _ (ae_and lebesgue _ _ (ae_ne_point (- pi)) (ae_ne_point 0))) @ _).
    { intros t [n1 n2]. exact (square_circle_pieces g t n1 n2). }
    refine (integral_plus lebesgue _ _ @ _).
    rewrite (integral_opp lebesgue (piece g (- pi) 0)).
    rewrite <- e1, <- e2, e3. cring_paths.
  Qed.

  Theorem dirichlet_square_integral `{lem : ExcludedMiddle} `{ua : Univalence} (N : nat)
    : integral circle_measure (fun t => dirichlet N t * square_wave t) = 0.
  Proof.
    exact (even_square_integral (dirichlet N) (continuity_pt_dirichlet N) (dirichlet_even N)).
  Qed.

End SquareWave.

(** * 3. Examples *)

Section Examples.

  Context `{HasTrChoice 0 nat}.

  Example square_wave_at_zero `{lem : ExcludedMiddle} `{ua : Univalence} : square_wave 0 = 0.
  Proof. unfold square_wave. rewrite sin_0. exact real_sign_zero. Qed.

End Examples.
