(** Noise divided by the scale of Tsitsiklis's theorem 1, the paper's
    [w̃ᵢ(t) = wᵢ(t)/G(t)] (Machine Learning 16, 1994, p. 191). For a factor
    [φ] measurable over a sub-σ-algebra [G] and bounded, the noise
    [φ w] keeps a conditional expectation zero given [G]
    ([Measure/CondExpTower]); if [g] is a conditional expectation of
    [w²] given [G], then [φ² g] is one of [(φ w)²]
    ([Measure/CondExpPosFactor]), and it is below [K] almost everywhere
    when [g ≤ b] and [φ² b ≤ K]. With [φ = 1/Gₜ] this turns a
    conditional second moment below [A + B Mₜ²] into one below
    [A + B (1 + ε)²] ([MDP/TsitsiklisConstants]).

    Re-proved from FormalML QLearn/Tsitsiklis (the scaled noise [ww], its
    conditional expectation and the bound on its conditional second
    moment inside [Tsitsiklis1]; lines 3560-3740 read; the module names
    no author; IBM's FormalML project).
    Changes: any bounded factor measurable over [G] in place of
    [1/Gₜ]; the conditional expectation zero in [L²] by the factor law
    of the projection rather than through [IsFiniteExpectation]; the
    conditional second moment through the integral form of the factor
    law.

    Contents:
    1. The conditional expectation
    2. The conditional second moment

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/Tsitsiklis (the scaled noise `ww`,
    its conditional expectation and conditional second moment inside
    `Tsitsiklis1`, lines 3560-3740 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 11973 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Colimits.Quotient.
From Quince.Hierarchy Require Import Notations Orders Projective CRingTactic.
From Quince.Reals Require Import Axioms Inequalities Abs.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap
  Borel ExtendedReal ExtendedSeries Measure MeasurableReal MeasurableExtended
  SimpleIntegral Integral AlmostEverywhere ExtendedSets LpIntegrable LpSpace
  L2Hilbert CondExpL2 CondExpPos CondExpPosFactor CondExpTower.
From Quince.MDP Require Import DvoretzkyL2.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

Section Noise.

  (** * 1. The conditional expectation *)

  Theorem cond_exp_factor_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {X : Type} `{H : Measurable X}
      `{IsSigmaAlgebra0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
      `{IsMeasure0 : !IsMeasure mu} (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G)
      (sub : forall U, G U -> is_measurable U) (phi : X -> R) (mphi : @IsMeasurableMap X R G _ phi)
      (c : R) (hphi : forall x, Rabs (phi x) ≤ c) (w : X -> R) `{!IsLp mu 2 w}
    (hce : cond_exp mu G sG sub (l2_class mu w) = zero_l2 mu)
    : cond_exp mu G sG sub
        (l2_class mu (fun x => phi x * w x) (IsLp0 := islp_factor mu G sub phi c mphi hphi w))
      = zero_l2 mu.
  Proof.
    pose proof (cond_exp_factor mu G sG sub phi c mphi hphi (l2_class mu w)) as e.
    change (cond_exp mu G sG sub (l2_factor mu G sub phi c mphi hphi (l2_class mu w)) = zero_l2 mu).
    rewrite e, hce. unfold zero_l2, LpModule.zero_lp, lp_zero. apply qglue.
    refine (ae_of_all mu _ (fun x => _)). cbn. cring_paths.
  Qed.

  (** * 2. The conditional second moment *)

  Theorem cond_exp_pos_factor_sq `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U) (phi : X -> R)
      (mphi : @IsMeasurableMap X R G _ phi) (w : X -> R) `{!IsMeasurableMap w} (g : X -> ennreal)
    (hg : is_cond_exp_pos mu G (fun x => of_real (w x * w x)) g)
    : is_cond_exp_pos mu G (fun x => of_real (phi x * w x * (phi x * w x)))
        (fun x => of_real (phi x * phi x) * g x).
  Proof.
    pose proof (measurable_of_real (H := G) _ (IsMeasurableMap0 := measurable_real_mult (H := G) phi phi))
      as mp.
    split.
    - exact (measurable_ennreal_mult (H := G) _ g (IsMeasurableMap0 := mp) (IsMeasurableMap1 := fst hg)).
    - intros A gA.
      pose proof (measurable_mult_indicator (H := G) _ A gA (IsMeasurableMap0 := mp)) as mh.
      pose proof (cond_exp_pos_factor mu G sG sub (fun x => of_real (w x * w x)) g hg _ mh) as q.
      refine (_ @ q @ _); apply (ap (lintegral mu)); apply path_forall; intros x.
      + rewrite ennreal_mult_assoc, (ennreal_mult_comm (g x)). reflexivity.
      + rewrite ennreal_mult_assoc, (of_real_mult_nonneg _ _ (Rle_0_sqr (w x))).
        apply (ap (fun t => of_real t * indicator A x)). cring_paths.
  Qed.

  (** Below [K] almost everywhere when [g ≤ b] and [φ² b ≤ K]. *)
  Theorem cond_exp_pos_factor_sq_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (phi : X -> R)
      (g : X -> ennreal) (b : X -> R)
    (hb : ae mu (fun x => g x ≤ of_real (b x))) (K : nonneg_real)
    (hK : forall x, phi x * phi x * b x ≤ K.1)
    : ae mu (fun x => of_real (phi x * phi x) * g x ≤ inl K).
  Proof.
    refine (ae_mono mu _ _ (fun x l => _) hb).
    refine (transitivity (ennreal_mult_le_compat_l _ _ _ l) _).
    rewrite (of_real_mult_nonneg _ _ (Rle_0_sqr (phi x))).
    exact (snd (of_real_le_iff _ K) (hK x)).
  Qed.
End Noise.
