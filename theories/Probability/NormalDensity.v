(** The normal density of mean [μ] and standard deviation [σ > 0]:
    with [s = σ √2], [φ (x) = exp (- ((x - μ) / s)²) / (s √π)], which is
    [exp (- (x - μ)² / (2 σ²)) / (σ √(2 π))]. Under [ExcludedMiddle]:
    its total mass is [1], by the Gaussian integral and the change of
    variables [x ↦ (x - μ) / s]. Since [φ' (x) = - 2 (x - μ) φ (x) / s²],
    [(x - μ) φ] is the derivative of [- s² φ / 2], and [(x - μ)² φ] is
    [s² φ / 2] plus the derivative of [- s² (x - μ) φ / 2]; these
    primitives vanish at infinity, so the mean is [μ] and the variance
    [s² / 2 = σ²]. The standard normal density [normal 0 1] is
    [std_normal], with [φ' (x) = - x φ (x)] and [φ (- x) = φ (x)].

    Original; textbook statements.

    Contents:
    1. The density
    2. Its derivative and tails
    3. Mean and variance
    4. The standard normal density

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Exp ExpDerivative Sqrt Pi GaussianDerivative Gaussian
  GaussianTail Continuity Derivatives ImproperLine ImproperAlgebra ImproperSubstitution.
From Quince.Probability Require Import Density.
From Quince.Reals Require Import Positivity.
Local Open Scope hierarchy_scope.

Section Normal.

  Context (mu sigma : R) (hs : 0 < sigma).

  (** * 1. The density *)

  Definition normal_scale `{lem : ExcludedMiddle} `{ua : Univalence} : R := sigma * sqrt 2.

  Example normal_scale_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
      : normal_scale = sigma * sqrt 2 := idpath.

  Definition normal `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : R
    := / sqrt pi * (gauss ((x - mu) / normal_scale) * / normal_scale).

  Example normal_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
    : normal x = / sqrt pi * (gauss ((x - mu) / normal_scale) * / normal_scale) := idpath.

  Lemma sqrt2_sq `{lem : ExcludedMiddle} `{ua : Univalence} : sqrt 2 * sqrt 2 = 2.
  Proof. exact (sqrt_sqrt 2 (Rlt_le_incl _ _ Rlt_0_2)). Qed.

  Lemma scale_pos `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < normal_scale.
  Proof. exact (Rmult_lt_0_compat _ _ hs (sqrt_lt_pos _ Rlt_0_2)). Qed.

  Lemma sqrt_pi_pos `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < sqrt pi.
  Proof. exact (sqrt_lt_pos _ pi_pos). Qed.

  Lemma normal_pos `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 < normal x.
  Proof.
    exact (Rmult_lt_0_compat _ _ (Rinv_pos _ sqrt_pi_pos)
             (Rmult_lt_0_compat _ _ (gauss_pos _) (Rinv_pos _ scale_pos))).
  Qed.

  Theorem normal_formula `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
    : normal x
      = / (sigma * sqrt (2 * pi)) * exp (- ((x - mu) * (x - mu)) / (2 * (sigma * sigma))).
  Proof.
    pose proof (sqrt_lt_pos _ Rlt_0_2) as r0. pose proof sqrt_pi_pos as q0.
    unfold normal, normal_scale, gauss. rewrite (sqrt_mult 2 pi Rlt_0_2 pi_pos).
    assert (e : forall r, 0 < r -> r * r = 2
                -> - ((x - mu) / (sigma * r) * ((x - mu) / (sigma * r)))
                   = - ((x - mu) * (x - mu)) / (2 * (sigma * sigma))).
    { intros r hr hrr. rewrite <- hrr. cfield_paths; repeat split; apply Rlt_neq; assumption. }
    rewrite (e _ r0 sqrt2_sq). cfield_paths; repeat split; apply Rlt_neq; assumption.
  Qed.

  Theorem normal_total `{lem : ExcludedMiddle} `{ua : Univalence} : is_improper normal 1.
  Proof.
    pose proof sqrt_pi_pos as q0.
    refine (transport (is_improper normal) _ (improper_scal (/ sqrt pi) _ _
              (improper_affine gauss continuity_gauss mu normal_scale _ scale_pos gaussian_integral))).
    cfield_paths. exact (Rlt_neq _ q0).
  Qed.

  Definition normal_density `{lem : ExcludedMiddle} `{ua : Univalence} : Density
    := Build_Density normal (fun x => Rlt_le_incl _ _ (normal_pos x)) normal_total.

  Example normal_density_dens `{lem : ExcludedMiddle} `{ua : Univalence}
      : dens normal_density = normal := idpath.

  (** * 2. Its derivative and tails *)

  Lemma derivable_normal `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
    : derivable_pt_lim normal x (- (2 / (normal_scale * normal_scale)) * ((x - mu) * normal x)).
  Proof.
    pose proof scale_pos as s0. pose proof sqrt_pi_pos as q0.
    pose proof (derivable_affine mu normal_scale x s0) as d.
    refine (transport (derivable_pt_lim normal x) _ (derivable_pt_lim_scal (/ sqrt pi) _ x _
              (derivable_pt_lim_mult _ _ x _ _
                 (derivable_pt_lim_exp_comp _ x _ (derivable_pt_lim_opp _ x _
                    (derivable_pt_lim_mult _ _ x _ _ d d)))
                 (derivable_pt_lim_const (/ normal_scale) x)))).
    unfold normal, gauss. cfield_paths; repeat split; apply Rlt_neq; assumption.
  Qed.

  Lemma continuity_normal `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : continuity_pt normal x.
  Proof. exact (derivable_continuous_pt _ x _ (derivable_normal x)). Qed.

  Lemma normal_tail_vanishes `{lem : ExcludedMiddle} `{ua : Univalence}
    : vanishes (fun x => - (normal_scale * normal_scale / 2) * normal x).
  Proof.
    refine (vanishes_ext _ _ (fun x => _) (vanishes_scal (- (normal_scale * normal_scale / 2)
              * / sqrt pi * / normal_scale) _ (vanishes_affine gauss mu normal_scale scale_pos
                                                 gauss_vanishes))).
    unfold normal. cring_paths.
  Qed.

  Lemma normal_moment_vanishes `{lem : ExcludedMiddle} `{ua : Univalence}
    : vanishes (fun x => - (normal_scale * normal_scale / 2) * ((x - mu) * normal x)).
  Proof.
    pose proof scale_pos as s0.
    refine (vanishes_ext _ _ (fun x => _) (vanishes_scal (- (normal_scale * normal_scale / 2)
              * / sqrt pi) _ (vanishes_affine (fun y => y * gauss y) mu normal_scale scale_pos
                                id_gauss_vanishes))).
    pose proof sqrt_pi_pos as q0. pose proof Rlt_0_2 as p2.
    unfold normal. cfield_paths; repeat split; apply Rlt_neq; assumption.
  Qed.

  (** * 3. Mean and variance *)

  Theorem normal_mean `{lem : ExcludedMiddle} `{ua : Univalence} : is_mean normal_density mu.
  Proof.
    pose proof scale_pos as s0. pose proof Rlt_0_2 as p2.
    assert (d : forall x, derivable_pt_lim (fun y => - (normal_scale * normal_scale / 2) * normal y) x
                            ((x - mu) * normal x)).
    { intro x. refine (transport (derivable_pt_lim _ x) _
                         (derivable_pt_lim_scal _ _ x _ (derivable_normal x))).
      cfield_paths; repeat split; apply Rlt_neq; assumption. }
    assert (c : forall x, continuity_pt (fun y => (y - mu) * normal y) x).
    { intro x. exact (continuity_pt_mult _ _ x (continuity_pt_minus _ _ x (continuity_pt_id x)
                        (continuity_pt_const mu x)) (continuity_normal x)). }
    refine (transport (is_mean normal_density) _ (improper_ext _ _ _ (fun x => _)
              (improper_plus _ _ _ _ (improper_derivative_vanishing _ _ c d normal_tail_vanishes)
                 (improper_scal mu _ _ normal_total)))).
    - cring_paths.
    - change ((x - mu) * normal x + mu * normal x = x * normal x). cring_paths.
  Qed.

  Theorem normal_variance `{lem : ExcludedMiddle} `{ua : Univalence}
      : is_variance normal_density mu (sigma * sigma).
  Proof.
    refine (normal_mean, _).
    pose proof scale_pos as s0. pose proof Rlt_0_2 as p2.
    set (k := normal_scale * normal_scale / 2).
    assert (d : forall x, derivable_pt_lim (fun y => - k * ((y - mu) * normal y)) x
                            ((x - mu) * (x - mu) * normal x + - k * normal x)).
    { intro x. refine (transport (derivable_pt_lim _ x) _ (derivable_pt_lim_scal _ _ x _
                         (derivable_pt_lim_mult _ _ x _ _ (derivable_pt_lim_minus _ _ x _ _
                            (derivable_pt_lim_id x) (derivable_pt_lim_const mu x))
                            (derivable_normal x)))).
      unfold k. cfield_paths; repeat split; apply Rlt_neq; assumption. }
    assert (c : forall x, continuity_pt (fun y => (y - mu) * (y - mu) * normal y + - k * normal y) x).
    { intro x. pose proof (continuity_pt_minus _ _ x (continuity_pt_id x) (continuity_pt_const mu x)) as cl.
      exact (continuity_pt_plus _ _ x (continuity_pt_mult _ _ x (continuity_pt_mult _ _ x cl cl)
               (continuity_normal x)) (continuity_pt_scal _ _ x (continuity_normal x))). }
    refine (transport (is_expectation normal_density _) _ (improper_ext _ _ _ (fun x => _)
              (improper_plus _ _ _ _ (improper_derivative_vanishing _ _ c d normal_moment_vanishes)
                 (improper_scal k _ _ normal_total)))).
    - unfold k, normal_scale. rewrite (Rmult_comm sigma (sqrt 2)).
      assert (e : sqrt 2 * sigma * (sqrt 2 * sigma) = (sqrt 2 * sqrt 2) * (sigma * sigma))
        by cring_paths.
      rewrite e, sqrt2_sq. cfield_paths. exact (Rlt_neq _ p2).
    - change ((x - mu) * (x - mu) * normal x + - k * normal x + k * normal x
              = (x - mu) * (x - mu) * normal x).
      cring_paths.
  Qed.

End Normal.

(** * 4. The standard normal density *)

Section Standard.


  Definition std_normal `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : R := normal 0 1 x.

  Lemma std_normal_pos `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 < std_normal x.
  Proof. exact (normal_pos 0 1 Rlt_0_1 x). Qed.

  Lemma derivable_std_normal `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : derivable_pt_lim std_normal x (- (x * std_normal x)).
  Proof.
    refine (limit_value _ _ _ _ _ (derivable_normal 0 1 Rlt_0_1 x)).
    pose proof sqrt2_sq as s2. unfold normal_scale, std_normal.
    assert (e : 1 * Sqrt.sqrt 2 * (1 * Sqrt.sqrt 2) = 2) by (refine (_ @ s2); cring_paths).
    rewrite e. cfield_paths. apply Rlt_neq; exact Rlt_0_2.
  Qed.

  Lemma std_normal_opp `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : std_normal (- x) = std_normal x.
  Proof.
    unfold std_normal, normal, gauss.
    assert (e : (- x - 0) / normal_scale 1 * ((- x - 0) / normal_scale 1)
                = (x - 0) / normal_scale 1 * ((x - 0) / normal_scale 1)) by cring_paths.
    rewrite e. reflexivity.
  Qed.

  Lemma std_normal_vanishes `{lem : ExcludedMiddle} `{ua : Univalence} : vanishes std_normal.
  Proof.
    pose proof (normal_tail_vanishes 0 1 Rlt_0_1) as v. pose proof sqrt2_sq as s2.
    assert (e : normal_scale 1 * normal_scale 1 / 2 = 1).
    { unfold normal_scale. refine (_ @ ap (fun z => z / 2) s2 @ _);
        [cring_paths | cfield_paths; apply Rlt_neq; exact Rlt_0_2]. }
    refine (vanishes_ext _ _ (fun x => _) (vanishes_scal (- (1)) _ v)).
    cbv beta. rewrite e. unfold std_normal. cring_paths.
  Qed.

  Lemma continuity_std_normal `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : continuity_pt std_normal x.
  Proof. exact (derivable_continuous_pt _ _ _ (derivable_std_normal x)). Qed.

  Example std_normal_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : std_normal x = normal 0 1 x := idpath.

End Standard.

(** [std_normal_pos] takes excluded middle and univalence once [R] is
    the cuts, which its conclusion does not determine, so [auto] would
    drop a [Hint Resolve] of it. *)
#[export] Hint Extern 1 (lt zero (std_normal _)) => simple apply std_normal_pos : positivity.

Example positivity_std_normal `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : std_normal x * std_normal (- x) <> 0.
Proof. positivity. Qed.
