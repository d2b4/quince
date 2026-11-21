(** The derivative behind the Gaussian integral, under
    [ExcludedMiddle]. Let [G t = ∫₀ᵗ exp (- x²)] and
    [B t = ∫₀¹ exp (- t² (1 + x²)) / (1 + x²)]. The [t]-derivative of
    the integrand of [B] is [- 2 t exp (- t² (1 + x²))], jointly
    continuous, so by Leibniz's rule
    [B' t = ∫₀¹ - 2 t exp (- t² (1 + x²))]; splitting the exponential
    and substituting [x ↦ t x], this is [- 2 exp (- t²) G t]. Since
    [G' t = exp (- t²)], the function [G² + B] has derivative zero
    everywhere.

    Original; K. Conrad, "The Gaussian integral" (the author's note,
    PDF of 2024-11-23), section 3, "Third proof", p. 2, for the proof by
    differentiation under the integral sign.

    Contents:
    1. The integrands
    2. Their derivatives and continuity
    3. The two functions
    4. The derivative of [G² + B]

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Continuity Derivatives Exp ExpDerivative Integral
  IntegralLinear IntegralContinuous Primitive IntegrationRules ParamContinuity ParamDerivative
  JointContinuity Pi.
Local Open Scope hierarchy_scope.

(** * 1. The integrands *)

Definition gauss `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : R := exp (- (x * x)).

Definition gauss_param `{lem : ExcludedMiddle} `{ua : Univalence}
  (t x : R) : R := exp (- (t * t * (1 + x * x))) * atan_density x.

Definition gauss_dt `{lem : ExcludedMiddle} `{ua : Univalence}
  (t x : R) : R := - (2 * t) * exp (- (t * t * (1 + x * x))).

Example gauss_0 `{lem : ExcludedMiddle} `{ua : Univalence} : gauss 0 = exp (- (0 * 0)) := idpath.

Example gauss_param_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (t x : R)
  : gauss_param t x = exp (- (t * t * (1 + x * x))) * / (1 + x * x) := idpath.

Example gauss_dt_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
  (t x : R) : gauss_dt t x = - (2 * t) * exp (- (t * t * (1 + x * x)))
  := idpath.

(** * 2. Their derivatives and continuity *)

Lemma derivable_gauss_param `{lem : ExcludedMiddle} `{ua : Univalence} (t x : R)
  : derivable_pt_lim (fun s => gauss_param s x) t (gauss_dt t x).
Proof.
  pose proof (derivable_pt_lim_mult (fun s => s * s) (fun _ => 1 + x * x) t _ _
                (derivable_pt_lim_mult _ _ t _ _ (derivable_pt_lim_id t) (derivable_pt_lim_id t))
                (derivable_pt_lim_const _ t)) as d1.
  pose proof (derivable_pt_lim_exp_comp _ t _ (derivable_pt_lim_opp _ t _ d1)) as d2.
  pose proof (derivable_pt_lim_mult _ (fun _ => atan_density x) t _ _ d2
                (derivable_pt_lim_const _ t)) as d3.
  refine (transport (derivable_pt_lim _ t) _ d3).
  unfold gauss_dt, atan_density. pose proof (one_plus_sqr_pos x) as p.
  cfield_paths. exact (Rlt_neq _ p).
Qed.

Lemma continuity_sqr_affine `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : R) (x0 : R) : continuity_pt (fun x => - (k * (1 + x * x))) x0.
Proof.
  exact (continuity_pt_opp _ x0 (continuity_pt_scal k _ x0 (continuity_pt_plus _ _ x0
           (continuity_pt_const 1 x0)
           (continuity_pt_mult _ _ x0 (continuity_pt_id x0) (continuity_pt_id x0))))).
Qed.

Lemma continuity_gauss `{lem : ExcludedMiddle} `{ua : Univalence} (x0 : R) : continuity_pt gauss x0.
Proof.
  exact (continuity_pt_comp (fun x => - (x * x)) exp x0
           (continuity_pt_opp _ x0 (continuity_pt_mult _ _ x0 (continuity_pt_id x0)
                                      (continuity_pt_id x0)))
           (continuity_exp _)).
Qed.

Lemma continuity_gauss_param `{lem : ExcludedMiddle} `{ua : Univalence}
  (t x0 : R) : continuity_pt (gauss_param t) x0.
Proof.
  exact (continuity_pt_mult _ _ x0 (continuity_pt_comp _ exp x0 (continuity_sqr_affine (t * t) x0)
                                      (continuity_exp _))
           (continuity_atan_density x0)).
Qed.

Lemma continuity_gauss_dt `{lem : ExcludedMiddle} `{ua : Univalence}
  (t x0 : R) : continuity_pt (gauss_dt t) x0.
Proof.
  exact (continuity_pt_mult _ _ x0 (continuity_pt_const _ x0)
           (continuity_pt_comp _ exp x0 (continuity_sqr_affine (t * t) x0) (continuity_exp _))).
Qed.

Lemma cont2_gauss_dt `{lem : ExcludedMiddle} `{ua : Univalence}
  (t0 x0 : R) : cont2_at gauss_dt t0 x0.
Proof.
  refine (cont2_mult (fun t _ => - (2 * t)) (fun t x => exp (- (t * t * (1 + x * x)))) t0 x0 _ _).
  - exact (cont2_opp (fun t _ => 2 * t) t0 x0 (cont2_scal 2 (fun t _ => t) t0 x0 (cont2_fst t0 x0))).
  - refine (cont2_comp exp (fun t x => - (t * t * (1 + x * x))) t0 x0 _ (continuity_exp _)).
    refine (cont2_opp (fun t x => t * t * (1 + x * x)) t0 x0 _).
    refine (cont2_mult (fun t _ => t * t) (fun _ x => 1 + x * x) t0 x0 _ _).
    + exact (cont2_mult (fun t _ => t) (fun t _ => t) t0 x0 (cont2_fst t0 x0) (cont2_fst t0 x0)).
    + exact (cont2_plus (fun _ _ => 1) (fun _ x => x * x) t0 x0 (cont2_const 1 t0 x0)
               (cont2_mult (fun _ x => x) (fun _ x => x) t0 x0 (cont2_snd t0 x0) (cont2_snd t0 x0))).
Qed.

Lemma gauss_dt_split `{lem : ExcludedMiddle} `{ua : Univalence}
  (t x : R) : gauss_dt t x = - (2 * gauss t) * (gauss (t * x) * t).
Proof.
  unfold gauss_dt, gauss.
  assert (e : exp (- (t * t * (1 + x * x))) = exp (- (t * t)) * exp (- ((t * x) * (t * x)))).
  { refine (ap exp _ @ exp_plus _ _). cring_paths. }
  rewrite e. cring_paths.
Qed.

(** * 3. The two functions *)

Section Gaussian.

  Definition gauss_param_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : R) : Riemann_integrable (gauss_param t) 0 1
    := continuity_implies_RiemannInt _ 0 1 (Rlt_le_incl _ _ Rlt_0_1)
         (fun x _ _ => continuity_gauss_param t x).

  Definition gauss_dt_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : R) : Riemann_integrable (gauss_dt t) 0 1
    := continuity_implies_RiemannInt _ 0 1 (Rlt_le_incl _ _ Rlt_0_1)
         (fun x _ _ => continuity_gauss_dt t x).

  Definition gauss_G `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : R) : R := primitive gauss continuity_gauss 0 t.

  Definition gauss_B `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : R) : R := RiemannInt (gauss_param t) 0 1 (gauss_param_integrable t).

  Example gauss_G_0 `{lem : ExcludedMiddle} `{ua : Univalence}
    : gauss_G 0 = 0 := primitive_a gauss continuity_gauss 0.

  Example gauss_B_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (t : R)
    : gauss_B t = RiemannInt (gauss_param t) 0 1 (gauss_param_integrable t) := idpath.

  Lemma RiemannInt_gauss_dt `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : R) (pg : Riemann_integrable (gauss_dt t) 0 1)
    : RiemannInt (gauss_dt t) 0 1 pg = - (2 * gauss t) * gauss_G t.
  Proof.
    pose (q := continuity_implies_RiemannInt (fun x => gauss (t * x) * t) 0 1
                 (Rlt_le_incl _ _ Rlt_0_1)
                 (fun x _ _ => continuity_pt_mult _ _ x
                    (continuity_pt_comp _ gauss x (continuity_pt_scal t _ x (continuity_pt_id x))
                       (continuity_gauss _))
                    (continuity_pt_const t x))).
    pose (q' := Riemann_integrable_scal (- (2 * gauss t)) _ 0 1 q).
    rewrite (RiemannInt_ext (gauss_dt t) _ 0 1 pg q' (gauss_dt_split t)).
    rewrite (RiemannInt_scal _ _ 0 1 q q'). apply ap.
    assert (dphi : forall s, derivable_pt_lim (fun x => t * x) s t).
    { intro s. exact (transport (derivable_pt_lim _ s) (Rmult_1_r t)
                        (derivable_pt_lim_scal t (fun x => x) s 1 (derivable_pt_lim_id s))). }
    refine (RiemannInt_substitution gauss continuity_gauss (fun x => t * x) (fun _ => t) 0 _
              (fun s _ _ => dphi s) q @ _).
    unfold gauss_G. refine (ap011 (primitive gauss continuity_gauss) _ (Rmult_1_r t)). cring_paths.
  Qed.

  (** * 4. The derivative of [G² + B] *)

  Lemma derivable_gauss_B `{lem : ExcludedMiddle} `{ua : Univalence} (t0 : R)
    : derivable_pt_lim gauss_B t0 (RiemannInt (gauss_dt t0) 0 1 (gauss_dt_integrable t0)).
  Proof.
    exact (param_derivative gauss_param gauss_dt 0 1 t0 1 (Rlt_le_incl _ _ Rlt_0_1) Rlt_0_1
             (fun x t _ _ _ => derivable_gauss_param t x) (fun x _ _ => cont2_gauss_dt t0 x)
             gauss_param_integrable (gauss_dt_integrable t0)).
  Qed.

  Definition gauss_sum `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : R) : R := gauss_G t * gauss_G t + gauss_B t.

  Example gauss_sum_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : R) : gauss_sum t = gauss_G t * gauss_G t + gauss_B t := idpath.

  Theorem derivable_gauss_sum `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : R) : derivable_pt_lim gauss_sum t 0.
  Proof.
    pose proof (derivable_pt_lim_primitive gauss continuity_gauss 0 t) as dG.
    pose proof (derivable_pt_lim_plus _ _ t _ _ (derivable_pt_lim_mult _ _ t _ _ dG dG)
                  (derivable_gauss_B t)) as d.
    refine (transport (derivable_pt_lim _ t) _ d).
    rewrite RiemannInt_gauss_dt. unfold gauss_G. cring_paths.
  Qed.

End Gaussian.
