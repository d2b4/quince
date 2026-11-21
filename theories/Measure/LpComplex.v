(** [Lᵖ] of complex-valued functions. A function [g : X -> C] is in
    [Lᵖ (μ)] when its real and imaginary parts are in real [Lᵖ (μ)]
    ([IsCLp]), the shape of [ComplexIntegral.IsCIntegrable], and its
    [p]-norm is [‖g‖ₚ = (∫ |g|ᵖ dμ)^(1/p)] with [|g|] the modulus
    ([clp_norm]). For [0 < p], [|g|ᵖ ≤ 2ᵖ (|Re g|ᵖ + |Im g|ᵖ)] makes
    [|g|ᵖ] integrable ([clp_integrable]), and conversely measurable
    parts with [|g|ᵖ] integrable give [IsCLp] ([isclp_of_integrable]),
    since [|Re g|, |Im g| ≤ |g|]. So each part's norm is at most [‖g‖ₚ]
    ([lp_norm_re_le], [lp_norm_im_le]), and [‖g‖ₚ < ε] once both parts'
    norms are below [δ = (ε/2) (1/2)^(1/p)] ([clp_norm_lt_of_parts]).
    Sums, scalars and real functions are in [Measure/LpComplexOps].
    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026),
    Definitions 7.1 and 7.3 and the remark between them (p. 194), read
    on the rendered page, for [F = C] and [0 < p < ∞]. Differences:
    Axler's [ℒᵖ(μ)] asks for [g] measurable and [‖g‖ₚ < ∞]; here the
    parts are asked to be in [Lᵖ], which [isclp_of_integrable] shows
    the same for [0 < p]; [p = ∞] is not treated.
    Contents:
    1. Complex [Lᵖ] functions
    2. The norm
    3. Examples
    Layer: Measure.
    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Analysis Require Import RealPower Complex ComplexModulus.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  Integrable IntegralLinear LpIntegrable LpIndicatorBound ComplexIntegral.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section ComplexLp.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal).

  (** * 1. Complex [Lᵖ] functions *)

  Class IsCLp `{lem : ExcludedMiddle} `{ua : Univalence} (p : R) (g : X -> C) : Type := {
    clp_re :: IsLp mu p (fun x => Re (g x)) ;
    clp_im :: IsLp mu p (fun x => Im (g x)) }.

  Global Instance ishprop_isclp `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (g : X -> C) : IsHProp (IsCLp p g).
  Proof. exact (istrunc_equiv_istrunc _ (ltac:(issig) : _ <~> IsCLp p g)). Qed.

  Global Instance clp_measurable_cmod `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (g : X -> C) `{!IsCLp p g}
    : IsMeasurableMap (fun x => Cmod (g x)).
  Proof. exact (measurable_Cmod_of_parts g). Qed.

  Lemma measurable_cmod_power `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (hp : 0 < p) (g : X -> C)
    `{!IsMeasurableMap (fun x => Cmod (g x))}
    : IsMeasurableMap (fun x => power (Cmod (g x)) p).
  Proof.
    refine (transport IsMeasurableMap (path_forall _ _ _)
              (measurable_power p hp (fun x => Cmod (g x)))).
    intros x. cbn. rewrite (Rabs_pos_eq _ (Cmod_nonneg _)). reflexivity.
  Qed.

  (** [|g|ᵖ ≤ 2ᵖ (|Re g|ᵖ + |Im g|ᵖ)]. *)
  Lemma power_cmod_le_parts `{lem : ExcludedMiddle} `{ua : Univalence} (p : R) (hp : 0 < p) (z : C)
    : power (Cmod z) p ≤ power 2 p * (power (Rabs (Re z)) p + power (Rabs (Im z)) p).
  Proof.
    refine (Rle_trans _ _ _ (power_le_base _ _ p (Rlt_le_incl _ _ hp) (Cmod_le_parts z)) _).
    exact (power_plus_le _ _ p (Rabs_pos _) (Rabs_pos _) hp).
  Qed.

  Lemma power_re_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (hp : 0 < p) (z : C) : power (Rabs (Re z)) p ≤ power (Cmod z) p.
  Proof. exact (power_le_base _ _ p (Rlt_le_incl _ _ hp) (Rabs_Re_le z)). Qed.

  Lemma power_im_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (hp : 0 < p) (z : C) : power (Rabs (Im z)) p ≤ power (Cmod z) p.
  Proof. exact (power_le_base _ _ p (Rlt_le_incl _ _ hp) (Rabs_Im_le z)). Qed.

  Lemma clp_integrable `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (p : R) (hp : 0 < p) (g : X -> C) `{!IsCLp p g}
    : IsIntegrable mu (fun x => power (Cmod (g x)) p).
  Proof.
    pose proof (measurable_cmod_power p hp g).
    pose proof (integrable_plus mu (fun x => power (Rabs (Re (g x))) p)
                  (fun x => power (Rabs (Im (g x))) p)) as s.
    pose proof (integrable_scal mu (power 2 p) _ (IsIntegrable0 := s)) as t.
    refine (integrable_dominated mu _ _ _ (IsIntegrable0 := t)). intros x.
    rewrite (Rabs_pos_eq _ (power_nonneg _ _)).
    refine (Rle_trans _ _ _ (power_cmod_le_parts p hp (g x)) (Rle_abs _)).
  Qed.

  Lemma isclp_of_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (hp : 0 < p) (g : X -> C)
    `{mr : !IsMeasurableMap (fun x => Re (g x))} `{mi : !IsMeasurableMap (fun x => Im (g x))}
    `{!IsIntegrable mu (fun x => power (Cmod (g x)) p)}
    : IsCLp p g.
  Proof.
    pose proof (measurable_Cmod_of_parts g).
    split; split; [exact _ | | exact _ |].
    - pose proof (measurable_power p hp (fun x => Re (g x))).
      refine (integrable_dominated mu _ (fun x => power (Cmod (g x)) p) _). intros x.
      rewrite !(Rabs_pos_eq _ (power_nonneg _ _)). exact (power_re_le p hp (g x)).
    - pose proof (measurable_power p hp (fun x => Im (g x))).
      refine (integrable_dominated mu _ (fun x => power (Cmod (g x)) p) _). intros x.
      rewrite !(Rabs_pos_eq _ (power_nonneg _ _)). exact (power_im_le p hp (g x)).
  Qed.

  (** * 2. The norm *)

  Definition clp_integral `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (g : X -> C) : R := integral mu (fun x => power (Cmod (g x)) p).

  Definition clp_norm `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (g : X -> C) : R := power (clp_integral p g) (/ p).

  Lemma clp_integral_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (p : R) (g : X -> C) : 0 ≤ clp_integral p g.
  Proof. exact (integral_nonneg mu _ (fun x => power_nonneg _ _)). Qed.

  Lemma clp_norm_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (g : X -> C) : 0 ≤ clp_norm p g.
  Proof. exact (power_nonneg _ _). Qed.

  Lemma clp_norm_power `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (p : R) (hp : 0 < p) (g : X -> C)
    : power (clp_norm p g) p = clp_integral p g.
  Proof. exact (power_cancel_inv _ p (clp_integral_nonneg p g) hp). Qed.

  Lemma lp_integral_re_le `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (p : R) (hp : 0 < p) (g : X -> C) `{!IsCLp p g}
    : lp_integral mu p (fun x => Re (g x)) ≤ clp_integral p g.
  Proof.
    pose proof (clp_integrable p hp g).
    exact (integral_mono mu _ _ (fun x => power_re_le p hp (g x))).
  Qed.

  Lemma lp_integral_im_le `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (p : R) (hp : 0 < p) (g : X -> C) `{!IsCLp p g}
    : lp_integral mu p (fun x => Im (g x)) ≤ clp_integral p g.
  Proof.
    pose proof (clp_integrable p hp g).
    exact (integral_mono mu _ _ (fun x => power_im_le p hp (g x))).
  Qed.

  Lemma lp_norm_re_le `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (p : R) (hp : 0 < p) (g : X -> C) `{!IsCLp p g}
    : lp_norm mu p (fun x => Re (g x)) ≤ clp_norm p g.
  Proof.
    refine (power_le_base _ _ _ _ (lp_integral_re_le p hp g)).
    exact (Rlt_le_incl _ _ (Rinv_pos _ hp)).
  Qed.

  Lemma lp_norm_im_le `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (p : R) (hp : 0 < p) (g : X -> C) `{!IsCLp p g}
    : lp_norm mu p (fun x => Im (g x)) ≤ clp_norm p g.
  Proof.
    refine (power_le_base _ _ _ _ (lp_integral_im_le p hp g)).
    exact (Rlt_le_incl _ _ (Rinv_pos _ hp)).
  Qed.

  Lemma clp_integral_le_parts `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu}
    (p : R) (hp : 0 < p) (g : X -> C) `{!IsCLp p g}
    : clp_integral p g
      ≤ power 2 p * (lp_integral mu p (fun x => Re (g x)) + lp_integral mu p (fun x => Im (g x))).
  Proof.
    pose proof (clp_integrable p hp g).
    pose proof (integrable_plus mu (fun x => power (Rabs (Re (g x))) p)
                  (fun x => power (Rabs (Im (g x))) p)) as s.
    pose proof (integrable_scal mu (power 2 p) _ (IsIntegrable0 := s)).
    unfold lp_integral. rewrite <- (integral_plus mu _ _), <- (integral_scal mu _ _).
    exact (integral_mono mu _ _ (fun x => power_cmod_le_parts p hp (g x))).
  Qed.

  (** The [δ] of [clp_norm_lt_of_parts]: [2ᵖ (δᵖ + δᵖ) = εᵖ]. *)
  Definition clp_parts_radius `{lem : ExcludedMiddle} `{ua : Univalence}
    (p eps : R) : R := eps / 2 * power (/ 2) (/ p).

  Lemma clp_parts_radius_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    (p eps : R) (he : 0 < eps) : 0 < clp_parts_radius p eps.
  Proof.
    unfold clp_parts_radius.
    apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [exact he |] | apply power_pos];
      exact (Rinv_pos _ Rlt_0_2).
  Qed.

  Lemma clp_parts_radius_power `{lem : ExcludedMiddle} `{ua : Univalence}
    (p eps : R) (hp : 0 < p) (he : 0 < eps)
    : power 2 p * (power (clp_parts_radius p eps) p + power (clp_parts_radius p eps) p)
      = power eps p.
  Proof.
    assert (h2 : 0 < (2 : R)) by exact Rlt_0_2.
    pose proof (Rinv_pos _ h2) as hi2.
    unfold clp_parts_radius.
    rewrite (power_mult_distr (eps / 2) _ p), (power_cancel_inv (/ 2) p (Rlt_le_incl _ _ hi2) hp).
    2: exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ he hi2)).
    2: exact (power_nonneg _ _).
    rewrite (power_mult_distr eps (/ 2) p (Rlt_le_incl _ _ he) (Rlt_le_incl _ _ hi2)).
    rewrite (power_inv_base 2 p h2).
    pose proof (power_pos 2 p h2) as hq.
    cfield_paths. exact (Rlt_neq _ hq, Rlt_neq _ h2).
  Qed.

  Theorem clp_norm_lt_of_parts `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu}
    (p : R) (hp : 0 < p) (eps : R) (he : 0 < eps) (g : X -> C)
    `{!IsCLp p g}
    (hr : lp_norm mu p (fun x => Re (g x)) < clp_parts_radius p eps)
    (hi : lp_norm mu p (fun x => Im (g x)) < clp_parts_radius p eps)
    : clp_norm p g < eps.
  Proof.
    set (d := clp_parts_radius p eps) in *.
    assert (ar : lp_integral mu p (fun x => Re (g x)) < power d p).
    { rewrite <- (lp_norm_power mu p hp). exact (power_lt_base _ _ p (lp_norm_nonneg _ _ _) hr hp). }
    assert (ai : lp_integral mu p (fun x => Im (g x)) < power d p).
    { rewrite <- (lp_norm_power mu p hp). exact (power_lt_base _ _ p (lp_norm_nonneg _ _ _) hi hp). }
    assert (b : clp_integral p g < power eps p).
    { rewrite <- (clp_parts_radius_power p eps hp he).
      refine (Rle_lt_trans _ _ _ (clp_integral_le_parts p hp g) _).
      apply Rmult_lt_compat_l; [apply power_pos; exact Rlt_0_2 |].
      exact (Rplus_lt_compat _ _ _ _ ar ai). }
    refine (power_lt_base_inv _ _ p (clp_norm_nonneg p g) hp _).
    rewrite (clp_norm_power p hp g). exact b.
  Qed.

End ComplexLp.

(** * 3. Examples *)

Section Examples.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal).

  Example isclp_zero_two `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    : IsCLp mu 2 (fun _ => 0).
  Proof. split; exact (islp_zero mu 2). Qed.

  Example clp_integral_at `{lem : ExcludedMiddle} `{ua : Univalence} (p : R) (g : X -> C)
    : clp_integral mu p g = integral mu (fun x => power (Cmod (g x)) p) := idpath.

  Example clp_norm_at `{lem : ExcludedMiddle} `{ua : Univalence} (p : R) (g : X -> C)
    : clp_norm mu p g = power (integral mu (fun x => power (Cmod (g x)) p)) (/ p) := idpath.

  Example clp_parts_radius_at `{lem : ExcludedMiddle} `{ua : Univalence} (p eps : R)
    : clp_parts_radius p eps = eps / 2 * power (/ 2) (/ p) := idpath.

End Examples.
