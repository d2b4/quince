(** Nonnegative simple functions on [R] in [Lᵖ] are close to step
    functions. A simple function in [Lᵖ] is the value [srep_rvalue l] of
    a representation [l = Σ cₖ χ_(Aₖ)] with [λ(Aₖ) < ∞] wherever
    [cₖ > 0] ([simple_srep_finite]), since [cₖᵖ χ_(Aₖ) ≤ |s|ᵖ]
    ([srep_finite_of_le]). Each such [Aₖ] is within [δ] of a finite union
    [Eₖ] of open intervals (Measure/IntervalApprox), whose indicator is a
    step function (Measure/StepFunction, LpIndicatorBound), so [Σ cₖ χ_(Eₖ)] is a step
    function within [(Σ cₖ) χ_D] of the representation, for [D] the
    union of the [Aₖ Δ Eₖ], of measure at most [δ] ([srep_step_approx]).

    Original, following the proof of Axler, *Measure, Integration & Real
    Analysis* (Springer GTM 282, 2020; author's PDF dated 12 June 2026),
    3.47 (pp. 97-98).

    Contents:
    1. Simple functions near step functions
    2. Examples

    Layer: Measure.
    Dependencies: ExtendedArith, StepFunction, IntervalApprox,
    ExtendedToReal, SimpleStandard, SimpleIntegral, SimpleFunction,
    LpIntegrable, Integrable, Integral, IndicatorReal, LebesgueBorel,
    Measure, MeasurableExtended, MeasurableReal, Borel, SigmaAlgebra,
    ExtendedIncreasing, ExtendedSeries, ExtendedReal, IntervalLength;
    Analysis Sequences, RealPower; Topology Space, Metric, RealMetric;
    Numbers Linarith; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    AbsTriangle, Dist, MinMax; Hierarchy Operations, Notations, Orders,
    Subsets, Projective, List; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets Projective List.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist
  MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences RealPower.
From Quince.Topology Require Import Space Metric RealMetric.
From Quince.Measure Require Import ExtendedArith IntervalLength ExtendedReal
  ExtendedSeries SigmaAlgebra Borel MeasurableReal Measure LebesgueBorel IndicatorReal
  Integrable Integral LpIntegrable SimpleIntegral SimpleFunction SimpleStandard
  ExtendedIncreasing MeasurableExtended ExtendedToReal IntervalApprox StepFunction LpIndicatorBound.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance open_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. Simple functions near step functions *)

Section Simple.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** The sum of the coefficients of a representation, and the
      finiteness of [λ(Aₖ)] where [cₖ > 0]. *)
  Fixpoint srep_mass (l : srep R) : R
    := match l with
       | nil => 0
       | (c, A) :: l => c.1 + srep_mass l
       end.

  Fixpoint srep_finite (l : srep R) : Type
    := match l with
       | nil => Unit
       | (c, A) :: l => ((0 < c.1 -> lebesgue A <> infty) * srep_finite l)%type
       end.

  Lemma srep_mass_nonneg (l : srep R) : 0 ≤ srep_mass l.
  Proof.
    induction l as [| [c A] l IH]; cbn [srep_mass].
    - exact (Rle_refl 0).
    - exact (Rplus_le_0_compat _ _ c.2 IH).
  Qed.

  (** A representation below [|s|], for [s] in [Lᵖ], has [λ(Aₖ) < ∞]
      wherever [cₖ > 0]. *)
  Lemma srep_finite_of_le (p : R) (hp : 0 < p) (s : R -> R) `{!IsLp lebesgue p s}
    (l : srep R) (ml : srep_measurable l) (b : forall x, srep_rvalue l x ≤ Rabs (s x))
    : srep_finite l.
  Proof.
    induction l as [| [c A] l IH]; cbn [srep_finite].
    - exact tt.
    - destruct ml as [mA ml]. cbn [srep_rvalue] in b. split.
      2: { apply (IH ml). intro x. pose proof (b x).
           pose proof (Rmult_le_pos _ _ c.2 (rind_nonneg A x)). linarith. }
      intros hc.
      pose proof (@lp_integrable _ _ _ _ lebesgue p s _) as i.
      pose proof (measurable_rind A mA).
      pose proof (power_pos c.1 p hc) as pc.
      (** [cᵖ χ_A ≤ |s|ᵖ], so [χ_A] is integrable. *)
      assert (iA : IsIntegrable lebesgue (rind A)).
      { apply (integrable_dominated lebesgue _ (fun x => / power c.1 p * power (Rabs (s x)) p)).
        intro x. rewrite (Rabs_pos_eq _ (rind_nonneg A x)).
        rewrite (Rabs_pos_eq _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ (Rinv_pos _ pc))
                                   (power_nonneg _ _))).
        assert (le : power c.1 p * rind A x ≤ power (Rabs (s x)) p).
        { rewrite <- (power_rind_mult c.1 p c.2 hp A x).
          apply power_le_base. 1: exact (Rlt_le_incl _ _ hp).
          pose proof (b x). pose proof (srep_rvalue_nonneg l x). linarith. }
        pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ pc)) le) as le'.
        refine (transport (fun y => y ≤ _) _ le').
        rewrite Rmult_assoc,
          (Rinv_l_left _ (fun e => Rlt_irrefl 0 (transport (fun y => 0 < y) e pc))).
        exact (Rmult_1_l _). }
      pose proof (@integrable_finite _ _ _ _ lebesgue _ iA) as fA.
      intro e. apply fA.
      rewrite <- e, <- (lintegral_rind lebesgue A mA).
      apply (ap (lintegral lebesgue)), path_forall. intro x.
      exact (ap of_real (Rabs_pos_eq _ (rind_nonneg A x))).
  Qed.

  (** A representation with [λ(Aₖ) < ∞] where [cₖ > 0] is within
      [(Σ cₖ) χ_D] of a step function, for a [D] of measure at most [d]. *)
  Theorem srep_step_approx (l : srep R) (ml : srep_measurable l) (fl : srep_finite l)
    (d : R) (hd : 0 < d)
    : merely {g : list (R * (R * R)) & {D : R -> HProp & (is_measurable D
        * (lebesgue D ≤ of_real d)
        * forall x, Rabs (srep_rvalue l x - step_fun g x) ≤ srep_mass l * rind D x)%type}}.
  Proof.
    revert d hd. induction l as [| [c A] l IH]; intros d hd.
    - refine (tr (nil; (⊥; ((@SigmaAlgebra.measurable_bot R _ _, _), fun x => _)))).
      + rewrite (emeasure_bot (mu := lebesgue)). exact (zero_le _).
      + cbn [srep_rvalue step_fun srep_mass].
        assert (z : (0 : R) - 0 = 0) by ring_paths. assert (z' : 0 * rind ⊥ x = 0) by ring_paths.
        rewrite z, z', Rabs_R0. exact (Rle_refl 0).
    - destruct ml as [mA ml], fl as [fA fl]. cbn [srep_rvalue srep_mass].
      pose (d2 := d / 2). assert (pd2 : 0 < d2) by exact (Rhalf_pos d hd).
      pose proof (IH ml fl d2 pd2) as t. strip_truncations. destruct t as [g [D [[mD lD] bD]]].
      pose proof (srep_mass_nonneg l) as hm.
      destruct (Rle_lt_dec c.1 0) as [c0 | hc].
      + (** A zero coefficient: the same step function. *)
        assert (e : c.1 = 0) by exact (Rle_antisym _ _ c0 c.2).
        refine (tr (g; (D; ((mD, _), fun x => _)))).
        * refine (transitivity lD (of_real_le _ _ _)). exact (Rlt_le_incl _ _ (Rhalf_lt_self d hd)).
        * rewrite e. assert (z : forall y : R, 0 * y = 0) by (intro; ring_paths). rewrite !z.
          assert (z' : forall y : R, 0 + y = y) by (intro; ring_paths). rewrite !z'.
          exact (bD x).
      + (** [A] is within [d/2] of a finite union [E] of open intervals,
            whose indicator is a step function. *)
        pose proof (lebesgue_interval_approx A mA (fA hc) d2 pd2) as t. strip_truncations.
        destruct t as [I [N lAE]].
        destruct (rind_interval_union N I) as [lE eE].
        pose (E := interval_union I N).
        pose (S := (A ⊓ complement E) ⊔ (E ⊓ complement A)).
        assert (mAE : is_measurable (A ⊓ complement E))
          by exact (measurable_diff _ _ mA (measurable_interval_union I N)).
        assert (mEA : is_measurable (E ⊓ complement A))
          by exact (measurable_diff _ _ (measurable_interval_union I N) mA).
        assert (mS : is_measurable S) by exact (SigmaAlgebra.measurable_join _ _ mAE mEA).
        refine (tr (app (step_scale c.1 lE) g;
                    (D ⊔ S; ((SigmaAlgebra.measurable_join _ _ mD mS, _), fun x => _)))).
        * refine (transitivity (emeasure_join_le lebesgue _ _ mD mS) _).
          refine (transitivity (ennreal_plus_le_compat _ _ _ _ lD
                    (transitivity (emeasure_join_le lebesgue _ _ mAE mEA) lAE)) _).
          rewrite <- (of_real_plus _ _ (Rlt_le_incl _ _ pd2) (Rlt_le_incl _ _ pd2)).
          apply of_real_le. unfold d2. linarith.
        * rewrite step_fun_app, step_fun_scale, <- eE.
          assert (e : c.1 * rind A x + srep_rvalue l x - (c.1 * rind E x + step_fun g x)
                      = c.1 * (rind A x - rind E x) + (srep_rvalue l x - step_fun g x))
            by ring_paths.
          rewrite e. refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
          rewrite Rabs_mult, (Rabs_pos_eq _ c.2).
          pose proof (Rmult_le_compat_l _ _ _ c.2 (Rle_trans _ _ _ (rind_sym_diff A E x)
                        (rind_mono S (D ⊔ S) x (fun w => tr (n := -1) (inr w))))) as b1.
          pose proof (Rmult_le_compat_l _ _ _ hm
                        (rind_mono D (D ⊔ S) x (fun w => tr (n := -1) (inl w)))) as b2.
          pose proof (bD x). rewrite Rmult_plus_distr_r. linarith.
  Qed.

  (** A nonnegative simple function in [Lᵖ] is the value of a
      representation with [λ(Aₖ) < ∞] wherever [cₖ > 0]. *)
  Lemma simple_srep_finite (p : R) (hp : 0 < p) (s : R -> R) `{!IsSimple s}
    `{!IsLp lebesgue p s}
    : merely {l : srep R & (srep_measurable l * srep_finite l
                            * forall x, s x = srep_rvalue l x)%type}.
  Proof.
    pose proof (simple_srep s) as t. strip_truncations. destruct t as [l [ml el]].
    assert (e : forall x, s x = srep_rvalue l x).
    { intro x. apply of_real_inj. 1: exact (simple_nonneg x). 1: exact (srep_rvalue_nonneg l x).
      rewrite <- srep_value_real. exact (el x)^. }
    refine (tr (l; ((ml, srep_finite_of_le p hp s l ml _), e))).
    intro x. rewrite <- e. exact (Rle_abs _).
  Qed.

End Simple.

(** * 2. Examples *)

Section Examples.

  Context `{Univalence} `{ExcludedMiddle}.

  Example srep_mass_one (c : nonneg_real) (A : R -> HProp) : srep_mass [(c, A)] = c.1 + 0
    := idpath.

  Example srep_finite_nil : srep_finite nil = Unit := idpath.

End Examples.
