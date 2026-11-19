(** The integral of a top form through a chart with boundary. A top form reads its coefficient on
    the standard basis ([half_top]), and its integral through a chart is taken over the chart's
    interior ([half_chart_integral]): the boundary is a null set, and the reading is continuous on
    the interior, an open set, so measurable there ([measurable_half_top]). On an oriented atlas
    with boundary, a smooth top form supported in the overlap of two charts has one integral
    through both ([half_chart_integral_transition]): between the interiors the transition is a
    [C¹] diffeomorphism, the change of variables brings in [|det J|], the reading brings in
    [det J] ([half_top_transition]), and they agree since [det J] is positive.

    Original, the half-space case of [Differential/ChartIntegral], over [HalfInterior], [HalfForm]
    and [DiffeoIntegral]. Michor, *Topics in Differential Geometry* (2008), author's PDF, 10.3
    (p. 125), the step through [|det d(u_α ∘ v_β⁻¹)|], and 10.7-10.8 (p. 128). Michor states 10.3
    and 10.7 for charts without boundary, and 10.11 (pp. 129-130) integrates through charts with
    boundary without restating them; the integral here, over the chart's interior, is this
    file's reading of that use.

    Contents:
    1. The integral through a chart
    2. The reading under a transition
    3. Two charts

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Abs Inequalities.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import Determinant Dual.
From Quince.Tensor Require Import Multilinear Alternating AlternatingDet.
From Quince.Analysis Require Import FrechetDerivative.
From Quince.Topology Require Import Space.
From Quince.Measure Require Import MeasurableMap Borel IndicatorReal Integrable VecSigma
  LebesgueVec.
From Quince.Differential Require Import Forms C1Diffeo DiffeoIntegral HalfJacobian HalfAtlas
  HalfOrientation HalfHull HalfForm HalfInterior.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section HalfChartIntegral.

  Context `{HasTrChoice 0 nat} {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n.+1) (psi : I -> fvec (R := R) n.+1 -> M)
    (Vc : I -> fvec (R := R) n.+1 -> HProp).

  Local Notation vec := (fvec (R := R) n.+1).
  Local Notation dom := (half_transition_dom Uc psi Vc).
  Local Notation tau := (half_transition_map phi psi).
  Local Notation hform := (half_form (I := I) (n := n) n.+1).
  Local Notation IsHF := (IsHalfForm Uc phi psi Vc).
  Local Notation IsSHF := (IsSmoothHalfForm Vc).

  (** * 1. The integral through a chart *)

  (** Michor's [ω^α]: the coefficient of [dy⁰ ∧ … ∧ dyⁿ]. *)
  Definition half_top (w : hform) (i : I) (y : vec) : R := w i y (fun a => fbasis n.+1 a).

  Definition half_chart_integral `{lem : ExcludedMiddle} `{ua : Univalence} (w : hform) (i : I) : R
    := integral (lebesgue_vec n.+1) (fun y => rind (half_interior (Vc i)) y * half_top w i y).

  Example half_top_at (w : hform) (i : I) (y : vec)
    : half_top w i y = w i y (fun a => fbasis n.+1 a)
    := idpath.

  Example half_chart_integral_at `{lem : ExcludedMiddle} `{ua : Univalence} (w : hform) (i : I)
    : half_chart_integral w i
      = integral (lebesgue_vec n.+1)
          (fun y => rind (half_interior (Vc i)) y * w i y (fun a => fbasis n.+1 a))
    := idpath.

  (** A smooth form's coefficient is a smooth function on the chart's image. *)
  Lemma issmoothhalffun_coefficient `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (w : half_form k) (hs : IsSHF w) (i : I)
    (v : Fin k -> vec) : IsSmoothHalfFun (Vc i) (fun y => w i y v).
  Proof.
    intros y vy. refine (Trunc_functor (-1) _ (hs i y vy)). intros [W [F [[oW wy] [[_ sF] eF]]]].
    exact (W; (fun z => F z v; ((oW, wy), (sF v, fun z wz az => eF z v wz az)))).
  Qed.

  Lemma measurable_half_top `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (w : hform) (hs : IsSHF w) (i : I)
    : IsMeasurableMap (fun y => rind (half_interior (Vc i)) y * half_top w i y).
  Proof.
    exact (measurable_rind_half (Vc i) (hchart_open_cod (IsHalfChart := hatlas_chart i)) _
             (issmoothhalffun_coefficient w hs i _)).
  Qed.

  (** * 2. The reading under a transition *)

  Theorem half_top_transition `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      (w : hform) (hw : IsHF w) (i j : I) (y : vec) (hy : dom i j y)
    (J : matrix (R := R) n.+1 n.+1) (hJ : HasHalfJacobian (dom i j) (tau i j) y J)
    : half_top w i y = det J * half_top w j (tau i j y).
  Proof.
    unfold half_top. rewrite (snd hw i j y hy J hJ).
    assert (vj : Vc j (tau i j y)) by exact (fst (half_transition_maps Uc phi psi Vc i j y hy)).
    destruct (fst hw j (tau i j y) vj) as [mw aw].
    refine (alternating_det (w j (tau i j y)) _ @ _).
    assert (e : det (fun a => matrix_apply J (fbasis n.+1 a)) = det J).
    { refine (_ @ det_transpose J). apply ap.
      apply path_forall; intro a. exact (matrix_apply_fbasis J a). }
    rewrite e. reflexivity.
  Qed.

  (** * 3. Two charts *)

  Lemma half_top_out (w : hform) (O : M -> HProp) (hO : IsHalfSupportedIn psi Vc w O) (i : I)
    (y : vec) (vy : Vc i y) (p : ~ O (psi i y)) : half_top w i y = 0.
  Proof. exact (hO i y vy p _). Qed.

  Context (w : hform) (hw : IsHF w) (i j : I) (hO : IsHalfSupportedIn psi Vc w (Uc i ⊓ Uc j)).

  Local Notation F := (fun y => rind (half_interior (Vc j)) y * half_top w j y).

  (** Over [j], cutting down to the overlap changes nothing. *)
  Local Lemma integrand_j `{lem : ExcludedMiddle} `{ua : Univalence}
    : (fun y => rind (half_interior (Vc j)) y * half_top w j y)
      = fun y => rind (half_interior (dom j i)) y * F y.
  Proof.
    apply path_forall; intro y. cbn.
    destruct (LEM (half_interior (dom j i) y) _) as [d | nd].
    - rewrite (rind_in (half_interior (dom j i)) y d). cring_paths.
    - rewrite (rind_out (half_interior (dom j i)) y nd).
      destruct (LEM (half_interior (Vc j) y) _) as [v | nv].
      + assert (z : half_top w j y = 0).
        { refine (half_top_out w _ hO j y (fst v) _). intros [ui _].
          exact (nd ((fst v, ui), snd v)). }
        rewrite z. cring_paths.
      + rewrite (rind_out (half_interior (Vc j)) y nv). cring_paths.
  Qed.

  Local Lemma top_arith `{ua : Univalence} (a D c : R) (e : a = D * c) : 1 * a = 1 * (1 * c * D).
  Proof. rewrite e. cring_paths. Qed.

  (** Over [i], the reading is the integrand of the change of variables. *)
  Local Lemma integrand_i `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (ho : IsOrientedHalfAtlas Uc phi psi Vc)
    (Dg : vec -> matrix (R := R) n.+1 n.+1)
    (hD : forall x, half_interior (dom i j) x -> HasDerivativeAt (tau i j) x (matrix_apply (Dg x)))
    : (fun x => rind (half_interior (Vc i)) x * half_top w i x)
      = fun x => rind (half_interior (dom i j)) x * (F (tau i j x) * Rabs (det (Dg x))).
  Proof.
    apply path_forall; intro x. cbn.
    destruct (LEM (half_interior (dom i j) x) _) as [d | nd].
    - pose proof (hashalfjacobian_of_deriv (dom i j) (tau i j) x (Dg x) (hD x d)) as hJ.
      rewrite (rind_in (half_interior (dom i j)) x d),
        (rind_in (half_interior (Vc i)) x (fst (fst d), snd d)).
      pose proof (half_transition_interior Uc phi psi Vc i j x d) as t.
      rewrite (rind_in (half_interior (Vc j)) _ (fst (fst t), snd t)).
      rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (ho i j x (fst d) (Dg x) hJ))).
      exact (top_arith _ _ _ (half_top_transition w hw i j x (fst d) (Dg x) hJ)).
    - rewrite (rind_out (half_interior (dom i j)) x nd).
      destruct (LEM (half_interior (Vc i) x) _) as [v | nv].
      + assert (z : half_top w i x = 0).
        { refine (half_top_out w _ hO i x (fst v) _). intros [_ uj].
          exact (nd ((fst v, uj), snd v)). }
        rewrite z. cring_paths.
      + rewrite (rind_out (half_interior (Vc i)) x nv). cring_paths.
  Qed.

  Theorem half_chart_integral_transition `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (hs : IsSHF w) (ho : IsOrientedHalfAtlas Uc phi psi Vc)
    : half_chart_integral w i = half_chart_integral w j.
  Proof.
    refine (Trunc_rec _ (half_transition_diffeo Uc phi psi Vc i j)).
    intros [Dg [Dh hd]].
    unfold half_chart_integral.
    rewrite (integrand_i ho Dg (fun x hx => diffeo_deriv_g x hx)), integrand_j.
    exact (integral_diffeo (half_interior (dom i j)) (half_interior (dom j i)) Dg Dh
             (tau i j) (tau j i) F (IsMeasurableMap0 := measurable_half_top w hs j))^.
  Qed.

End HalfChartIntegral.
