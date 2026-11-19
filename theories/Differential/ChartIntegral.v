(** The integral of a top form through a chart. Michor's [∫_{u_α(U_α)} ω^α dy¹ ∧ … ∧ dyᵐ]
    reads the form on the standard basis ([chart_top]) and integrates over the
    chart's image ([chart_integral]). On an oriented atlas a smooth top form
    supported in the overlap of two charts ([IsSupportedIn]) has one integral
    through both ([chart_integral_transition]), and is integrable through one
    exactly when through the other ([chart_integrable_transition]): the change of
    variables brings in [|det J|], the reading of the form brings in [det J]
    ([chart_form_top_transition]), and they agree since [det J] is positive.
    Measurability is that of a function continuous on an open set and cut off
    by its indicator ([measurable_rind_continuous_on]).

    Original, over [Differential/DiffeoIntegral], [TransitionDiffeo] and
    [Orientation]. Michor, *Topics in Differential Geometry* (2008), author's PDF,
    10.3 (p. 125), the step through [|det d(u_α ∘ v_β⁻¹)|], and 10.7 (p. 128), the
    oriented integral. The sum over a partition of unity is the next row.

    Contents:
    1. Measurability on an open set
    2. The integral through a chart
    3. Two charts

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space.
From Quince.LinearAlgebra Require Import DotProduct Determinant.
From Quince.Analysis Require Import FrechetDerivative ContinuityVec OpenVec.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal IndicatorReal
  Integrable VecSigma VecGrid LebesgueVec.
From Quince.Differential Require Import CkOn CkOnCompose Chart Atlas ManifoldForm
  FormChart SmoothForm TransitionJacobian Orientation C1Diffeo DetMeasurable DiffeoIntegral
  TransitionDiffeo.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Measurability on an open set *)

Section MeasurableOn.

  Context {n : nat} (W : fvec (R := R) n -> HProp)
    (oW : IsOpenVec W) (f : fvec (R := R) n -> R)
    (hf : forall x, W x -> continuous_at_vec (fun z (_ : Fin 1) => f z) x).

  (** [{x ∈ W | t < f x}] is open. *)
  Lemma isopenvec_gt_on `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : IsOpenVec (W ⊓ fun x => Build_HProp (t < f x)).
  Proof.
    intros x [w l]. change (t < f x) in l.
    pose (s := f x - t).
    assert (ps : 0 < s) by (unfold s; linarith).
    pose proof (oW x w) as b.
    pose proof (hf x w (s * s) (Rmult_lt_0_compat _ _ ps ps)) as c.
    strip_truncations. destruct b as [r [pr hr]], c as [d [pd hd]].
    apply tr; exists (Rmin r d); split; [exact (Rmin_pos _ _ pr pd) |].
    intros k hk. split.
    - exact (hr k (Rlt_le_trans _ _ _ hk (Rmin_l r d))).
    - pose proof (hd k (Rlt_le_trans _ _ _ hk (Rmin_r r d))) as q.
      change (dot (fun _ : Fin 1 => f (x + k) - f x) (fun _ => f (x + k) - f x) < s * s) in q.
      rewrite dot_fin1 in q.
      pose proof (snd (Rabs_def2 _ _ (abs_lt_of_sqr_lt _ _ ps q))) as a.
      change (t < f (x + k)). unfold s in a. linarith.
  Qed.

  Lemma measurable_rind_continuous_on `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasurableMap (fun x => rind W x * f x).
  Proof.
    apply measurable_real_of_gt. intros t.
    pose proof (measurable_vec_isopen _ (isopenvec_gt_on t)) as mS.
    pose proof (measurable_vec_isopen W oW) as mW.
    destruct (Rle_lt_dec 0 t) as [l | l].
    - refine (measurable_ext _ _ _ _ mS).
      + intros x [w q]. change (t < f x) in q.
        change (t < rind W x * f x). rewrite (rind_in W x w).
        assert (e : 1 * f x = f x) by cring_paths. rewrite e. exact q.
      + intros x q. change (t < rind W x * f x) in q.
        destruct (LEM (W x) _) as [w | nw].
        * split; [exact w |]. change (t < f x). rewrite (rind_in W x w) in q.
          assert (e : 1 * f x = f x) by cring_paths. rewrite e in q. exact q.
        * rewrite (rind_out W x nw) in q.
          assert (e : 0 * f x = 0) by cring_paths. rewrite e in q.
          apply Empty_rec. linarith.
    - refine (measurable_ext _ _ _ _ (measurable_join _ _ (measurable_compl W mW) mS)).
      + intros x h. strip_truncations. change (t < rind W x * f x). destruct h as [nw | [w q]].
        * rewrite (rind_out W x nw).
          assert (e : 0 * f x = 0) by cring_paths. rewrite e. exact l.
        * change (t < f x) in q. rewrite (rind_in W x w).
          assert (e : 1 * f x = f x) by cring_paths. rewrite e. exact q.
      + intros x q. change (t < rind W x * f x) in q.
        destruct (LEM (W x) _) as [w | nw].
        * apply tr, inr. split; [exact w |]. change (t < f x). rewrite (rind_in W x w) in q.
          assert (e : 1 * f x = f x) by cring_paths. rewrite e in q. exact q.
        * apply tr, inl. exact nw.
  Qed.

End MeasurableOn.

Section ChartIntegral.

  Context `{HasTrChoice 0 nat} {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp).

  Local Notation dom := (transition_dom Uc psi Vc).
  Local Notation tau := (transition_map phi psi).
  Local Notation jac := (transition_jacobian Uc phi psi Vc).

  (** * 2. The integral through a chart *)

  (** Michor's [ω^α]: the coefficient of [dy¹ ∧ … ∧ dyᵐ]. *)
  Definition chart_top `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (w : manifold_form psi Vc n) (i : I) (y : fvec (R := R) n) : R
    := chart_form Uc phi psi Vc w i y (fun a => fbasis n a).

  Definition chart_integral `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (w : manifold_form psi Vc n) (i : I) : R
    := integral (lebesgue_vec n) (fun y => rind (Vc i) y * chart_top w i y).

  (** [w] vanishes off [O]. *)
  Definition IsSupportedIn `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (w : manifold_form psi Vc k) (O : M -> HProp) : Type
    := forall p, ~ O p -> forall v, w p v = 0.

  Example chart_integral_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (w : manifold_form psi Vc n) (i : I)
    : chart_integral w i
      = integral (lebesgue_vec n)
          (fun y => rind (Vc i) y * chart_form Uc phi psi Vc w i y (fun a => fbasis n a))
    := idpath.

  Example issupportedin_zero `{lem : ExcludedMiddle} `{ua : Univalence} {k : nat} (O : M -> HProp)
    : IsSupportedIn (k := k) (fun _ _ => 0 : R) O
    := fun _ _ _ => idpath.

  Lemma chart_top_out `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (w : manifold_form psi Vc n) (O : M -> HProp) (hO : IsSupportedIn w O)
    (i : I) (y : fvec (R := R) n) (p : ~ O (psi i y)) : chart_top w i y = 0.
  Proof.
    unfold chart_top, chart_form. destruct (LEM (Vc i y) _) as [hy | _].
    - exact (hO _ p _).
    - reflexivity.
  Qed.

  Lemma measurable_chart_top `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (w : manifold_form psi Vc n)
    (hs : IsSmoothForm Uc phi psi Vc w) (i : I)
    : IsMeasurableMap (fun y => rind (Vc i) y * chart_top w i y).
  Proof.
    refine (measurable_rind_continuous_on (Vc i) (atlas_open_cod Uc phi psi Vc i) _ _).
    exact (isckon_continuous _ (atlas_open_cod Uc phi psi Vc i) 0 _
             (issmoothon_isckon _ _ (hs i _) 1)).
  Qed.

  (** * 3. Two charts *)

  Context (i j : I).

  Local Lemma chart_top_off_i `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (w : manifold_form psi Vc n)
      (hO : IsSupportedIn w (Uc i ⊓ Uc j)) (y : fvec (R := R) n) (hy : Vc j y) (p : ~ dom j i y)
    : chart_top w j y = 0.
  Proof.
    refine (chart_top_out w _ hO j y _).
    intros [ui _]. exact (p (hy, ui)).
  Qed.

  Local Lemma chart_top_off_j `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (w : manifold_form psi Vc n)
      (hO : IsSupportedIn w (Uc i ⊓ Uc j)) (y : fvec (R := R) n) (hy : Vc i y) (p : ~ dom i j y)
    : chart_top w i y = 0.
  Proof.
    refine (chart_top_out w _ hO i y _).
    intros [_ uj]. exact (p (hy, uj)).
  Qed.

  Local Notation F w := (fun y => rind (Vc j) y * chart_top w j y).

  (** Over [j], cutting down to the overlap changes nothing. *)
  Local Lemma integrand_j `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (w : manifold_form psi Vc n)
      (hO : IsSupportedIn w (Uc i ⊓ Uc j))
    : (fun y => rind (Vc j) y * chart_top w j y) = fun y => rind (dom j i) y * (F w) y.
  Proof.
    apply path_forall; intro y. cbn.
    destruct (LEM (dom j i y) _) as [d | nd].
    - rewrite (rind_in (dom j i) y d). cring_paths.
    - rewrite (rind_out (dom j i) y nd).
      destruct (LEM (Vc j y) _) as [v | nv].
      + rewrite (chart_top_off_i w hO y v nd). cring_paths.
      + rewrite (rind_out (Vc j) y nv). cring_paths.
  Qed.

  Local Lemma top_arith `{ua : Univalence} (a D c : R) (e : a = D * c) : 1 * a = 1 * (1 * c * D).
  Proof. rewrite e. cring_paths. Qed.

  (** Over [i], the reading is the integrand of the change of variables, for any
      positive [D] relating the two readings. *)
  Local Lemma integrand_i `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (w : manifold_form psi Vc n)
      (hO : IsSupportedIn w (Uc i ⊓ Uc j)) (D : fvec (R := R) n -> R)
    (hD : forall x, dom i j x -> chart_top w i x = D x * chart_top w j (tau i j x))
    (pD : forall x, dom i j x -> 0 < D x)
    : (fun x => rind (Vc i) x * chart_top w i x)
      = fun x => rind (dom i j) x * ((F w) (tau i j x) * Rabs (D x)).
  Proof.
    apply path_forall; intro x. cbn.
    destruct (LEM (dom i j x) _) as [d | nd].
    - rewrite (rind_in (dom i j) x d), (rind_in (Vc i) x (fst d)).
      rewrite (rind_in (Vc j) _ (fst (transition_dom_swap Uc phi psi Vc i j x d))).
      rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (pD x d))).
      exact (top_arith _ _ _ (hD x d)).
    - rewrite (rind_out (dom i j) x nd).
      destruct (LEM (Vc i x) _) as [v | nv].
      + rewrite (chart_top_off_j w hO x v nd). cring_paths.
      + rewrite (rind_out (Vc i) x nv). cring_paths.
  Qed.

  Local Lemma integrand_i_det `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (w : manifold_form psi Vc n)
      (hw : IsManifoldForm psi Vc w) (hO : IsSupportedIn w (Uc i ⊓ Uc j))
      (ho : IsOrientedAtlas Uc phi psi Vc)
    : (fun x => rind (Vc i) x * chart_top w i x)
      = fun x => rind (dom i j) x * ((F w) (tau i j x) * Rabs (det (jac i j x))).
  Proof.
    exact (integrand_i w hO _ (fun x d => chart_form_top_transition Uc phi psi Vc w hw i j x d)
             (fun x d => ho i j x d)).
  Qed.

  (** Michor's step through [|det d(u_α ∘ v_β⁻¹)|], with the sign of an oriented atlas. *)
  Theorem chart_integral_transition `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (w : manifold_form psi Vc n)
      (hw : IsManifoldForm psi Vc w) (hO : IsSupportedIn w (Uc i ⊓ Uc j))
      (ho : IsOrientedAtlas Uc phi psi Vc)
    (hs : IsSmoothForm Uc phi psi Vc w)
    : chart_integral w i = chart_integral w j.
  Proof.
    unfold chart_integral.
    rewrite (integrand_i_det w hw hO ho), (integrand_j w hO).
    exact (integral_diffeo (dom i j) (dom j i) (jac i j) (jac j i) (tau i j) (tau j i) (F w)
             (IsMeasurableMap0 := measurable_chart_top w hs j))^.
  Qed.

  Theorem chart_integrable_transition `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (w : manifold_form psi Vc n)
      (hw : IsManifoldForm psi Vc w) (hO : IsSupportedIn w (Uc i ⊓ Uc j))
      (ho : IsOrientedAtlas Uc phi psi Vc)
    (hs : IsSmoothForm Uc phi psi Vc w)
    : IsIntegrable (lebesgue_vec n) (F w)
      <-> IsIntegrable (lebesgue_vec n) (fun x => rind (Vc i) x * chart_top w i x).
  Proof.
    split.
    - intro h. rewrite (integrand_i_det w hw hO ho). rewrite (integrand_j w hO) in h.
      exact (integrable_diffeo (dom i j) (dom j i) (jac i j) (jac j i) (tau i j) (tau j i) (F w)
               (IsMeasurableMap0 := measurable_chart_top w hs j)).
    - intro h. rewrite (integrand_i_det w hw hO ho) in h. rewrite (integrand_j w hO).
      exact (integrable_of_diffeo (dom i j) (dom j i) (jac i j) (jac j i) (tau i j) (tau j i) (F w)
               (IsMeasurableMap0 := measurable_chart_top w hs j)).
  Qed.

End ChartIntegral.
