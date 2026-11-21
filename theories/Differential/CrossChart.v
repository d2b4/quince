(** The change of variables through two atlases. For a diffeomorphism [F : M → N] with inverse
    [G], the reading [τᵢⱼ = φ'ⱼ ∘ F ∘ ψᵢ] and [τ'ⱼᵢ = φᵢ ∘ G ∘ ψ'ⱼ] are inverse, each with its
    [read_jacobian], and form a C¹ diffeomorphism ([isc1diffeoon_cross]). The reading of a top form
    pulled back along [F] changes by the determinant ([chart_top_pullback]). So, when [F] preserves
    orientation ([IsOrientationPreserving]), a form supported in the overlap has one integral
    through a chart of each ([chart_integral_pullback]). [F] the identity is the
    step between two atlases of one manifold, in the lemma of Michor's 10.3.

    Original, over [Differential/TransitionDiffeo]'s proof, [FormChart] and [DiffeoIntegral].
    Michor, *Topics in Differential Geometry* (2008), author's PDF, 10.3 (p. 125).

    Contents:
    1. The two readings are inverse
    2. A C¹ diffeomorphism
    3. The reading of a top form
    4. One value through two charts

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Abs.
From Quince.Algebra Require Import Module FreeModule MatrixRing.
From Quince.LinearAlgebra Require Import Determinant Dual.
From Quince.Topology Require Import Space.
From Quince.Analysis Require Import FrechetDerivative ContinuityVec OpenSubsets.
From Quince.Tensor Require Import Multilinear Alternating AlternatingDet.
From Quince.Measure Require Import Borel MeasurableReal IndicatorReal
  Integrable VecSigma LebesgueVec.
From Quince.Differential Require Import CkOn CkOnCompose Forms Pullback ModelChart Atlas
  SmoothMap
  ChartJacobian ManifoldForm ManifoldFormPullback FormChart SmoothForm Orientation
  C1Diffeo DiffeoIntegral ChartIntegral.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The two readings are inverse *)

Section Inverse.

  Context {M N : Type} `{Open M} `{Open N} {n : nat} {I J : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) n)
    (psi' : J -> fvec (R := R) n -> N) (Vc' : J -> fvec (R := R) n -> HProp) (F : M -> N)
    (G : N -> M) (hGF : forall p, G (F p) = p).

  Lemma cross_back `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (i : I) (j : J) (y : fvec (R := R) n) (hy : read_dom psi Vc Uc' F i j y)
    : G (psi' j (read_map psi phi' F i j y)) = psi i y.
  Proof.
    unfold read_map. rewrite (modelchart_left (IsModelChart := atlas_chart j) _ (snd hy)). exact (hGF _).
  Qed.

  Lemma cross_map_inv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (i : I) (j : J) (y : fvec (R := R) n) (hy : read_dom psi Vc Uc' F i j y)
    : read_map psi' phi G j i (read_map psi phi' F i j y) = y.
  Proof.
    unfold read_map at 1. rewrite (cross_back i j y hy).
    exact (modelchart_right (IsModelChart := atlas_chart i) y (fst hy)).
  Qed.

  Lemma cross_dom_swap `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (i : I) (j : J) (y : fvec (R := R) n) (hy : read_dom psi Vc Uc' F i j y)
    : read_dom psi' Vc' Uc G j i (read_map psi phi' F i j y).
  Proof.
    refine (read_map_into psi Vc Uc' phi' psi' Vc' F i j y hy, _).
    change (Uc i (G (psi' j (read_map psi phi' F i j y)))).
    rewrite (cross_back i j y hy). exact (modelchart_maps_from (IsModelChart := atlas_chart i) y (fst hy)).
  Qed.

End Inverse.

(** * 2. A C¹ diffeomorphism *)

Section Derivative.

  Context {M N : Type} `{Open M} `{Open N} {n : nat} {I J : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) n)
    (psi' : J -> fvec (R := R) n -> N) (Vc' : J -> fvec (R := R) n -> HProp) (F : M -> N).

  Local Notation dom := (read_dom psi Vc Uc' F).
  Local Notation jac hF := (read_jacobian Uc phi psi Vc Uc' phi' psi' Vc' F hF).

  Lemma continuous_read_jacobian `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F)
      (i : I) (j : J) (y : fvec (R := R) n) (hy : dom i j y) (l : Fin n)
    : continuous_at_vec (fun z => (jac hF) i j z l) y.
  Proof.
    apply continuous_at_vec_of_coords; intro k.
    exact (isckon_continuous _ (read_dom_open Uc phi psi Vc Uc' phi' psi' Vc' F hF i j) 0 _
             (issmoothon_isckon _ _
                (issmoothon_read_jacobian Uc phi psi Vc Uc' phi' psi' Vc' F hF i j l k) 1) y hy).
  Qed.

  Lemma hasderivative_read_map `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F) (i : I) (j : J) (y : fvec (R := R) n) (hy : dom i j y)
    : HasDerivativeAt (read_map psi phi' F i j) y (matrix_apply ((jac hF) i j y)).
  Proof.
    exact (deriv_of_partials_on (dom i j) (read_dom_open Uc phi psi Vc Uc' phi' psi' Vc' F hF i j)
             (read_map psi phi' F i j) ((jac hF) i j)
             (fun z hz l k => read_jacobian_spec Uc phi psi Vc Uc' phi' psi' Vc' F hF i j z hz l k)
             (continuous_read_jacobian hF i j) y hy).
  Qed.

  (** [F] preserves orientation, read in the charts of the two atlases. *)
  Definition IsOrientationPreserving `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F) : Type
    := forall i j y, dom i j y -> 0 < det ((jac hF) i j y).

End Derivative.

(** On an oriented atlas, the identity preserves orientation. *)
Example isorientationpreserving_idmap `{lem : ExcludedMiddle} `{ua : Univalence}
    {M : Type} `{Open M} {n : nat}
  {I : Type} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n)
  (psi : I -> fvec (R := R) n -> M) (Vc : I -> fvec (R := R) n -> HProp)
  `{A : !IsSmoothAtlas Uc phi psi Vc} (ho : IsOrientedAtlas Uc phi psi Vc)
  : IsOrientationPreserving Uc phi psi Vc Uc phi psi Vc idmap (issmoothmap_idmap Uc phi psi Vc)
  := ho.

Section Cross.

  Context `{HasTrChoice 0 nat} {M N : Type} `{Open M} `{Open N} {n : nat} {I J : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) n)
    (psi' : J -> fvec (R := R) n -> N) (Vc' : J -> fvec (R := R) n -> HProp) (F : M -> N)
    (G : N -> M) (hGF : forall p, G (F p) = p) (hFG : forall q, F (G q) = q).

  Local Notation dom := (read_dom psi Vc Uc' F).
  Local Notation dom' := (read_dom psi' Vc' Uc G).
  Local Notation tau := (read_map psi phi' F).
  Local Notation tau' := (read_map psi' phi G).
  Local Notation jac hF := (read_jacobian Uc phi psi Vc Uc' phi' psi' Vc' F hF).
  Local Notation jac' hG := (read_jacobian Uc' phi' psi' Vc' Uc phi psi Vc G hG).
  Local Notation pb hF := (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF).

  Global Instance isc1diffeoon_cross `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F) (hG : IsSmoothMap psi' Vc' Uc phi G) (i : I) (j : J)
    : IsC1DiffeoOn (dom i j) (dom' j i) (tau i j) (tau' j i) ((jac hF) i j) ((jac' hG) j i).
  Proof.
    snapply Build_IsC1DiffeoOn.
    - exact (read_dom_open Uc phi psi Vc Uc' phi' psi' Vc' F hF i j).
    - exact (read_dom_open Uc' phi' psi' Vc' Uc phi psi Vc G hG j i).
    - exact (cross_dom_swap Uc phi psi Vc Uc' phi' psi' Vc' F G hGF i j).
    - exact (cross_dom_swap Uc' phi' psi' Vc' Uc phi psi Vc G F hFG j i).
    - exact (cross_map_inv Uc phi psi Vc Uc' phi' psi' Vc' F G hGF i j).
    - exact (cross_map_inv Uc' phi' psi' Vc' Uc phi psi Vc G F hFG j i).
    - exact (hasderivative_read_map Uc phi psi Vc Uc' phi' psi' Vc' F hF i j).
    - exact (hasderivative_read_map Uc' phi' psi' Vc' Uc phi psi Vc G hG j i).
    - exact (continuous_read_jacobian Uc phi psi Vc Uc' phi' psi' Vc' F hF i j).
    - exact (continuous_read_jacobian Uc' phi' psi' Vc' Uc phi psi Vc G hG j i).
  Qed.

  (** * 3. The reading of a top form *)

  Theorem chart_top_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F)
      (w : manifold_form psi' Vc' n) (hw : IsManifoldForm psi' Vc' w)
    (i : I) (j : J) (y : fvec (R := R) n) (hy : dom i j y)
    : chart_top Uc phi psi Vc ((pb hF) w) i y
      = det ((jac hF) i j y) * chart_top Uc' phi' psi' Vc' w j (tau i j y).
  Proof.
    unfold chart_top.
    rewrite (chart_form_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF w i j y hy).
    unfold pullback.
    pose proof (read_map_into psi Vc Uc' phi' psi' Vc' F i j y hy) as hj.
    destruct (isformon_chart_form Uc' phi' psi' Vc' w hw j (tau i j y) hj) as [mw aw].
    refine (alternating_det (chart_form Uc' phi' psi' Vc' w j (tau i j y)) _ @ _).
    assert (e : det (fun a => matrix_apply ((jac hF) i j y) (fbasis n a)) = det ((jac hF) i j y)).
    { refine (_ @ det_transpose ((jac hF) i j y)). apply ap.
      apply path_forall; intro a. exact (matrix_apply_fbasis ((jac hF) i j y) a). }
    rewrite e. reflexivity.
  Qed.

  (** * 4. One value through two charts *)

  Local Lemma cross_arith `{ua : Univalence} (a D c : R) (e : a = D * c) : 1 * a = 1 * (1 * c * D).
  Proof. rewrite e. cring_paths. Qed.

  (** Michor's step through [|det d(u_α ∘ v_β⁻¹)|], between two atlases: [w] is supported where
      both charts reach. *)
  Theorem chart_integral_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F) (hG : IsSmoothMap psi' Vc' Uc phi G)
      (w : manifold_form psi' Vc' n) (hw : IsManifoldForm psi' Vc' w)
    (hs : IsSmoothForm Uc' phi' psi' Vc' w)
    (ho : IsOrientationPreserving Uc phi psi Vc Uc' phi' psi' Vc' F hF) (i : I) (j : J)
    (hO : IsSupportedIn psi' Vc' w (preimage G (Uc i) ⊓ Uc' j))
    : chart_integral Uc phi psi Vc ((pb hF) w) i = chart_integral Uc' phi' psi' Vc' w j.
  Proof.
    pose (f := fun y => rind (Vc' j) y * chart_top Uc' phi' psi' Vc' w j y).
    assert (ej : (fun y => rind (Vc' j) y * chart_top Uc' phi' psi' Vc' w j y)
                 = fun y => rind (dom' j i) y * f y).
    { apply path_forall; intro y. unfold f.
      destruct (LEM (dom' j i y) _) as [d | nd].
      - rewrite (rind_in (dom' j i) y d). cring_paths.
      - rewrite (rind_out (dom' j i) y nd).
        destruct (LEM (Vc' j y) _) as [v | nv].
        + rewrite (chart_top_out Uc' phi' psi' Vc' w _ hO j y
                     (fun ou => nd (v, fst ou))). cring_paths.
        + rewrite (rind_out (Vc' j) y nv). cring_paths. }
    assert (sp : IsSupportedIn psi Vc ((pb hF) w) (fun p => Uc' j (F p))).
    { intros p np v. exact (hO (F p) (fun ou => np (snd ou)) _). }
    assert (ei : (fun x => rind (Vc i) x * chart_top Uc phi psi Vc ((pb hF) w) i x)
                 = fun x => rind (dom i j) x * (f (tau i j x) * Rabs (det ((jac hF) i j x)))).
    { apply path_forall; intro x. unfold f.
      destruct (LEM (dom i j x) _) as [d | nd].
      - rewrite (rind_in (dom i j) x d), (rind_in (Vc i) x (fst d)).
        rewrite (rind_in (Vc' j) _ (read_map_into psi Vc Uc' phi' psi' Vc' F i j x d)).
        rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (ho i j x d))).
        exact (cross_arith _ _ _ (chart_top_pullback hF w hw i j x d)).
      - rewrite (rind_out (dom i j) x nd).
        destruct (LEM (Vc i x) _) as [v | nv].
        + rewrite (chart_top_out Uc phi psi Vc ((pb hF) w) _ sp i x (fun u => nd (v, u))). cring_paths.
        + rewrite (rind_out (Vc i) x nv). cring_paths. }
    unfold chart_integral. rewrite ei, ej.
    exact (integral_diffeo (dom i j) (dom' j i) ((jac hF) i j) ((jac' hG) j i) (tau i j) (tau' j i) f
             (IsMeasurableMap0 := measurable_chart_top Uc' phi' psi' Vc' w hs j))^.
  Qed.

End Cross.
