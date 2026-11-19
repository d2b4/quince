(** A form on a manifold read in a chart. In chart [i], a form [w] on [M]
    is the form on [Vcᵢ] that takes [(v_a)] at [y] to [w] at [ψᵢ y] on the
    tangent vectors with components [v_a] ([chart_form], [0] off [Vcᵢ]);
    it is alternating and multilinear on [Vcᵢ] ([isformon_chart_form]).
    The reading of a pullback is the pullback, in the sense of
    Differential/Pullback, of the reading along the map read in charts,
    with its Jacobian ([chart_form_pullback]). For the identity map this is
    the transformation law between the readings of one form in two charts
    ([chart_form_transition]), which Sjamaar states as
    [αⱼ = (ψᵢ⁻¹ ∘ ψⱼ)* αᵢ]. The differential reads as the partials
    ([chart_form_differential]). The readings determine the form
    ([mform_chart_read], [mform_path_chart]), where tangent vectors are
    read through [tangent_space_chart].

    Original, over [Differential/ManifoldFormPullback], [ChartJacobian] and
    [Pullback]. Sjamaar, *Manifolds and Differential Forms*, revised edition
    (2017), p. 99, the local representative and Definition 7.16; Michor,
    *Topics in Differential Geometry* (2008), author's PDF, 1.11 (p. 8).

    Contents:
    1. The reading of a form
    2. A form on the chart's image
    3. The pullback and the transformation law
    4. The readings determine the form

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Update Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Topology Require Import Space FilterLimit.
From Quince.Tensor Require Import Multilinear Alternating.
From Quince.Differential Require Import Chart Atlas SmoothMap Tangent ChartDerivation
  TangentBasis ChartJacobian ManifoldForm ManifoldFormPullback Forms Pullback.

Local Open Scope hierarchy_scope.

Section FormChart.

  #[local] Existing Instances plus_tangent scalar_tangent.

  (** * 1. The reading of a form *)

  Definition chart_form `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k) (i : I) : form n k
    := fun y v => match LEM (Vc i y) _ with
       | inl hy => w (psi i y) (fun a => chart_vector Uc phi psi Vc i (psi i y)
                                           (chart_maps_from (IsChart := atlas_chart i) y hy) (v a))
       | inr _ => 0
       end.

  Lemma chart_form_on `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k) (i : I) (y : fvec (R := R) n)
    (hy : Vc i y) (v : Fin k -> fvec (R := R) n)
    : chart_form Uc phi psi Vc w i y v
      = w (psi i y) (fun a => chart_vector Uc phi psi Vc i (psi i y)
                                (chart_maps_from (IsChart := atlas_chart i) y hy) (v a)).
  Proof.
    unfold chart_form. destruct (LEM (Vc i y) _) as [hy' | ny]; [|destruct (ny hy)].
    rewrite (path_ishprop hy' hy). reflexivity.
  Qed.

  Example chart_form_off `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k) (i : I) (y : fvec (R := R) n)
    (ny : ~ Vc i y) (v : Fin k -> fvec (R := R) n) : chart_form Uc phi psi Vc w i y v = 0.
  Proof.
    unfold chart_form. destruct (LEM (Vc i y) _) as [hy | _]; [destruct (ny hy) | reflexivity].
  Qed.

  (** At the point of [p], the reading is [w] at [p] on the chart's vectors. *)
  Lemma chart_form_point `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k) (i : I) (p : M) (u : Uc i p)
    (v : Fin k -> fvec (R := R) n)
    : chart_form Uc phi psi Vc w i (phi i p) v = w p (fun a => chart_vector Uc phi psi Vc i p u (v a)).
  Proof.
    rewrite (chart_form_on Uc phi psi Vc w i (phi i p) (chart_maps_to (IsChart := atlas_chart i) p u) v).
    generalize (chart_maps_from (IsChart := atlas_chart i) (phi i p)
                  (chart_maps_to (IsChart := atlas_chart i) p u)).
    generalize (chart_left (IsChart := atlas_chart i) p u).
    generalize (psi i (phi i p)). intros q e. destruct e. intro u'.
    rewrite (path_ishprop u' u). reflexivity.
  Qed.

  (** [df = Σⱼ ∂ⱼf duʲ]: the components of [df] are the partials. Michor does
      not write this expansion (see [Differential/Cotangent]). *)
  Theorem chart_form_differential `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f : smooth_function psi Vc) (i : I) (p : M) (u : Uc i p)
    (v : Fin 1 -> fvec (R := R) n)
    : chart_form Uc phi psi Vc (mform_differential psi Vc f) i (phi i p) v
      = sum_fin n (fun j => v fin_zero j
          * chart_partial Uc phi psi Vc f i (phi i p)
              (chart_maps_to (IsChart := atlas_chart i) p u) j).
  Proof. exact (chart_form_point Uc phi psi Vc _ i p u v). Qed.

  (** * 2. A form on the chart's image *)

  Theorem isformon_chart_form `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k) (hw : IsManifoldForm psi Vc w)
    (i : I) : IsFormOn (Vc i) (chart_form Uc phi psi Vc w i).
  Proof.
    intros y hy.
    set (u := chart_maps_from (IsChart := atlas_chart i) y hy).
    set (cv := chart_vector Uc phi psi Vc i (psi i y) u).
    destruct (hw (psi i y)) as [mw aw].
    assert (e : chart_form Uc phi psi Vc w i y = fun v => w (psi i y) (fun a => cv (v a))).
    { apply path_forall; intro v. exact (chart_form_on Uc phi psi Vc w i y hy v). }
    rewrite e. clear e. split.
    - constructor.
      + intros v a x z. rewrite !update_after.
        change (cv (x + z)) with (chart_vector Uc phi psi Vc i (psi i y) u (x + z)).
        rewrite chart_vector_plus.
        exact (multilinear_plus (f := w (psi i y)) _ a _ _).
      + intros v a r x. rewrite !update_after.
        change (cv (scalar r x)) with (chart_vector Uc phi psi Vc i (psi i y) u (fun j => r * x j)).
        rewrite chart_vector_scale.
        exact (multilinear_scalar (f := w (psi i y)) _ a r _).
    - intros v a b q ev.
      exact (alternating_eq (w (psi i y)) (fun c => cv (v c)) a b q (ap cv ev)).
  Qed.

End FormChart.

(** * 3. The pullback and the transformation law *)

Section Pullback.

  (** On the domain of the reading, the reading of [F* w] is the pullback
      of the reading of [w] along [τ = φ'ⱼ ∘ F ∘ ψᵢ] with its Jacobian. *)
  Theorem chart_form_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      {M N : Type} `{H : Open M} `{H0 : Open N} {n m : nat} {I J : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F) {k : nat} (w : manifold_form psi' Vc' k) (i : I) (j : J)
    (y : fvec (R := R) n) (hy : read_dom psi Vc Uc' F i j y) (v : Fin k -> fvec (R := R) n)
    : chart_form Uc phi psi Vc (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF w) i y v
      = pullback (read_map psi phi' F i j)
          (read_jacobian Uc phi psi Vc Uc' phi' psi' Vc' F hF i j)
          (chart_form Uc' phi' psi' Vc' w j) y v.
  Proof.
    destruct hy as [hy hu].
    set (u := chart_maps_from (IsChart := atlas_chart i) y hy).
    rewrite (chart_form_on Uc phi psi Vc _ i y hy v).
    unfold pullback, read_map.
    rewrite (chart_form_point Uc' phi' psi' Vc' w j (F (psi i y)) hu).
    refine (ap (w (F (psi i y))) (path_forall _ _ _)). intro a.
    refine (tangent_map_chart_vector Uc phi psi Vc Uc' phi' psi' Vc' F hF i j (psi i y) u hu (v a) @ _).
    rewrite (chart_right (IsChart := atlas_chart i) y hy). reflexivity.
  Qed.

End Pullback.

Section Transition.

  (** The readings of one form in charts [i] and [j] on their overlap:
      [wᵢ = τ* wⱼ] for the transition [τ = φⱼ ∘ ψᵢ]. *)
  Theorem chart_form_transition `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (hid : IsSmoothMap psi Vc Uc phi idmap) {k : nat} (w : manifold_form psi Vc k) (i j : I)
    (y : fvec (R := R) n) (hy : read_dom psi Vc Uc idmap i j y) (v : Fin k -> fvec (R := R) n)
    : chart_form Uc phi psi Vc w i y v
      = pullback (read_map psi phi idmap i j)
          (read_jacobian Uc phi psi Vc Uc phi psi Vc idmap hid i j)
          (chart_form Uc phi psi Vc w j) y v.
  Proof.
    refine (_ @ chart_form_pullback Uc phi psi Vc Uc phi psi Vc idmap hid w i j y hy v).
    rewrite !(chart_form_on Uc phi psi Vc _ i y (fst hy) v).
    exact (mform_pullback_idmap Uc phi psi Vc hid w (psi i y) _)^.
  Qed.

End Transition.

(** * 4. The readings determine the form *)

Section Determined.

  (** [w] at [p] is its reading on the components of the vectors. *)
  Theorem mform_chart_read `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k) (i : I) (p : M) (u : Uc i p)
    (X : Fin k -> tangent_space psi Vc p)
    : w p X
      = chart_form Uc phi psi Vc w i (phi i p)
          (fun a => tangent_space_chart Uc phi psi Vc i p u (X a)).
  Proof.
    rewrite (chart_form_point Uc phi psi Vc w i p u).
    refine (ap (w p) (path_forall _ _ _)). intro a.
    exact (eisretr (chart_vector Uc phi psi Vc i p u) (X a))^.
  Qed.

  (** Two forms with the same readings on the charts' images are equal. *)
  Theorem mform_path_chart `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (a b : manifold_form psi Vc k)
    (h : forall i y, Vc i y -> forall v,
        chart_form Uc phi psi Vc a i y v = chart_form Uc phi psi Vc b i y v)
    (p : M) (X : Fin k -> tangent_space psi Vc p) : a p X = b p X.
  Proof.
    pose proof (atlas_cover p) as hi. strip_truncations. destruct hi as [i u].
    rewrite (mform_chart_read Uc phi psi Vc a i p u), (mform_chart_read Uc phi psi Vc b i p u).
    exact (h i _ (chart_maps_to (IsChart := atlas_chart i) p u) _).
  Qed.

End Determined.
