(** The exterior derivative of a form on a manifold. [d w] at [p], on tangent
    vectors, is [d] of the reading of [w] in a chart at [p], on the vectors'
    components ([mform_d]); the chart is under a truncation, and the value does
    not depend on it ([mform_d_read_chart]). In each chart [d w] reads as [d] of
    the reading ([chart_form_mform_d]). It is a smooth form
    ([ismanifoldform_mform_d], [issmoothform_mform_d]), with Michor's
    [d ∘ d = 0] ([mform_d_mform_d]) and [f* ∘ d = d ∘ f*] ([mform_d_pullback]);
    on a function it is the differential ([mform_d_function]).

    Original, over [Differential/ChartExtDeriv] and [FormChart]. Sjamaar,
    *Manifolds and Differential Forms*, revised edition (2017), section 7.1
    (p. 92); Michor, *Topics in Differential Geometry* (2008), author's PDF,
    9.8 (pp. 120-121) and 9.9 (3), (4) (p. 121).

    Contents:
    1. The derivative at a point
    2. The reading in a chart
    3. A smooth form
    4. [d ∘ d = 0]
    5. Functions
    6. Naturality

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List FinSets Operations Notations Update Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module FreeModule MatrixRing.
From Quince.Topology Require Import Space FilterLimit.
From Quince.Tensor Require Import Multilinear Alternating.
From Quince.Differential Require Import SmoothLocal Forms FormPartials Pullback ExtDeriv
  ModelChart Atlas SmoothMap Tangent ChartDerivation TangentMap TangentBasis ChartJacobian
  ManifoldForm
  ManifoldFormPullback FormChart SmoothForm ChartExtDeriv.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section ManifoldExtDeriv.

  #[local] Existing Instances plus_tangent scalar_tangent.

  (** * 1. The derivative at a point *)

  (** [d] of the reading in chart [i], on the components of the vectors. *)
  Definition mform_d_read `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k)
    (hs : IsSmoothForm Uc phi psi Vc w) (i : I) (p : M) (u : Uc i p)
    (X : Fin k.+1 -> tangent_space psi Vc p) : R
    := chart_ext_deriv Uc phi psi Vc w hs i (phi i p)
         (fun a => tangent_space_chart Uc phi psi Vc i p u (X a)).

  Example mform_d_read_chart_vector `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k)
    (hs : IsSmoothForm Uc phi psi Vc w) (i : I) (p : M) (u : Uc i p)
    (X : Fin k.+1 -> tangent_space psi Vc p)
    : mform_d_read Uc phi psi Vc w hs i p u X
      = ext_deriv (fun j => chart_partials Uc phi psi Vc w hs i [j]) (phi i p)
          (fun a => tangent_space_chart Uc phi psi Vc i p u (X a))
    := idpath.

  (** The components in chart [j] are the Jacobian of the transition on the
      components in chart [i]. *)
  Lemma tangent_space_chart_transition `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (hid : IsSmoothMap psi Vc Uc phi idmap) (i j : I) (p : M)
    (u : Uc i p) (u' : Uc j p) (X : tangent_space psi Vc p)
    : tangent_space_chart Uc phi psi Vc j p u' X
      = matrix_apply (read_jacobian Uc phi psi Vc Uc phi psi Vc idmap hid i j (phi i p))
          (tangent_space_chart Uc phi psi Vc i p u X).
  Proof.
    set (c := tangent_space_chart Uc phi psi Vc i p u X).
    assert (e : X = chart_vector Uc phi psi Vc i p u c).
    { exact (eisretr (chart_vector Uc phi psi Vc i p u) X)^. }
    refine (ap (tangent_space_chart Uc phi psi Vc j p u') e @ _).
    refine (ap (tangent_space_chart Uc phi psi Vc j p u')
              (tangent_map_idmap Uc phi psi Vc hid p _)^ @ _).
    refine (ap (tangent_space_chart Uc phi psi Vc j p u')
              (tangent_map_chart_vector Uc phi psi Vc Uc phi psi Vc idmap hid i j p u u' c) @ _).
    exact (eissect (chart_vector Uc phi psi Vc j p u') _).
  Qed.

  (** The value does not depend on the chart. *)
  Theorem mform_d_read_chart `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k)
    (hw : IsManifoldForm psi Vc w) (hs : IsSmoothForm Uc phi psi Vc w) (i j : I) (p : M)
    (u : Uc i p) (u' : Uc j p) (X : Fin k.+1 -> tangent_space psi Vc p)
    : mform_d_read Uc phi psi Vc w hs i p u X = (mform_d_read Uc phi psi Vc) w hs j p u' X.
  Proof.
    set (hid := issmoothmap_idmap Uc phi psi Vc).
    unfold mform_d_read.
    rewrite (chart_ext_deriv_transition Uc phi psi Vc hid w hw hs i j (phi i p)
               (read_dom_point Uc phi psi Vc Uc idmap i j p u u')).
    unfold pullback, read_map.
    rewrite (modelchart_left (IsModelChart := atlas_chart i) p u).
    refine (ap (chart_ext_deriv Uc phi psi Vc w hs j (phi j p)) (path_forall _ _ _)). intro a.
    exact (tangent_space_chart_transition Uc phi psi Vc hid i j p u u' (X a))^.
  Qed.

  (** The value, as the one number that every chart at [p] gives. *)
  Definition DValue `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k) (hs : IsSmoothForm Uc phi psi Vc w)
    (p : M) (X : Fin k.+1 -> tangent_space psi Vc p) : Type
    := {r : R & forall (i : I) (u : Uc i p), r = (mform_d_read Uc phi psi Vc) w hs i p u X}.

  Global Instance ishprop_dvalue `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k)
    (hs : IsSmoothForm Uc phi psi Vc w) (p : M) (X : Fin k.+1 -> tangent_space psi Vc p)
    : IsHProp (DValue Uc phi psi Vc w hs p X).
  Proof.
    apply hprop_allpath. intros [r hr] [r' hr'].
    apply path_sigma_hprop. cbn.
    pose proof (atlas_cover p) as c. strip_truncations. destruct c as [i u].
    exact (hr i u @ (hr' i u)^).
  Qed.

  Definition mform_d_value `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k) (hw : IsManifoldForm psi Vc w)
    (hs : IsSmoothForm Uc phi psi Vc w) (p : M) (X : Fin k.+1 -> tangent_space psi Vc p)
    : DValue Uc phi psi Vc w hs p X
    := Trunc_rec (fun c : {i : I & Uc i p} =>
         (mform_d_read Uc phi psi Vc w hs c.1 p c.2 X;
          fun i u => (mform_d_read_chart Uc phi psi Vc) w hw hs c.1 i p c.2 u X)) (atlas_cover p).

  (** Michor's and Sjamaar's [d : Ωᵏ(M) → Ωᵏ⁺¹(M)]. *)
  Definition mform_d `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k) (hw : IsManifoldForm psi Vc w)
    (hs : IsSmoothForm Uc phi psi Vc w) : manifold_form psi Vc k.+1
    := fun p X => (mform_d_value Uc phi psi Vc w hw hs p X).1.

  Example mform_d_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k) (hw : IsManifoldForm psi Vc w)
    (hs : IsSmoothForm Uc phi psi Vc w) (p : M) (X : Fin k.+1 -> tangent_space psi Vc p)
    : mform_d Uc phi psi Vc w hw hs p X = (mform_d_value Uc phi psi Vc w hw hs p X).1
    := idpath.

  Lemma mform_d_chart `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k) (hw : IsManifoldForm psi Vc w)
    (hs : IsSmoothForm Uc phi psi Vc w) (i : I) (p : M) (u : Uc i p)
    (X : Fin k.+1 -> tangent_space psi Vc p)
    : mform_d Uc phi psi Vc w hw hs p X = (mform_d_read Uc phi psi Vc) w hs i p u X.
  Proof. exact ((mform_d_value Uc phi psi Vc w hw hs p X).2 i u). Qed.

  (** * 2. The reading in a chart *)

  (** Sjamaar's [(dα)ᵢ = dαᵢ]. *)
  Theorem chart_form_mform_d `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k) (hw : IsManifoldForm psi Vc w)
    (hs : IsSmoothForm Uc phi psi Vc w) (i : I) (y : fvec (R := R) n) (hy : Vc i y)
    (v : Fin k.+1 -> fvec (R := R) n)
    : chart_form Uc phi psi Vc (mform_d Uc phi psi Vc w hw hs) i y v = chart_ext_deriv Uc phi psi Vc w hs i y v.
  Proof.
    rewrite (chart_form_on Uc phi psi Vc _ i y hy v).
    rewrite (mform_d_chart Uc phi psi Vc w hw hs i (psi i y) (modelchart_maps_from (IsModelChart := atlas_chart i) y hy)).
    unfold mform_d_read. rewrite (modelchart_right (IsModelChart := atlas_chart i) y hy).
    refine (ap (chart_ext_deriv Uc phi psi Vc w hs i y) (path_forall _ _ _)). intro a.
    exact (eissect (chart_vector Uc phi psi Vc i _ _) (v a)).
  Qed.

  (** * 3. A smooth form *)

  Theorem ismanifoldform_mform_d `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k)
    (hw : IsManifoldForm psi Vc w) (hs : IsSmoothForm Uc phi psi Vc w)
    : IsManifoldForm psi Vc (mform_d Uc phi psi Vc w hw hs).
  Proof.
    intro p.
    pose proof (atlas_cover p) as c. strip_truncations. destruct c as [i u].
    set (cv := tangent_space_chart Uc phi psi Vc i p u).
    destruct (isformon_chart_ext_deriv Uc phi psi Vc w hw hs i (phi i p)
                (modelchart_maps_to (IsModelChart := atlas_chart i) p u)) as [mw aw].
    assert (e : mform_d Uc phi psi Vc w hw hs p
                = fun X => chart_ext_deriv Uc phi psi Vc w hs i (phi i p) (fun a => cv (X a))).
    { apply path_forall; intro X. exact (mform_d_chart Uc phi psi Vc w hw hs i p u X). }
    rewrite e. clear e. split.
    - constructor.
      + intros X a x z. rewrite !update_after.
        change (cv (x + z)) with (tangent_space_chart Uc phi psi Vc i p u (x + z)).
        rewrite (tangent_space_chart_plus Uc phi psi Vc i p u x z).
        exact (multilinear_plus (f := chart_ext_deriv Uc phi psi Vc w hs i (phi i p)) _ a _ _).
      + intros X a r x. rewrite !update_after.
        change (cv (scalar r x)) with (tangent_space_chart Uc phi psi Vc i p u (scalar r x)).
        rewrite (tangent_space_chart_scale Uc phi psi Vc i p u r x).
        exact (multilinear_scalar (f := chart_ext_deriv Uc phi psi Vc w hs i (phi i p)) _ a r _).
    - intros X a b q ev.
      exact (alternating_eq (chart_ext_deriv Uc phi psi Vc w hs i (phi i p))
               (fun c => cv (X c)) a b q (ap cv ev)).
  Qed.

  Theorem issmoothform_mform_d `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k)
    (hw : IsManifoldForm psi Vc w) (hs : IsSmoothForm Uc phi psi Vc w)
    : IsSmoothForm Uc phi psi Vc (mform_d Uc phi psi Vc w hw hs).
  Proof.
    intros i v.
    exact (issmoothon_ext (Vc i) _ _ (fun y hy => (chart_form_mform_d Uc phi psi Vc w hw hs i y hy v)^)
             (issmoothon_chart_ext_deriv Uc phi psi Vc w hs i v)).
  Qed.

  (** * 4. [d ∘ d = 0] *)

  (** Michor's 9.9 (3). *)
  Theorem mform_d_mform_d `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k) (hw : IsManifoldForm psi Vc w)
    (hs : IsSmoothForm Uc phi psi Vc w) (p : M) (X : Fin k.+2 -> tangent_space psi Vc p)
    : mform_d Uc phi psi Vc (mform_d Uc phi psi Vc w hw hs) (ismanifoldform_mform_d Uc phi psi Vc w hw hs) (issmoothform_mform_d Uc phi psi Vc w hw hs) p X
      = 0.
  Proof.
    pose proof (atlas_cover p) as c. strip_truncations. destruct c as [i u].
    rewrite (mform_d_chart Uc phi psi Vc _ _ _ i p u X).
    set (hsd := issmoothform_mform_d Uc phi psi Vc w hw hs).
    assert (hQ : IsFormPartialsOn (Vc i) 1 (chart_ext_deriv Uc phi psi Vc w hs i)
                   (chart_partials Uc phi psi Vc (mform_d Uc phi psi Vc w hw hs) hsd i)).
    { intro v.
      destruct (isformpartialson_chart_partials Uc phi psi Vc _ hsd i 1 v) as [[h0 hp] hc].
      exact ((fun y hy => h0 y hy @ (chart_form_mform_d Uc phi psi Vc) w hw hs i y hy v, hp), hc). }
    exact (ap10 (ext_deriv_ext_deriv_on (Vc i) (atlas_open_cod Uc phi psi Vc i) _ _
                   (isformpartialson_chart_partials Uc phi psi Vc w hs i 2) _ hQ (phi i p)
                   (modelchart_maps_to (IsModelChart := atlas_chart i) p u)) _).
  Qed.

  (** * 5. Functions *)

  (** Michor's [df], read through the partials: [d] on a function is the
      differential. *)
  Theorem mform_d_function `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f : smooth_function psi Vc)
    (hw : IsManifoldForm psi Vc (mform_function psi Vc f.1))
    (hs : IsSmoothForm Uc phi psi Vc (mform_function psi Vc f.1)) (p : M)
    (X : Fin 1 -> tangent_space psi Vc p)
    : mform_d Uc phi psi Vc (mform_function psi Vc f.1) hw hs p X = mform_differential psi Vc f p X.
  Proof.
    refine (mform_path_chart Uc phi psi Vc _ _ _ p X).
    intros i y hy v.
    rewrite (chart_form_mform_d Uc phi psi Vc _ hw hs i y hy v), (chart_form_differential_on Uc phi psi Vc f i y hy v).
    unfold chart_ext_deriv. rewrite ext_deriv_zero_form.
    apply ap. apply path_forall. intro j. apply ap.
    refine (rpartial_unique_on (Vc i) (atlas_open_cod Uc phi psi Vc i) _ _ y hy j _ _ _
              (rpartial_chart_partials Uc phi psi Vc _ hs i y hy _ j) _).
    { intros z hz. exact (chart_form_function Uc phi psi Vc f.1 i z hz _). }
    rewrite (chart_gradient_on Uc phi psi Vc f i j y hy).
    exact (chart_partial_spec Uc phi psi Vc f i y hy j).
  Qed.

End ManifoldExtDeriv.

(** * 6. Naturality *)

Section Pullback.

  (** Michor's 9.9 (4), [f* ∘ d = d ∘ f*]. *)
  Theorem mform_d_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M N : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {H2 : Open N} `{H3 : !IsTopology N}
      `{IsHausdorff1 : !IsHausdorff N} {n m : nat} {I J : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F) {k : nat} (w : manifold_form psi' Vc' k)
    (hw : IsManifoldForm psi' Vc' w) (hs : IsSmoothForm Uc' phi' psi' Vc' w)
    (hpw : IsManifoldForm psi Vc (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF w))
    (hps : IsSmoothForm Uc phi psi Vc (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF w))
    (p : M) (X : Fin k.+1 -> tangent_space psi Vc p)
    : mform_d Uc phi psi Vc _ hpw hps p X
      = mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF
          (mform_d Uc' phi' psi' Vc' w hw hs) p X.
  Proof.
    refine (mform_path_chart Uc phi psi Vc _ _ _ p X).
    intros i y hy v.
    pose proof (atlas_cover (F (psi i y))) as c. strip_truncations. destruct c as [j hj].
    rewrite (chart_form_mform_d Uc phi psi Vc _ hpw hps i y hy v).
    rewrite (chart_form_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF _ i j y (hy, hj) v).
    rewrite (chart_ext_deriv_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF w hw hs hps i j y (hy, hj)).
    unfold pullback.
    exact (chart_form_mform_d Uc' phi' psi' Vc' w hw hs j _
             (read_map_into psi Vc Uc' phi' psi' Vc' F i j y (hy, hj)) _)^.
  Qed.

End Pullback.
