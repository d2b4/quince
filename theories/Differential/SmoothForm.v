(** Smooth forms on a manifold. A form is smooth when, in each chart of the
    atlas, each coefficient [y ↦ chart_form w i y v] of its reading is smooth
    on the chart's image ([IsSmoothForm]); the coefficients on the basis, which
    are Sjamaar's [f_I], are enough ([issmoothform_iff_basis]). Smooth forms are closed under sums
    ([issmoothform_plus]), multiples by smooth functions
    ([issmoothform_mult]) and the wedge ([issmoothform_wedge]); a function is
    smooth exactly when it is smooth as a [0]-form
    ([issmoothform_function_iff]), and its differential is smooth
    ([issmoothform_differential]). The Jacobian of a smooth map has smooth
    entries ([issmoothon_read_jacobian]), so a smooth form pulls back to a
    smooth form ([issmoothform_pullback]).

    Original, over [Differential/FormChart], [ChartJacobian] and [SmoothSum].
    Michor, *Topics in Differential Geometry* (2008), author's PDF, 9.4-9.5
    (p. 117); Sjamaar, *Manifolds and Differential Forms*, revised edition
    (2017), the text before and at Definition 7.16 (p. 99).

    Contents:
    1. A form on a smooth family of vectors
    2. Smooth forms
    3. Sums, multiples and the wedge
    4. Functions and differentials
    5. The Jacobian and the pullback

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Monoid.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Combinatorics Require Import ListSum FiniteTypes FiniteSum.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Topology Require Import Space.
From Quince.Analysis Require Import OpenVec OpenSubsets.
From Quince.Tensor Require Import Multilinear Alternating MultilinearExpand Wedge.
From Quince.Differential Require Import CkOn SmoothOn SmoothLocal SmoothSum Forms Pullback
  ModelChart
  Atlas SmoothMap ChartDerivation ChartJacobian ManifoldForm ManifoldFormPullback FormChart.

Local Open Scope hierarchy_scope.

(** * 1. A form on a smooth family of vectors *)

(** A form whose coefficients on the basis are smooth, read along a smooth map
    and on a smooth family of vectors, is smooth: expand it over the basis. *)
Theorem issmoothon_form_family `{lem : ExcludedMiddle} `{ua : Univalence} {n m k : nat}
  (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V)
  (tau : fvec (R := R) n -> fvec (R := R) m) (htau : MapsInto U V tau) (stau : IsSmoothMapOn U tau)
  (w : form m k) (hw : IsFormOn V w)
  (hs : forall g : Fin k -> Fin m, IsSmoothOn V (fun z => w z (fun a => fbasis m (g a))))
  (c : fvec (R := R) n -> Fin k -> fvec (R := R) m) (hc : forall a b, IsSmoothOn U (fun y => c y a b))
  : IsSmoothOn U (fun y => w (tau y) (c y)).
Proof.
  refine (issmoothon_ext U (fun y => fsum (fun g : Fin k -> Fin m =>
            (prod_fin k (fun a => c y a (g a))) * w (tau y) (fun a => fbasis m (g a)))) _ _ _).
  - intros y hy.
    refine (_ @ (multilinear_expand (IsMultilinear0 := fst (hw _ (htau y hy))) (w (tau y)) (c y))^).
    match goal with |- @fsum _ _ _ ?i _ _ _ = @fsum _ _ _ ?j _ _ _ =>
      assert (pij : i = j) by apply path_ishprop; destruct pij end.
    reflexivity.
  - refine (issmoothon_fsum U oU _ _). intro g.
    refine (issmoothon_mult U oU _ _ (issmoothon_prod_fin U oU _ (fun a => hc a (g a))) _).
    exact (issmoothon_compose U oU V oV tau _ htau stau (hs g)).
Qed.

Section SmoothForm.

  (** * 2. Smooth forms *)

  Definition IsSmoothForm `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k) : Type
    := forall (i : I) (v : Fin k -> fvec (R := R) n),
       IsSmoothOn (Vc i) (fun y => chart_form Uc phi psi Vc w i y v).

  Example issmoothform_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k) (hw : IsSmoothForm Uc phi psi Vc w) (i : I)
    (v : Fin k -> fvec (R := R) n) : IsSmoothOn (Vc i) (fun y => chart_form Uc phi psi Vc w i y v)
    := hw i v.

  Global Instance ishprop_issmoothform `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k)
    : IsHProp (IsSmoothForm Uc phi psi Vc w).
  Proof. unfold IsSmoothForm. exact _. Qed.

  (** Sjamaar's requirement on the coefficients [f_I] of the local
      representative: the coefficients on the basis are enough. *)
  Theorem issmoothform_iff_basis `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k)
    (hw : IsManifoldForm psi Vc w)
    : IsSmoothForm Uc phi psi Vc w
      <-> forall (i : I) (g : Fin k -> Fin n),
          IsSmoothOn (Vc i) (fun y => chart_form Uc phi psi Vc w i y (fun a => fbasis n (g a))).
  Proof.
    split.
    - intros hs i g. exact (hs i _).
    - intros hb i v.
      pose proof (atlas_open_cod Uc phi psi Vc i) as oV.
      exact (issmoothon_form_family (Vc i) oV (Vc i) oV idmap (fun y hy => hy)
               (issmoothon_coord (Vc i) oV) (chart_form Uc phi psi Vc w i)
               (isformon_chart_form Uc phi psi Vc w hw i) (hb i) (fun _ => v)
               (fun a b => issmoothon_const (Vc i) oV (v a b))).
  Qed.

  (** * 3. Sums, multiples and the wedge *)

  Lemma chart_form_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (a b : manifold_form psi Vc k) (i : I) (y : fvec (R := R) n)
    (hy : Vc i y) (v : Fin k -> fvec (R := R) n)
    : chart_form Uc phi psi Vc (mform_plus psi Vc a b) i y v
      = chart_form Uc phi psi Vc a i y v + chart_form Uc phi psi Vc b i y v.
  Proof. rewrite !(chart_form_on Uc phi psi Vc _ i y hy v). reflexivity. Qed.

  Theorem issmoothform_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (a b : manifold_form psi Vc k) (ha : IsSmoothForm Uc phi psi Vc a)
    (hb : IsSmoothForm Uc phi psi Vc b) : IsSmoothForm Uc phi psi Vc (mform_plus psi Vc a b).
  Proof.
    intros i v.
    refine (issmoothon_ext (Vc i) _ _ (fun y hy => (chart_form_plus Uc phi psi Vc a b i y hy v)^) _).
    exact (issmoothon_plus (Vc i) (atlas_open_cod Uc phi psi Vc i) _ _ (ha i v) (hb i v)).
  Qed.

  Lemma chart_form_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (f : M -> R) (a : manifold_form psi Vc k) (i : I)
    (y : fvec (R := R) n) (hy : Vc i y) (v : Fin k -> fvec (R := R) n)
    : chart_form Uc phi psi Vc (mform_mult psi Vc f a) i y v
      = f (psi i y) * chart_form Uc phi psi Vc a i y v.
  Proof. rewrite !(chart_form_on Uc phi psi Vc _ i y hy v). reflexivity. Qed.

  Theorem issmoothform_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (f : M -> R) (hf : IsSmoothFunction psi Vc f)
    (a : manifold_form psi Vc k) (ha : IsSmoothForm Uc phi psi Vc a) : IsSmoothForm Uc phi psi Vc (mform_mult psi Vc f a).
  Proof.
    intros i v.
    refine (issmoothon_ext (Vc i) _ _ (fun y hy => (chart_form_mult Uc phi psi Vc f a i y hy v)^) _).
    exact (issmoothon_mult (Vc i) (atlas_open_cod Uc phi psi Vc i) _ _ (hf i) (ha i v)).
  Qed.

  (** The reading of a wedge is the wedge of the readings. *)
  Theorem chart_form_wedge `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k l : nat} (a : manifold_form psi Vc k) (b : manifold_form psi Vc l)
    (i : I) (y : fvec (R := R) n) (hy : Vc i y) (v : Fin (l + k)%nat -> fvec (R := R) n)
    : chart_form Uc phi psi Vc (mform_wedge psi Vc a b) i y v
      = wedge (chart_form Uc phi psi Vc a i) (chart_form Uc phi psi Vc b i) y v.
  Proof.
    rewrite (chart_form_on Uc phi psi Vc _ i y hy v).
    unfold mform_wedge, wedge, wedge_alt. apply ap. apply fsum_ext. intro s.
    rewrite (chart_form_on Uc phi psi Vc a i y hy), (chart_form_on Uc phi psi Vc b i y hy).
    reflexivity.
  Qed.

  Theorem issmoothform_wedge `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k l : nat} (a : manifold_form psi Vc k) (b : manifold_form psi Vc l)
    (ha : IsSmoothForm Uc phi psi Vc a) (hb : IsSmoothForm Uc phi psi Vc b) : IsSmoothForm Uc phi psi Vc (mform_wedge psi Vc a b).
  Proof.
    intros i v.
    pose proof (atlas_open_cod Uc phi psi Vc i) as oV.
    refine (issmoothon_ext (Vc i) _ _ (fun y hy => (chart_form_wedge Uc phi psi Vc a b i y hy v)^) _).
    unfold wedge, wedge_alt.
    refine (issmoothon_mult (Vc i) oV _ _ (issmoothon_const (Vc i) oV _) _).
    refine (issmoothon_fsum (Vc i) oV _ _). intro s.
    refine (issmoothon_mult (Vc i) oV _ _ (issmoothon_const (Vc i) oV _) _).
    exact (issmoothon_mult (Vc i) oV _ _ (ha i _) (hb i _)).
  Qed.

  (** * 4. Functions and differentials *)

  Lemma chart_form_function `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f : M -> R) (i : I) (y : fvec (R := R) n) (hy : Vc i y)
    (v : Fin 0 -> fvec (R := R) n)
    : chart_form Uc phi psi Vc (mform_function psi Vc f) i y v = f (psi i y).
  Proof. rewrite (chart_form_on Uc phi psi Vc _ i y hy v). reflexivity. Qed.

  Theorem issmoothform_function_iff `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc} (f : M -> R)
    : IsSmoothForm Uc phi psi Vc (mform_function psi Vc f) <-> IsSmoothFunction psi Vc f.
  Proof.
    split.
    - intros hf i.
      exact (issmoothon_ext (Vc i) _ _ (fun y hy => (chart_form_function Uc phi psi Vc) f i y hy _)
               (hf i (fun e => Empty_rec e))).
    - intros hf i v.
      exact (issmoothon_ext (Vc i) _ _ (fun y hy => (chart_form_function Uc phi psi Vc f i y hy v)^) (hf i)).
  Qed.

  (** The partials of a smooth function in a chart, as a function; [0] off
      the chart's image. *)
  Definition chart_gradient `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f : smooth_function psi Vc) (i : I) (j : Fin n) (y : fvec (R := R) n)
    : R
    := match LEM (Vc i y) _ with
       | inl hy => chart_partial Uc phi psi Vc f i y hy j
       | inr _ => 0
       end.

  Lemma chart_gradient_on `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f : smooth_function psi Vc) (i : I) (j : Fin n) (y : fvec (R := R) n)
    (hy : Vc i y) : chart_gradient Uc phi psi Vc f i j y = chart_partial Uc phi psi Vc f i y hy j.
  Proof.
    unfold chart_gradient. destruct (LEM (Vc i y) _) as [hy' | ny]; [|destruct (ny hy)].
    rewrite (path_ishprop hy' hy). reflexivity.
  Qed.

  Example chart_gradient_off `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f : smooth_function psi Vc) (i : I) (j : Fin n)
    (y : fvec (R := R) n) (ny : ~ Vc i y) : chart_gradient Uc phi psi Vc f i j y = 0.
  Proof.
    unfold chart_gradient. destruct (LEM (Vc i y) _) as [hy | _]; [destruct (ny hy) | reflexivity].
  Qed.

  Theorem issmoothon_chart_gradient `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f : smooth_function psi Vc) (i : I) (j : Fin n)
    : IsSmoothOn (Vc i) (chart_gradient Uc phi psi Vc f i j).
  Proof.
    refine (issmoothon_partial (Vc i) (atlas_open_cod Uc phi psi Vc i) _ (f.2 i)
              (chart_gradient Uc phi psi Vc f i) _ j).
    intros y hy l. rewrite (chart_gradient_on Uc phi psi Vc f i l y hy).
    exact (chart_partial_spec Uc phi psi Vc f i y hy l).
  Qed.

  Lemma chart_form_differential_on `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f : smooth_function psi Vc) (i : I) (y : fvec (R := R) n)
    (hy : Vc i y) (v : Fin 1 -> fvec (R := R) n)
    : chart_form Uc phi psi Vc (mform_differential psi Vc f) i y v
      = sum_fin n (fun j => v fin_zero j * (chart_gradient Uc phi psi Vc) f i j y).
  Proof.
    pose proof (chart_form_differential Uc phi psi Vc f i (psi i y)
                  (modelchart_maps_from (IsModelChart := atlas_chart i) y hy) v) as h.
    revert h. generalize (modelchart_maps_to (IsModelChart := atlas_chart i) (psi i y)
                            (modelchart_maps_from (IsModelChart := atlas_chart i) y hy)).
    rewrite (modelchart_right (IsModelChart := atlas_chart i) y hy). intros hz h.
    rewrite h. apply ap. apply path_forall. intro j.
    rewrite (chart_gradient_on Uc phi psi Vc f i j y hz). reflexivity.
  Qed.

  Theorem issmoothform_differential `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f : smooth_function psi Vc)
    : IsSmoothForm Uc phi psi Vc (mform_differential psi Vc f).
  Proof.
    intros i v.
    pose proof (atlas_open_cod Uc phi psi Vc i) as oV.
    refine (issmoothon_ext (Vc i) _ _ (fun y hy => (chart_form_differential_on Uc phi psi Vc f i y hy v)^) _).
    refine (issmoothon_sum_fin (Vc i) oV _ _). intro j.
    exact (issmoothon_mult (Vc i) oV _ _ (issmoothon_const (Vc i) oV _)
             (issmoothon_chart_gradient Uc phi psi Vc f i j)).
  Qed.

End SmoothForm.

(** * 5. The Jacobian and the pullback *)

Section Pullback.

  (** Each entry of the Jacobian of a reading is smooth on its domain. *)
  Theorem issmoothon_read_jacobian `{lem : ExcludedMiddle} `{ua : Univalence}
      {M N : Type} `{H : Open M} `{H0 : Open N} {n m : nat} {I J : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F) (i : I) (j : J) (l : Fin m) (k : Fin n)
    : IsSmoothOn (read_dom psi Vc Uc' F i j)
        (fun y => read_jacobian Uc phi psi Vc Uc' phi' psi' Vc' F hF i j y l k).
  Proof.
    refine (issmoothon_partial (read_dom psi Vc Uc' F i j)
              (read_dom_open Uc phi psi Vc Uc' phi' psi' Vc' F hF i j) _ (snd hF i j l)
              (fun k' y => read_jacobian Uc phi psi Vc Uc' phi' psi' Vc' F hF i j y l k') _ k).
    intros y hy k'.
    exact (read_jacobian_spec Uc phi psi Vc Uc' phi' psi' Vc' F hF i j y hy l k').
  Qed.

  (** Michor's [f*ϕ ∈ Ωᵏ(N)] for [ϕ ∈ Ωᵏ(M)] (9.5): smoothness is local, and
      near a point of chart [i] the reading of the pullback is a form with
      smooth coefficients along [read_map], on vectors moved by the Jacobian. *)
  Theorem issmoothform_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      {M N : Type} `{H : Open M} `{H0 : Open N} {n m : nat} {I J : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F) {k : nat} (w : manifold_form psi' Vc' k)
    (hw : IsManifoldForm psi' Vc' w) (hs : IsSmoothForm Uc' phi' psi' Vc' w)
    : IsSmoothForm Uc phi psi Vc (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF w).
  Proof.
    intros i v. apply issmoothon_local. intros y hy.
    pose proof (atlas_cover (F (psi i y))) as c. strip_truncations. destruct c as [j hj].
    pose proof (read_dom_open Uc phi psi Vc Uc' phi' psi' Vc' F hF i j) as odom.
    refine (tr (read_dom psi Vc Uc' F i j; (odom, (hy, hj), fun z hz => fst hz, _))).
    refine (issmoothon_ext (read_dom psi Vc Uc' F i j) _ _
              (fun z hz => (chart_form_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF w i j z hz v)^) _).
    unfold pullback.
    refine (issmoothon_form_family _ odom (Vc' j) (atlas_open_cod Uc' phi' psi' Vc' j)
              (read_map psi phi' F i j) (read_map_into psi Vc Uc' phi' psi' Vc' F i j)
              (snd hF i j) _ (isformon_chart_form Uc' phi' psi' Vc' w hw j) (fun g => hs j _) _ _).
    intros a b. refine (issmoothon_sum_fin _ odom _ _). intro l.
    exact (issmoothon_mult _ odom _ _ (issmoothon_read_jacobian Uc phi psi Vc Uc' phi' psi' Vc' F hF i j b l)
             (issmoothon_const _ odom _)).
  Qed.

End Pullback.
