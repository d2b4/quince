(** The exterior derivative of the readings of a form on a manifold. A form
    on an open set of [Rⁿ] whose coefficients are smooth has one family of
    partials at every order ([form_family]), so that [d] of a smooth form on
    a manifold can be taken in each chart ([chart_ext_deriv]); the result is
    a form with smooth coefficients on the chart's image. Under a smooth map
    it obeys the law the readings obey ([chart_ext_deriv_pullback]), and so,
    for the identity, the transformation law between two charts
    ([chart_ext_deriv_transition]), which Sjamaar checks after the definition
    [(dα)ᵢ = dαᵢ].

    Original, over [Differential/SmoothForm] and [PullbackExtDeriv]. Sjamaar,
    *Manifolds and Differential Forms*, revised edition (2017), section 7.1
    (p. 92); Michor, *Topics in Differential Geometry* (2008), author's PDF,
    9.8 (pp. 120-121).

    Contents:
    1. The family of partials of a smooth form
    2. The law under pullback, on open sets
    3. The derivative of a reading
    4. The pullback and the transformation law

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations Subsets Monoid Ring.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module FreeModule Matrix.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Topology Require Import Space.
From Quince.Analysis Require Import Derivatives OpenVec OpenSubsets PartialIncrement.
From Quince.Tensor Require Import IteratedPartialsOpen Wedge.
From Quince.Differential Require Import CkOn SmoothOn SmoothSum Forms
  FormSums Pullback ExtDeriv PullbackExtDeriv Chart Atlas SmoothMap ChartJacobian ManifoldForm
  ManifoldFormPullback FormChart SmoothForm.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The family of partials of a smooth form *)

Section FormFamily.

  (** Each coefficient's glued family, assembled over the vectors. *)
  Definition form_family `{lem : ExcludedMiddle} `{ua : Univalence}
      {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (w : form n k)
      (hs : forall v, IsSmoothOn U (fun y => w y v)) : list (Fin n) -> form n k
    := fun u y v => smooth_family U oU (fun z => w z v) (issmoothon_isckon U _ (hs v)) u y.

  Theorem isformpartialson_form_family `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (w : form n k)
      (hs : forall v, IsSmoothOn U (fun y => w y v))
      (K : nat) : IsFormPartialsOn U K w (form_family U oU w hs).
  Proof. intro v. exact (smooth_family_spec U oU _ _ K). Qed.

  Example form_family_nil `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (w : form n k)
      (hs : forall v, IsSmoothOn U (fun y => w y v))
      (y : fvec (R := R) n) (uy : U y) (v : Fin k -> fvec (R := R) n)
    : form_family U oU w hs nil y v = w y v
    := fst (fst (isformpartialson_form_family U oU w hs 0 v)) y uy.

  (** The first partials have smooth coefficients. *)
  Theorem issmoothon_form_family_partial `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (w : form n k)
      (hs : forall v, IsSmoothOn U (fun y => w y v)) (j : Fin n) (v : Fin k -> fvec (R := R) n)
    : IsSmoothOn U (fun y => (form_family U oU w hs) [j] y v).
  Proof.
    refine (issmoothon_partial U oU _ (hs v) (fun l y => (form_family U oU w hs) [l] y v) _ j).
    intros y uy l.
    exact (rpartial_eq_on U oU (fun z => (form_family U oU w hs) nil z v) _ y uy l _
             (fst (fst (isformpartialson_form_family U oU w hs 1 v)))
             (snd (fst (isformpartialson_form_family U oU w hs 1 v)) nil (leq_refl _) y uy l)).
  Qed.

End FormFamily.

(** [d] of a family of forms with smooth coefficients has smooth coefficients. *)
Theorem issmoothon_ext_deriv `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} {n k : nat}
  (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (D : Fin n -> form n k)
  (hD : forall j v, IsSmoothOn U (fun y => D j y v)) (v : Fin k.+1 -> fvec (R := R) n)
  : IsSmoothOn U (fun y => ext_deriv D y v).
Proof.
  unfold ext_deriv, wedge, wedge_alt.
  refine (issmoothon_sum_fin U oU _ _). intro j.
  refine (issmoothon_mult U oU _ _ (issmoothon_const U oU _) _).
  refine (issmoothon_fsum U oU _ _). intro s.
  refine (issmoothon_mult U oU _ _ (issmoothon_const U oU _) _).
  exact (issmoothon_mult U oU _ _ (issmoothon_const U oU _) (hD j _)).
Qed.

(** * 2. The law under pullback, on open sets *)

(** If [a = τ* b] on [U], for a smooth [τ] and its Jacobian [J], then
    [d a = τ* (d b)] on [U], for any partials of [a] and [b]. *)
Theorem ext_deriv_of_pullback_on `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} {n m k : nat}
  (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V)
  (tau : fvec (R := R) n -> fvec (R := R) m) (htau : MapsInto U V tau)
  (stau : IsSmoothMapOn U tau) (J : fvec (R := R) n -> matrix (R := R) m n)
  (hJ : forall y, U y -> forall l j, rpartial (fun z => tau z l) y j (J y l j))
  (b : form m k) (hb : IsFormOn V b) (Pb : list (Fin m) -> form m k)
  (hPb : IsFormPartialsOn V 1 b Pb)
  (a : form n k) (hab : forall y, U y -> forall v, a y v = pullback tau J b y v)
  (Q : Fin n -> form n k) (y : fvec (R := R) n) (uy : U y)
  (hQ : forall v j, rpartial (fun z => a z v) y j (Q j y v))
  : ext_deriv Q y = pullback tau J (ext_deriv (fun l => Pb [l])) y.
Proof.
  set (hall := fun l => issmoothon_isckon U _ (stau l)).
  set (Ptau := fun l => smooth_family U oU (fun z => tau z l) (hall l)).
  assert (hPtau : forall l, prod (IsIteratedPartialsOn U 2 (fun z => tau z l) (Ptau l))
                                 (PartialsContinuousOn U 2 (Ptau l))).
  { intro l. exact (smooth_family_spec U oU _ (hall l) 2). }
  assert (eJ : forall z, U z -> (fun l j => Ptau l [j] z) = J z).
  { intros z uz. apply path_forall; intro l. apply path_forall; intro j.
    exact (uniqueness_limite _ _ _ _
             (rpartial_eq_on U oU (Ptau l nil) _ z uz j _ (fst (fst (hPtau l)))
                (snd (fst (hPtau l)) nil _ z uz j))
             (hJ z uz l j)). }
  assert (eP : forall (c : form m k.+1), pullback tau J c y = pullback tau (fun x l j => Ptau l [j] x) c y).
  { intro c. apply path_forall; intro v. unfold pullback. rewrite (eJ y uy). reflexivity. }
  rewrite eP.
  refine (pullback_ext_deriv U oU V oV tau htau Ptau b Pb hb hPtau hPb Q y uy _).
  intros v j.
  refine (rpartial_eq_on U oU (fun z => a z v) _ y uy j _ _ (hQ v j)).
  intros z uz. rewrite (hab z uz v). unfold pullback. rewrite (eJ z uz). reflexivity.
Qed.

(** * 3. The derivative of a reading *)

Section ChartExtDeriv.

  (** The partials of the reading of a smooth form. *)
  Definition chart_partials `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k)
    (hs : IsSmoothForm Uc phi psi Vc w) (i : I) : list (Fin n) -> form n k
    := form_family (Vc i) (atlas_open_cod Uc phi psi Vc i) (chart_form Uc phi psi Vc w i) (hs i).

  Lemma isformpartialson_chart_partials `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k)
    (hs : IsSmoothForm Uc phi psi Vc w) (i : I) (K : nat)
    : IsFormPartialsOn (Vc i) K (chart_form Uc phi psi Vc w i) (chart_partials Uc phi psi Vc w hs i).
  Proof. exact (isformpartialson_form_family _ _ _ _ K). Qed.

  (** Sjamaar's [(dα)ᵢ = dαᵢ]. *)
  Definition chart_ext_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k)
    (hs : IsSmoothForm Uc phi psi Vc w) (i : I) : form n k.+1
    := ext_deriv (fun j => (chart_partials Uc phi psi Vc) w hs i [j]).

  Example chart_ext_deriv_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k)
    (hs : IsSmoothForm Uc phi psi Vc w) (i : I) (y : fvec (R := R) n)
    : chart_ext_deriv Uc phi psi Vc w hs i y = ext_deriv (fun j => (chart_partials Uc phi psi Vc) w hs i [j]) y
    := idpath.

  Theorem isformon_chart_ext_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k)
    (hw : IsManifoldForm psi Vc w) (hs : IsSmoothForm Uc phi psi Vc w) (i : I)
    : IsFormOn (Vc i) (chart_ext_deriv Uc phi psi Vc w hs i).
  Proof.
    exact (isformon_ext_deriv_partials (Vc i) (atlas_open_cod Uc phi psi Vc i) _ _
             (isformon_chart_form Uc phi psi Vc w hw i)
             (isformpartialson_chart_partials Uc phi psi Vc w hs i 1)).
  Qed.

  Theorem issmoothon_chart_ext_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k)
    (hs : IsSmoothForm Uc phi psi Vc w) (i : I) (v : Fin k.+1 -> fvec (R := R) n)
    : IsSmoothOn (Vc i) (fun y => (chart_ext_deriv Uc phi psi Vc) w hs i y v).
  Proof.
    refine (issmoothon_ext_deriv (Vc i) (atlas_open_cod Uc phi psi Vc i) _ _ v).
    intros j u. exact (issmoothon_form_family_partial _ _ _ _ j u).
  Qed.

  (** The partial of the reading along [j] at a point of the image. *)
  Lemma rpartial_chart_partials `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : manifold_form psi Vc k)
    (hs : IsSmoothForm Uc phi psi Vc w) (i : I) (y : fvec (R := R) n) (hy : Vc i y)
    (v : Fin k -> fvec (R := R) n) (j : Fin n)
    : rpartial (fun z => chart_form Uc phi psi Vc w i z v) y j (chart_partials Uc phi psi Vc w hs i [j] y v).
  Proof.
    destruct (isformpartialson_chart_partials Uc phi psi Vc w hs i 1 v) as [[h0 hp] _].
    exact (rpartial_eq_on (Vc i) (atlas_open_cod Uc phi psi Vc i) _ _ y hy j _ h0
             (hp nil (leq_refl _) y hy j)).
  Qed.

End ChartExtDeriv.

(** * 4. The pullback and the transformation law *)

Section Pullback.

  (** A form that reads as the pullback of [w] along [F] on the domain of the
      reading has [d] the pullback of [d w]. *)
  Theorem chart_ext_deriv_read `{lem : ExcludedMiddle} `{ua : Univalence}
      {M N : Type} `{H : Open M} `{H0 : Open N} {n m : nat} {I J : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F) {k : nat} (w : manifold_form psi' Vc' k)
    (hw : IsManifoldForm psi' Vc' w) (hs : IsSmoothForm Uc' phi' psi' Vc' w)
    (a : manifold_form psi Vc k) (ha : IsSmoothForm Uc phi psi Vc a) (i : I) (j : J)
    (hab : forall y, read_dom psi Vc Uc' F i j y -> forall v,
        chart_form Uc phi psi Vc a i y v
        = pullback (read_map psi phi' F i j)
            (read_jacobian Uc phi psi Vc Uc' phi' psi' Vc' F hF i j)
            (chart_form Uc' phi' psi' Vc' w j) y v)
    (y : fvec (R := R) n) (hy : read_dom psi Vc Uc' F i j y)
    : chart_ext_deriv Uc phi psi Vc a ha i y
      = pullback (read_map psi phi' F i j)
          (read_jacobian Uc phi psi Vc Uc' phi' psi' Vc' F hF i j)
          (chart_ext_deriv Uc' phi' psi' Vc' w hs j) y.
  Proof.
    exact (ext_deriv_of_pullback_on _ (read_dom_open Uc phi psi Vc Uc' phi' psi' Vc' F hF i j)
             (Vc' j) (atlas_open_cod Uc' phi' psi' Vc' j) (read_map psi phi' F i j)
             (read_map_into psi Vc Uc' phi' psi' Vc' F i j) (snd hF i j) _
             (fun z hz l c => read_jacobian_spec Uc phi psi Vc Uc' phi' psi' Vc' F hF i j z hz l c)
             _ (isformon_chart_form Uc' phi' psi' Vc' w hw j) _
             (isformpartialson_chart_partials Uc' phi' psi' Vc' w hs j 1)
             _ hab _ y hy
             (fun v l => rpartial_chart_partials Uc phi psi Vc a ha i y (fst hy) v l)).
  Qed.

  (** [d] of the reading of [F* w] is the pullback of [d] of the reading of [w]. *)
  Theorem chart_ext_deriv_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      {M N : Type} `{H : Open M} `{H0 : Open N} {n m : nat} {I J : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F) {k : nat} (w : manifold_form psi' Vc' k)
    (hw : IsManifoldForm psi' Vc' w) (hs : IsSmoothForm Uc' phi' psi' Vc' w)
    (hp : IsSmoothForm Uc phi psi Vc (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF w))
    (i : I) (j : J) (y : fvec (R := R) n) (hy : read_dom psi Vc Uc' F i j y)
    : chart_ext_deriv Uc phi psi Vc _ hp i y
      = pullback (read_map psi phi' F i j)
          (read_jacobian Uc phi psi Vc Uc' phi' psi' Vc' F hF i j)
          (chart_ext_deriv Uc' phi' psi' Vc' w hs j) y.
  Proof.
    exact (chart_ext_deriv_read Uc phi psi Vc Uc' phi' psi' Vc' F hF w hw hs _ hp i j
             (chart_form_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF w i j) y hy).
  Qed.

End Pullback.

Section Transition.

  (** Sjamaar's check that [(dα)ⱼ = (ψᵢ⁻¹ ∘ ψⱼ)* (dα)ᵢ]. *)
  Theorem chart_ext_deriv_transition `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (hid : IsSmoothMap psi Vc Uc phi idmap) {k : nat} (w : manifold_form psi Vc k)
    (hw : IsManifoldForm psi Vc w) (hs : IsSmoothForm Uc phi psi Vc w) (i j : I)
    (y : fvec (R := R) n) (hy : read_dom psi Vc Uc idmap i j y)
    : chart_ext_deriv Uc phi psi Vc w hs i y
      = pullback (read_map psi phi idmap i j)
          (read_jacobian Uc phi psi Vc Uc phi psi Vc idmap hid i j)
          (chart_ext_deriv Uc phi psi Vc w hs j) y.
  Proof.
    exact (chart_ext_deriv_read Uc phi psi Vc Uc phi psi Vc idmap hid w hw hs w hs i j
             (chart_form_transition Uc phi psi Vc hid w i j) y hy).
  Qed.

End Transition.
