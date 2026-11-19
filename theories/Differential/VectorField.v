(** Vector fields as derivations of the algebra of smooth functions: a
    map [D] on smooth functions, [R]-linear with Leibniz's rule
    ([IsVectorField], [vector_field]). At each point [D] gives a tangent
    vector, [D_p f = (D f)(p)] ([vector_field_at]), and a vector field is
    the same thing as a family of tangent vectors whose values on every
    smooth function are smooth ([IsSmoothSection],
    [equiv_vector_field_section]), Michor's lemma 3.3 with smoothness of
    a section taken in this form: the tangent bundle is not built here.
    Vector fields are a module ([isleftmodule_vector_field]), and a smooth
    function multiplies them ([vector_field_mult]). In a chart
    [X(x) = Σⱼ X(x)(uʲ) ∂/∂uʲ|ₓ] ([vector_field_chart]), Michor's lemma in
    3.1, with [X(x)]'s chart coordinates (Differential/TangentBasis) for
    the coefficients [X(x)(uʲ)], since [uʲ] is not a function on [M]. A field is local: [X f] at [p] depends on [f] only near [p]
    ([vector_field_local]), and it kills constants ([vector_field_const]).
    Examples: the zero field; a chart's coordinate fields are local and
    wait for the smoothness of partials, in the vector fields row.

    Original, following Michor, *Topics in Differential Geometry* (2008),
    author's PDF, 3.1 (p. 21) and 3.3 (p. 22).

    Contents:
    1. Derivations of the algebra of smooth functions
    2. Vector fields as sections
    3. The module of vector fields
    4. Locality and the chart

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Topology Require Import Space FilterLimit.
From Quince.Differential Require Import Atlas Tangent TangentLocal ChartDerivation TangentBasis.

Local Open Scope hierarchy_scope.

Section VectorField.

  Context `{Funext} {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp).

  (** * 1. Derivations of the algebra of smooth functions *)

  Definition IsVectorField `{lem : ExcludedMiddle} `{ua : Univalence}
      (D : smooth_function psi Vc -> smooth_function psi Vc) : Type
    := prod (forall (f g : smooth_function psi Vc) (a b : R)
               (hfg : IsSmoothFunction psi Vc (fun x => a * f.1 x + b * g.1 x)) (x : M),
               (D ((fun x => a * f.1 x + b * g.1 x); hfg)).1 x
               = a * (D f).1 x + b * (D g).1 x)
            (forall (f g : smooth_function psi Vc)
               (hfg : IsSmoothFunction psi Vc (fun x => f.1 x * g.1 x)) (x : M),
               (D ((fun x => f.1 x * g.1 x); hfg)).1 x
               = f.1 x * (D g).1 x + g.1 x * (D f).1 x).

  Definition vector_field `{lem : ExcludedMiddle} `{ua : Univalence} : Type
    := {D : smooth_function psi Vc -> smooth_function psi Vc & IsVectorField D}.

  Global Instance ishprop_isvectorfield `{lem : ExcludedMiddle} `{ua : Univalence}
      (D : smooth_function psi Vc -> smooth_function psi Vc)
    : IsHProp (IsVectorField D).
  Proof. unfold IsVectorField. exact _. Qed.

  Lemma path_vector_field `{lem : ExcludedMiddle} `{ua : Univalence}
      (X Y : vector_field) (h : forall f x, (X.1 f).1 x = (Y.1 f).1 x)
    : X = Y.
  Proof.
    apply path_sigma_hprop. apply path_forall; intro f.
    exact (path_smooth_function psi Vc _ _ (h f)).
  Qed.

  (** The tangent vector of a field at a point. *)
  Definition vector_field_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (X : vector_field) (p : M) : tangent_space psi Vc p
    := (fun f => (X.1 f).1 p;
        (fun f g a b hfg => fst X.2 f g a b hfg p, fun f g hfg => snd X.2 f g hfg p)).

  Example vector_field_at_apply `{lem : ExcludedMiddle} `{ua : Univalence}
      (X : vector_field) (p : M) (f : smooth_function psi Vc)
    : (vector_field_at X p).1 f = (X.1 f).1 p
    := idpath.

  (** * 2. Vector fields as sections *)

  (** A section is smooth when its values on each smooth function are. *)
  Definition IsSmoothSection `{lem : ExcludedMiddle} `{ua : Univalence}
      (S : forall p : M, tangent_space psi Vc p) : Type
    := forall f : smooth_function psi Vc, IsSmoothFunction psi Vc (fun p => (S p).1 f).

  Definition vector_field_of_section `{lem : ExcludedMiddle} `{ua : Univalence}
      (S : forall p : M, tangent_space psi Vc p)
    (hS : IsSmoothSection S) : vector_field
    := (fun f => (fun p => (S p).1 f; hS f);
        (fun f g a b hfg x => fst (S x).2 f g a b hfg,
         fun f g hfg x => snd (S x).2 f g hfg)).

  Example vector_field_of_section_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (S : forall p : M, tangent_space psi Vc p)
    (hS : IsSmoothSection S) (f : smooth_function psi Vc) (x : M)
    : ((vector_field_of_section S hS).1 f).1 x = (S x).1 f
    := idpath.

  (** Michor's lemma 3.3. *)
  Theorem equiv_vector_field_section `{lem : ExcludedMiddle} `{ua : Univalence}
    : vector_field <~> {S : forall p : M, tangent_space psi Vc p & IsSmoothSection S}.
  Proof.
    srapply (equiv_adjointify (fun X => (vector_field_at X; fun f => (X.1 f).2))
               (fun S => vector_field_of_section S.1 S.2)).
    - intros [S hS]. apply path_sigma_hprop. apply path_forall; intro p.
      apply path_tangent_space; intro f. reflexivity.
    - intro X. apply path_vector_field. intros f x. reflexivity.
  Defined. (* computes: the Example equiv_vector_field_section_at *)

  Example equiv_vector_field_section_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (X : vector_field) (p : M) (f : smooth_function psi Vc)
    : ((equiv_vector_field_section X).1 p).1 f = (X.1 f).1 p
    := idpath.

  (** * 3. The module of vector fields *)

  Definition vector_field_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} : vector_field.
  Proof.
    exists (fun _ => smooth_const Uc phi psi Vc 0). split.
    - intros f g a b hfg x. change (0 = a * 0 + b * 0 :> R). cring_paths.
    - intros f g hfg x. change (0 = f.1 x * 0 + g.1 x * 0 :> R). cring_paths.
  Defined. (* computes: the Example vector_field_zero_at *)

  Definition vector_field_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (X Y : vector_field) : vector_field.
  Proof.
    exists (fun f => (fun x => (X.1 f).1 x + (Y.1 f).1 x;
                      issmoothfunction_plus Uc phi psi Vc _ _ (X.1 f).2 (Y.1 f).2)). split.
    - intros f g a b hfg x. cbn. rewrite (fst X.2), (fst Y.2). cring_paths.
    - intros f g hfg x. cbn. rewrite (snd X.2), (snd Y.2). cring_paths.
  Defined. (* computes: the Example vector_field_plus_at *)

  (** A smooth function times a field. *)
  Definition vector_field_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (h : smooth_function psi Vc) (X : vector_field) : vector_field.
  Proof.
    exists (fun f => (fun x => h.1 x * (X.1 f).1 x;
                      issmoothfunction_mult Uc phi psi Vc _ _ h.2 (X.1 f).2)). split.
    - intros f g a b hfg x. cbn. rewrite (fst X.2). cring_paths.
    - intros f g hfg x. cbn. rewrite (snd X.2). cring_paths.
  Defined. (* computes: the Example vector_field_mult_at *)

  Definition vector_field_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (c : R) (X : vector_field) : vector_field
    := vector_field_mult (smooth_const Uc phi psi Vc c) X.

  Definition vector_field_neg `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (X : vector_field) : vector_field := vector_field_scale (- 1) X.

  Example vector_field_zero_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (f : smooth_function psi Vc) (x : M)
    : (vector_field_zero.1 f).1 x = 0
    := idpath.

  Example vector_field_plus_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (X Y : vector_field) (f : smooth_function psi Vc) (x : M)
    : ((vector_field_plus X Y).1 f).1 x = (X.1 f).1 x + (Y.1 f).1 x
    := idpath.

  Example vector_field_mult_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (h : smooth_function psi Vc) (X : vector_field)
    (f : smooth_function psi Vc) (x : M)
    : ((vector_field_mult h X).1 f).1 x = h.1 x * (X.1 f).1 x
    := idpath.

  Example vector_field_scale_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (c : R) (X : vector_field) (f : smooth_function psi Vc) (x : M)
    : ((vector_field_scale c X).1 f).1 x = c * (X.1 f).1 x
    := idpath.

  Example vector_field_neg_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (X : vector_field) (f : smooth_function psi Vc) (x : M)
    : ((vector_field_neg X).1 f).1 x = - 1 * (X.1 f).1 x
    := idpath.

  Global Instance ishset_vector_field `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsHSet vector_field.
  Proof. unfold vector_field. exact _. Qed.

  #[local] Instance plus_vector_field `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} : Plus vector_field := vector_field_plus.
  #[local] Instance zero_vector_field `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} : Zero vector_field := vector_field_zero.
  #[local] Instance neg_vector_field `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} : Neg vector_field := vector_field_neg.
  #[local] Instance scalar_vector_field `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} : Scalar R vector_field := vector_field_scale.

  Global Instance isleftmodule_vector_field `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} : IsLeftModule R vector_field.
  Proof.
    snrefine (Build_IsLeftModule _ _ _ _ _ _ _ _ _
      (Build_IsAbGroup _ _ _ _ (Build_IsGroup _ _ _ _
         (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _) _) _ _ _ _).
    1: exact _.
    all: intros; apply path_vector_field; intros f0 x0; cbn; cring_paths.
  Qed.

  (** * 4. Locality and the chart *)

  Lemma vector_field_const `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (X : vector_field) (c : R) (x : M)
    : (X.1 (smooth_const Uc phi psi Vc c)).1 x = 0.
  Proof. exact (derivation_const Uc phi psi Vc x (vector_field_at X x) c). Qed.

End VectorField.

Section VectorFieldChart.

  Context `{PropResizing} {M : Type} `{IsTopology M} `{!IsHausdorff M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp).

  (** [X f] at [p] sees [f] only near [p]. *)
  Theorem vector_field_local `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (X : vector_field psi Vc) (p : M) (f g : smooth_function psi Vc)
    (O : M -> HProp) (oO : is_open O) (op : O p) (h : forall z, O z -> f.1 z = g.1 z)
    : (X.1 f).1 p = (X.1 g).1 p.
  Proof. exact (derivation_local Uc phi psi Vc p (vector_field_at psi Vc X p) f g O oO op h). Qed.

  (** Michor's lemma in 3.1, [X(x) = Σⱼ X(x)(uʲ) ∂/∂uʲ|ₓ], with [X(x)]'s
      chart coordinates for the coefficients [X(x)(uʲ)]. *)
  Theorem vector_field_chart `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (X : vector_field psi Vc) (i : I) (p : M) (u : Uc i p)
    (f : smooth_function psi Vc)
    : (X.1 f).1 p
      = sum_fin n (fun j => tangent_space_chart Uc phi psi Vc i p u (vector_field_at psi Vc X p) j
                            * (chart_derivation Uc phi psi Vc i p u j).1 f).
  Proof. exact (tangent_chart_expand Uc phi psi Vc i p u (vector_field_at psi Vc X p) f). Qed.

End VectorFieldChart.
