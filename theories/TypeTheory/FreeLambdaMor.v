(** The strict morphism from the free simply typed category with
    families over the simple types to the λ-terms up to βη. It is the
    identity on contexts and types, sends a variable to the class of the
    term [lvar v] and a tuple of variables to the substitution of their
    classes. Composing a morphism out of the λ-terms with it gives one
    out of the free scwf, so [FreeSCwFInitial]'s paths of contexts and
    its uniqueness on variables apply to morphisms out of the λ-terms
    ([LambdaCwFInitial]).

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Proposition 4 and Construction 2 (pages 18 and 28):
    the free scwf over a set of types is initial, and the λ-terms over
    the same types form an scwf, so there is a unique morphism between
    them; this file gives it.

    Contents:
    1. The functor
    2. The strict morphism

    Layer: TypeTheory.
    Dependencies: CwF, CwFMorphism, CwFTransport, FreeSCwF, SimpleTypes,
    SimpleLambda, SimpleLambdaQuot, LambdaCwF; Categories Category,
    Functor, Elements; HoTT Basics, Types, Hierarchy List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFMorphism CwFTransport FreeSCwF SimpleTypes SimpleLambda
  SimpleLambdaQuot LambdaCwF.

Section FreeLambda.

  Context `{Funext} (B : HSet).

  Local Notation T := (stype_hset B).
  Local Notation F := (fctx_precategory T).
  Local Notation L := (lctx_precategory B).

  (** * 1. The functor *)

  (** A tuple of variables as the substitution of their classes. *)
  Definition fl_sub {Δ Γ : F} (σ : hom Δ Γ) : QSub (B := B) Γ Δ
    := fun A v => qcl (lvar (fproj σ A v)).

  Example fl_sub_var {Δ Γ : F} (σ : hom Δ Γ) (A : T) (v : fvar Γ A)
    : fl_sub σ A v = qcl (lvar (fproj σ A v)) := idpath.

  Definition fl_functor : Functor F L.
  Proof.
    snapply (Build_Functor F L idmap (fun Δ Γ σ => fl_sub σ : hom (A := L) Δ Γ)).
    - intro Γ. apply path_forall; intro A; apply path_forall; intro v.
      exact (ap (fun w => qcl (lvar w)) (fproj_ftab T _ A v)).
    - intros Θ Δ Γ u s. apply path_forall; intro A; apply path_forall; intro v.
      exact (ap (fun w => qcl (lvar w)) (fproj_ftab T _ A v)).
  Defined. (* data: the morphism's action on substitutions *)

  (** * 2. The strict morphism *)

  Definition free_lambda_mor : CwFMor (free_scwf T) (lambda_cwf B).
  Proof.
    snapply (@Build_CwFMor _ _ _ (free_scwf T) (lambda_cwf B) fl_functor (fun Γ A => A)
               (fun Γ Δ s A => idpath) (fun Γ A v => qcl (lvar v)) (fun Γ Δ s A v => idpath)
               idpath (fun Γ A => idpath)).
    intros Γ A. apply (path_cwf_ext_data (lambda_cwf B)); [| reflexivity].
    apply path_forall; intro A'; apply path_forall; intro v.
    exact (ap (fun w => qcl (lvar w)) (fproj_ftab T _ A' v)).
  Defined. (* data: the morphism's maps are computed with *)

  Example free_lambda_mor_tm (Γ : F) (A : T) (v : fvar Γ A)
    : cm_tm free_lambda_mor (A := A) v = qcl (lvar v) := idpath.

End FreeLambda.
