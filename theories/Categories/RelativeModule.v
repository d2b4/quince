(** Modules over a relative monad. For a relative monad [T] on
    [J : C -> D], a module over [T] with codomain [E] is an object map
    [M : C -> E] with a substitution [mbind k : M c -> M d] for each
    [k : J c -> T d], such that [mbind η_c = 1] and
    [mbind k · mbind l = mbind (k · l* )]. A module is a functor, sending
    [f] to [mbind (J f · η)]. A morphism of modules commutes with the
    substitutions; it is natural, and modules and their morphisms form a
    precategory. The relative monad is a module over itself, the
    tautological module.

    Translated from UniMath CategoryTheory.Monads.RelativeModules
    ([RelModule_data], [RelModule_laws], [mlift], [mbind_mlift],
    [mlift_mbind], [functor_from_relmodule], [is_relmodule_mor],
    [relmodule_mor_id], [relmodule_mor_comp], [RelModule_Precategory],
    [tautological_RelModule]; Marco Maggesi, 2018) into the Coq-HoTT
    foundation; a record with the laws as fields, the codomain any
    precategory [E] as in Ahrens, "Modules over relative monads for
    syntax and semantics", arXiv 1107.5252v3, Definitions 9, 14 and 16
    (pages 8-10), where UniMath takes [E = D].

    Contents:
    1. Modules
    2. The functor of a module
    3. Morphisms of modules and their precategory
    4. The tautological module

    Layer: Categories.
    Dependencies: Category, Functor, NaturalTransformation,
    RelativeMonad; Hierarchy Operations, Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation RelativeMonad.

(** * 1. Modules *)

Record RelModule {C D : PreCategory} {J : Functor C D} (T : RelMonad J) (E : PreCategory) := {
  mod_ob :> C -> E ;
  mbind : forall {c d : C}, hom (J c) (T d) -> hom (mod_ob c) (mod_ob d) ;
  mbind_eta : forall c : C, mbind (r_eta T c) = cat_id (mod_ob c) ;
  mbind_mbind : forall (c d e : C) (k : hom (J c) (T d)) (l : hom (J d) (T e)),
    cat_comp (mbind k) (mbind l) = mbind (cat_comp k (r_bind T l)) }.

Arguments mod_ob {C D J T E} _ _.
Arguments mbind {C D J T E} _ {c d} k.
Arguments mbind_eta {C D J T E} _ c.
Arguments mbind_mbind {C D J T E} _ {c d e} k l.

(** * 2. The functor of a module *)

Section Functor.

  Context {C D E : PreCategory} {J : Functor C D} {T : RelMonad J} (M : RelModule T E).

  Definition mlift {a b : C} (f : hom a b) : hom (M a) (M b)
    := mbind M (cat_comp (fmor J f) (r_eta T b)).

  Lemma mbind_mlift {c d e : C} (k : hom (J c) (T d)) (f : hom d e)
    : cat_comp (mbind M k) (mlift f) = mbind M (cat_comp k (r_lift T f)).
  Proof. exact (mbind_mbind M _ _). Qed.

  Lemma mlift_mbind {c d e : C} (f : hom c d) (k : hom (J d) (T e))
    : cat_comp (mlift f) (mbind M k) = mbind M (cat_comp (fmor J f) k).
  Proof. exact (mbind_mbind M _ _ @ ap (mbind M) (r_eta_bind_fmor T f k)). Qed.

  Definition relmodule_functor : Functor C E.
  Proof.
    snapply (Build_Functor C E M (@mlift)).
    - intro a. unfold mlift.
      refine (ap (fun w => mbind M (cat_comp w _)) (fmor_id J a) @ _).
      exact (ap (mbind M) (id_left _) @ mbind_eta M a).
    - intros a b c f g. unfold mlift.
      refine (_ @ (mbind_mbind M _ _)^). apply ap.
      refine (ap (fun w => cat_comp w _) (fmor_comp J f g) @ assoc' _ _ _ @ _).
      exact (r_eta_bind_fmor T f _)^.
  Defined. (* data: module morphisms are natural transformations out of it *)

  Example relmodule_functor_fmor {a b : C} (f : hom a b)
    : fmor relmodule_functor f = mbind M (cat_comp (fmor J f) (r_eta T b)) := idpath.

End Functor.

(** * 3. Morphisms of modules and their precategory *)

Section Mor.

  Context {C D E : PreCategory} {J : Functor C D} {T : RelMonad J}.

  Definition IsRelModuleMor (M N : RelModule T E) (φ : forall c : C, hom (M c) (N c)) : Type
    := forall (c d : C) (k : hom (J c) (T d)),
         cat_comp (mbind M k) (φ d) = cat_comp (φ c) (mbind N k).

  Definition RelModuleMor (M N : RelModule T E) : Type
    := {φ : forall c : C, hom (M c) (N c) & IsRelModuleMor M N φ}.

  Definition path_relmodulemor `{Funext} {M N : RelModule T E} (φ ψ : RelModuleMor M N)
    (e : forall c, φ.1 c = ψ.1 c) : φ = ψ
    := path_sigma_hprop φ ψ (path_forall _ _ e).

  Definition relmodulemor_nattrans {M N : RelModule T E} (φ : RelModuleMor M N)
    : NatTrans (relmodule_functor M) (relmodule_functor N)
    := Build_NatTrans C E (relmodule_functor M) (relmodule_functor N) φ.1 (fun a b f => φ.2 a b _).

  Example relmodulemor_nattrans_component {M N : RelModule T E} (φ : RelModuleMor M N) (c : C)
    : relmodulemor_nattrans φ c = φ.1 c := idpath.

  Definition relmodulemor_id (M : RelModule T E) : RelModuleMor M M.
  Proof.
    refine (fun c => cat_id (M c); _).
    intros c d k. exact (id_right _ @ (id_left _)^).
  Defined. (* data: the identity morphism of the precategory *)

  Definition relmodulemor_comp {L M N : RelModule T E} (φ : RelModuleMor L M)
    (ψ : RelModuleMor M N) : RelModuleMor L N.
  Proof.
    refine (fun c => cat_comp (φ.1 c) (ψ.1 c); _).
    intros c d k.
    refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (φ.2 c d k) @ assoc' _ _ _ @ _).
    exact (ap (cat_comp _) (ψ.2 c d k) @ assoc _ _ _).
  Defined. (* data: the composition of the precategory *)

  Example relmodulemor_comp_component {L M N : RelModule T E} (φ : RelModuleMor L M)
    (ψ : RelModuleMor M N) (c : C)
    : (relmodulemor_comp φ ψ).1 c = cat_comp (φ.1 c) (ψ.1 c) := idpath.

  Section Precategory.

    Context `{Funext}.

    #[local] Instance hom_relmodule : Hom (RelModule T E) := RelModuleMor.
    #[local] Instance catid_relmodule : CatId (RelModule T E) := relmodulemor_id.
    #[local] Instance catcomp_relmodule : CatComp (RelModule T E) := @relmodulemor_comp.

    #[local] Instance isprecategory_relmodule : IsPreCategory (RelModule T E).
    Proof.
      snapply Build_IsPreCategory.
      - intros M N. unfold hom, hom_relmodule, RelModuleMor, IsRelModuleMor. exact _.
      - intros M N φ. apply path_relmodulemor. intro c. exact (id_left _).
      - intros M N φ. apply path_relmodulemor. intro c. exact (id_right _).
      - intros M1 M2 M3 M4 φ ψ χ. apply path_relmodulemor. intro c. exact (assoc _ _ _).
    Qed.

    Definition relmodule_precategory : PreCategory := Build_PreCategory (RelModule T E) _ _ _ _.

    Example relmodule_precategory_id (M : RelModule T E) (c : C)
      : (@cat_id relmodule_precategory _ _ M).1 c = cat_id (M c) := idpath.

  End Precategory.

End Mor.

(** * 4. The tautological module *)

Definition tautological_module {C D : PreCategory} {J : Functor C D} (T : RelMonad J)
  : RelModule T D
  := Build_RelModule C D J T D T (fun c d k => r_bind T k) (r_bind_eta T)
       (fun c d e k l => r_bind_bind T k l).

Example tautological_module_mbind {C D : PreCategory} {J : Functor C D} (T : RelMonad J)
  {c d : C} (k : hom (J c) (T d))
  : mbind (tautological_module T) k = r_bind T k := idpath.
