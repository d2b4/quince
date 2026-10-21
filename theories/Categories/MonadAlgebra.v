(** Algebras of a monad. An algebra of [T] is an object [X] with
    [a : T X -> X] such that [η_X · a = 1] and [μ_X · a = T a · a]; a
    morphism of algebras is a morphism [f] of [C] with
    [a · f = T f · b]. They form a precategory. The free algebra on
    [X] is [(T X, μ_X)]. Forgetting the structure map is a functor, and
    the free algebras form its left adjoint, with unit [η] and counit
    the structure maps; the monad of this adjunction has [T] as its
    functor.

    Translated from UniMath CategoryTheory.Monads.MonadAlgebras
    ([Algebra], [Algebra_mor], [MonadAlg], [free_Algebra],
    [forget_Alg], [free_Alg], [free_forgetful_are_adjoints],
    [forget_free_is_T]; the module names no author) into the Coq-HoTT
    foundation; reproved onto records.

    Contents:
    1. Algebras and their morphisms
    2. The precategory of algebras
    3. Free algebras and the free-forgetful adjunction

    Layer: Categories.
    Dependencies: Category, Functor, NaturalTransformation, Adjunction,
    Monad; Hierarchy Operations, Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Adjunction Monad.

Section Algebras.

  Context {C : PreCategory} (T : Monad C).

  (** * 1. Algebras and their morphisms *)

  Record Algebra := {
    alg_carrier : C ;
    alg_map : hom (T alg_carrier) alg_carrier ;
    alg_unit_law : cat_comp (monad_unit T alg_carrier) alg_map = cat_id alg_carrier ;
    alg_mult_law : cat_comp (monad_mult T alg_carrier) alg_map
                   = cat_comp (fmor T alg_map) alg_map }.

  #[local] Instance hom_algebra : Hom Algebra
    := fun X Y => {f : hom (alg_carrier X) (alg_carrier Y)
                   & cat_comp (alg_map X) f = cat_comp (fmor T f) (alg_map Y)}.

  Lemma path_alg_mor {X Y : Algebra} (f g : hom X Y) : f.1 = g.1 -> f = g.
  Proof. intro e. exact (path_sigma_hprop f g e). Qed.

  (** * 2. The precategory of algebras *)

  #[local] Instance catid_algebra : CatId Algebra.
  Proof.
    intro X. refine (cat_id _; _).
    rewrite (fmor_id T). exact (id_right _ @ (id_left _)^).
  Defined. (* data: an instance whose fields are computed with *)

  #[local] Instance catcomp_algebra : CatComp Algebra.
  Proof.
    intros X Y Z f g. refine (cat_comp f.1 g.1; _).
    rewrite (fmor_comp T).
    refine (assoc _ _ _ @ ap (fun w => cat_comp w g.1) f.2 @ assoc' _ _ _ @ _).
    exact (ap (cat_comp _) g.2 @ assoc _ _ _).
  Defined. (* data: an instance whose fields are computed with *)

  #[local] Instance isprecategory_algebra : IsPreCategory Algebra.
  Proof.
    snapply Build_IsPreCategory.
    - intros X Y. unfold hom, hom_algebra. exact _.
    - intros X Y f. apply path_alg_mor. exact (id_left f.1).
    - intros X Y f. apply path_alg_mor. exact (id_right f.1).
    - intros X Y Z W f g h. apply path_alg_mor. exact (assoc f.1 g.1 h.1).
  Qed.

  Definition algebra_precategory : PreCategory := Build_PreCategory Algebra _ _ _ _.

  Example algebra_comp_mor (X Y Z : algebra_precategory) (f : hom X Y) (g : hom Y Z)
    : (cat_comp f g).1 = cat_comp f.1 g.1 := idpath.

  (** * 3. Free algebras and the free-forgetful adjunction *)

  Definition free_algebra (X : C) : Algebra
    := Build_Algebra (T X) (monad_mult T X) (monad_law1 T X) (monad_law3 T X)^.

  Definition forget_algebra : Functor algebra_precategory C
    := Build_Functor algebra_precategory C alg_carrier (fun X Y f => f.1) (fun _ => idpath)
         (fun _ _ _ _ _ => idpath).

  Definition free_algebra_functor : Functor C algebra_precategory.
  Proof.
    snapply (Build_Functor C algebra_precategory free_algebra
               (fun X Y f => (fmor T f; (nt_natural (monad_mult T) f)^))).
    - intro X. apply path_alg_mor. exact (fmor_id T X).
    - intros X Y Z f g. apply path_alg_mor. exact (fmor_comp T f g).
  Defined. (* data: its value is computed with *)

  Definition free_forget_unit
    : NatTrans (functor_identity C) (functor_compose free_algebra_functor forget_algebra)
    := Build_NatTrans C C (functor_identity C) (functor_compose free_algebra_functor forget_algebra)
         (monad_unit T) (fun a b f => nt_natural (monad_unit T) f).

  Definition free_forget_counit
    : NatTrans (functor_compose forget_algebra free_algebra_functor)
               (functor_identity algebra_precategory).
  Proof.
    snapply (Build_NatTrans algebra_precategory algebra_precategory
               (functor_compose forget_algebra free_algebra_functor)
               (functor_identity algebra_precategory)
               (fun X => (alg_map X; alg_mult_law X))).
    intros X Y f. apply path_alg_mor. exact f.2^.
  Defined. (* data: its value is computed with *)

  Definition free_forget_adjunction : Adjunction free_algebra_functor forget_algebra.
  Proof.
    snapply (Build_Adjunction C algebra_precategory _ _ free_forget_unit free_forget_counit).
    - intro X. apply path_alg_mor. exact (monad_law2 T X).
    - intro X. exact (alg_unit_law X).
  Defined. (* data: its value is computed with *)

  Example free_forget_monad_functor (X : C)
    : monad_functor (adjunction_monad free_forget_adjunction) X = T X := idpath.

End Algebras.
