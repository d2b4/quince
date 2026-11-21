(** Algebras of a monad. An algebra of [T] is an algebra [(X, a)] of
    its functor, [a : T X -> X] as in Categories/FunctorAlgebra, with
    [η_X · a = 1] and [μ_X · a = T a · a], the property class
    [IsMonadAlg]; a morphism of algebras is a morphism of functor
    algebras. They form the precategory induced along the inclusion
    into the functor algebras, a full subcategory. The free algebra on
    [X] is [(T X, μ_X)]. Forgetting the structure map is a functor, and
    the free algebras form its left adjoint, with unit [η] and counit
    the structure maps; the functor of the monad of this adjunction
    sends [X] to [T X] by conversion ([free_forget_monad_functor]).

    Translated from UniMath CategoryTheory.Monads.MonadAlgebras
    ([Algebra], [Algebra_mor], [MonadAlg], [free_Algebra],
    [forget_Alg], [free_Alg], [free_forgetful_are_adjoints], and of
    [forget_free_is_T], a path of functors, only its action on
    objects; the module names no author) into the Coq-HoTT
    foundation; reproved onto records, an algebra being a functor
    algebra of Categories/FunctorAlgebra with a property, where
    upstream repeats the carrier, map and morphisms.

    Contents:
    1. Algebras and their morphisms
    2. The precategory of algebras
    3. Free algebras and the free-forgetful adjunction

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Monads.MonadAlgebras;
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 416 upstream lines;
    reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation Adjunction Monad
  FunctorAlgebra.

Section Algebras.

  Context {C : PreCategory} (T : Monad C).

  (** * 1. Algebras and their morphisms *)

  Class IsMonadAlg (X : FunctorAlg T) := {
    alg_unit_law : cat_comp (monad_unit T (alg_carrier X)) (alg_map X) = cat_id (alg_carrier X) ;
    alg_mult_law : cat_comp (monad_mult T (alg_carrier X)) (alg_map X)
                   = cat_comp (fmor T (alg_map X)) (alg_map X) }.

  Global Instance ishprop_ismonadalg (X : FunctorAlg T) : IsHProp (IsMonadAlg X).
  Proof.
    apply hprop_allpath. intros [a b] [a' b'].
    destruct (path_ishprop a a'), (path_ishprop b b').
    reflexivity.
  Qed.

  Record MonadAlg := {
    monadalg_alg :> FunctorAlg T ;
    monadalg_is :: IsMonadAlg monadalg_alg }.

  (** * 2. The precategory of algebras *)

  (** A morphism of monad algebras is one of functor algebras, so two
      are equal by [path_algebramor] when their underlying morphisms
      are. *)

  Definition algebra_precategory : PreCategory
    := induced_precategory (functoralg_precategory T) monadalg_alg.

  Example algebra_hom (X Y : algebra_precategory)
    : hom X Y = AlgebraMor T X Y := idpath.

  Example algebra_comp_mor (X Y Z : algebra_precategory) (f : hom X Y) (g : hom Y Z)
    : (cat_comp f g).1 = cat_comp f.1 g.1 := idpath.

  (** * 3. Free algebras and the free-forgetful adjunction *)

  Definition free_functoralg (X : C) : FunctorAlg T
    := Build_FunctorAlg (monad_functor T) (T X) (monad_mult T X).

  Definition free_algebra (X : C) : MonadAlg
    := Build_MonadAlg (free_functoralg X)
         (Build_IsMonadAlg (free_functoralg X) (monad_law1 T X) (monad_law3 T X)^).

  Example free_algebra_map (X : C) : alg_map (free_algebra X) = monad_mult T X := idpath.

  Definition forget_algebra : Functor algebra_precategory C
    := Build_Functor algebra_precategory C (fun X => alg_carrier X) (fun X Y f => f.1)
         (fun _ => idpath) (fun _ _ _ _ _ => idpath).

  Definition free_algebra_functor : Functor C algebra_precategory.
  Proof.
    snapply (Build_Functor C algebra_precategory free_algebra
               (fun X Y f => (fmor T f; (nt_natural (monad_mult T) f)^))).
    - intro X. apply path_algebramor. exact (fmor_id T X).
    - intros X Y Z f g. apply path_algebramor. exact (fmor_comp T f g).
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
               (fun X : MonadAlg => (alg_map X; @alg_mult_law X (monadalg_is X)))).
    intros X Y f. apply path_algebramor. exact f.2^.
  Defined. (* data: its value is computed with *)

  Definition free_forget_adjunction : Adjunction free_algebra_functor forget_algebra.
  Proof.
    snapply (Build_Adjunction C algebra_precategory _ _ free_forget_unit free_forget_counit).
    - intro X. apply path_algebramor. exact (monad_law2 T X).
    - intro X. exact (@alg_unit_law X (monadalg_is X)).
  Defined. (* data: its value is computed with *)

  Example free_forget_monad_functor (X : C)
    : monad_functor (adjunction_monad free_forget_adjunction) X = T X := idpath.

End Algebras.

Arguments alg_unit_law {C T X _}.
Arguments alg_mult_law {C T X _}.
Arguments monadalg_alg {C T} _.
