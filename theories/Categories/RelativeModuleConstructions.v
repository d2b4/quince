(** Constructions on modules over relative monads. A morphism
    [α : T -> T'] of relative monads pulls a module [M] over [T'] back
    to a module [α* M] over [T] with the same object map and
    substitution [mbind k = mbind_M (k · α)], and pulls module
    morphisms back with the same components. [α] itself is a module
    morphism from [T] to the pullback of [T'], both tautological. Set
    valued modules over [T] have products over any index type, with the
    substitution acting componentwise; the projections are module
    morphisms, and a family of module morphisms into the factors tuples
    to one into the product.

    Original, following Ahrens, "Modules over relative monads for
    syntax and semantics", arXiv 1107.5252v3, Definitions 19, 21 and 23
    (page 10); the product there binary, here over any index type, as
    the domain modules of a binding signature need.

    Contents:
    1. Pullback along a morphism of relative monads
    2. The induced module morphism
    3. Products of set-valued modules

    Layer: Categories.
    Dependencies: Category, Functor, RelativeMonad, RelativeMonadMor,
    RelativeModule; Hierarchy Operations, Notations; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor RelativeMonad RelativeMonadMor RelativeModule.

(** * 1. Pullback along a morphism of relative monads *)

Section Pullback.

  Context {C D E : PreCategory} {J : Functor C D} {T T' : RelMonad J} (α : RelMonadMor T T').

  Definition relmodule_pullback (M : RelModule T' E) : RelModule T E.
  Proof.
    srefine (Build_RelModule C D J T E M (fun c d k => mbind M (cat_comp k (α.1 d))) _ _).
    - intro c. exact (ap (mbind M) (relmonadmor_eta α c) @ mbind_eta M c).
    - intros c d e k l. refine (mbind_mbind M _ _ @ ap (mbind M) _).
      exact (assoc' _ _ _ @ ap (cat_comp k) (relmonadmor_bind α l) @ assoc _ _ _).
  Defined. (* data: its substitution is computed with *)

  Example relmodule_pullback_mbind (M : RelModule T' E) {c d : C} (k : hom (J c) (T d))
    : mbind (relmodule_pullback M) k = mbind M (cat_comp k (α.1 d)) := idpath.

  Definition relmodulemor_pullback {M N : RelModule T' E} (φ : RelModuleMor M N)
    : RelModuleMor (relmodule_pullback M) (relmodule_pullback N)
    := (φ.1; fun c d k => φ.2 c d _).

  Example relmodulemor_pullback_component {M N : RelModule T' E} (φ : RelModuleMor M N) (c : C)
    : (relmodulemor_pullback φ).1 c = φ.1 c := idpath.

End Pullback.

(** * 2. The induced module morphism *)

Section Induced.

  Context {C D : PreCategory} {J : Functor C D} {T T' : RelMonad J} (α : RelMonadMor T T').

  Definition relmonadmor_module
    : RelModuleMor (tautological_module T) (relmodule_pullback α (tautological_module T'))
    := (α.1; fun c d k => (relmonadmor_bind α k)^).

  Example relmonadmor_module_component (c : C) : relmonadmor_module.1 c = α.1 c := idpath.

End Induced.

(** * 3. Products of set-valued modules *)

Section Product.

  Context `{Funext} {C D : PreCategory} {J : Functor C D} {T : RelMonad J} {I : Type}
    (M : I -> RelModule T hset_precategory).

  Definition relmodule_product : RelModule T hset_precategory.
  Proof.
    srefine (Build_RelModule C D J T hset_precategory
               (fun c => Build_HSet (forall i, M i c))
               (fun c d k x i => mbind (M i) k (x i)) _ _).
    - intro c. apply path_forall. intro x. apply path_forall. intro i.
      exact (ap10 (mbind_eta (M i) c) (x i)).
    - intros c d e k l. apply path_forall. intro x. apply path_forall. intro i.
      exact (ap10 (mbind_mbind (M i) k l) (x i)).
  Defined. (* data: the domain modules of SyntaxModule compute with it *)

  Example relmodule_product_mbind {c d : C} (k : hom (J c) (T d)) (x : forall i, M i c) (i : I)
    : mbind relmodule_product k x i = mbind (M i) k (x i) := idpath.

  Definition relmodule_proj (i : I) : RelModuleMor relmodule_product (M i)
    := (fun c x => x i; fun c d k => idpath).

  Definition relmodule_tuple {N : RelModule T hset_precategory}
    (φ : forall i, RelModuleMor N (M i)) : RelModuleMor N relmodule_product.
  Proof.
    refine (fun c y i => (φ i).1 c y; _).
    intros c d k. apply path_forall. intro y. apply path_forall. intro i.
    exact (ap10 ((φ i).2 c d k) y).
  Defined. (* data: a module morphism, computed with *)

  Example relmodule_tuple_proj {N : RelModule T hset_precategory}
    (φ : forall i, RelModuleMor N (M i)) (i : I) (c : C) (y : N c)
    : (relmodule_proj i).1 c ((relmodule_tuple φ).1 c y) = (φ i).1 c y := idpath.

End Product.
