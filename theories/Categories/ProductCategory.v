(** The product of a family of precategories indexed by a type: an
    object picks an object of each, a morphism a morphism in each, and
    identities and composition are taken componentwise. The power [I ->
    C] is the product of the constant family; with [C] the sets it is
    the precategory of [I]-indexed families of sets, the setting of
    syntax over scopes in [TypeTheory/TermAlgebra]. Projections and
    families of functors act componentwise. The laws hold componentwise,
    so they need Funext.

    Translated from UniMath CategoryTheory.ProductCategory (sections
    dep_product_precategory and power_precategory, [family_functor],
    [pr_functor]); Anders Mörtberg, 2016; into the Coq-HoTT foundation,
    with the operation classes of [Category] in place of
    [precategory_data]. The delta and tuple functors and the equivalence
    of functors into a product are not ported.

    Contents:
    1. The product precategory
    2. The power precategory
    3. Projections and families of functors

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.ProductCategory
    (product_precategory, power_category, family_functor, pr_functor); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 207 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor.

(** * 1. The product precategory *)

Section Product.

  Context `{Funext} {I : Type} (C : I -> PreCategory).

  Local Definition ProductOb : Type := forall i, C i.

  #[local] Instance hom_product : Hom ProductOb := fun a b => forall i, hom (a i) (b i).
  #[local] Instance catid_product : CatId ProductOb := fun a i => cat_id (a i).
  #[local] Instance catcomp_product : CatComp ProductOb := fun a b c f g i => cat_comp (f i) (g i).

  #[local] Instance isprecategory_product : IsPreCategory ProductOb.
  Proof.
    snapply Build_IsPreCategory; intros; [exact _ |..]; apply path_forall; intro i.
    - exact (id_left _).
    - exact (id_right _).
    - exact (assoc _ _ _).
  Qed.

  Definition product_precategory : PreCategory := Build_PreCategory ProductOb _ _ _ _.

  Example product_precategory_comp (a b c : product_precategory) (f : hom a b) (g : hom b c)
    (i : I) : cat_comp f g i = cat_comp (f i) (g i)
    := idpath.

End Product.

(** * 2. The power precategory *)

Definition power_precategory `{Funext} (I : Type) (C : PreCategory) : PreCategory
  := product_precategory (fun _ : I => C).

(** In the [nat]-indexed families of sets, the identity at each index is
    the identity function. *)
Example power_hset_id `{Funext} (X : power_precategory nat hset_precategory) (n : nat)
  (x : X n) : cat_id X n x = x
  := idpath.

(** * 3. Projections and families of functors *)

Section Functors.

  Context `{Funext} {I : Type}.

  Definition pr_functor (C : I -> PreCategory) (i : I) : Functor (product_precategory C) (C i).
  Proof.
    snapply (Build_Functor (product_precategory C) (C i) (fun a => a i) (fun a b f => f i)).
    - intro a. reflexivity.
    - intros a b c f g. reflexivity.
  Defined. (* data: the Example below computes with it *)

  Example pr_functor_fmor (C : I -> PreCategory) (i : I) (a b : product_precategory C)
    (f : hom a b) : fmor (pr_functor C i) f = f i
    := idpath.

  Definition family_functor {C D : I -> PreCategory} (F : forall i, Functor (C i) (D i))
    : Functor (product_precategory C) (product_precategory D).
  Proof.
    snapply (Build_Functor (product_precategory C) (product_precategory D)
               (fun a i => F i (a i)) (fun a b f i => fmor (F i) (f i))).
    - intro a. apply path_forall. intro i. exact (fmor_id (F i) (a i)).
    - intros a b c f g. apply path_forall. intro i. exact (fmor_comp (F i) (f i) (g i)).
  Defined. (* data: the Example below computes with it *)

  Example family_functor_ob {C D : I -> PreCategory} (F : forall i, Functor (C i) (D i))
    (a : product_precategory C) (i : I) : family_functor F a i = F i (a i)
    := idpath.

End Functors.
