(** Split comprehension categories. A comprehension category is split
    when the cleaving of its fibration is split. The comprehension
    category of a split type-category, over the fibration of elements
    of its presheaf of types, is split, and its fibration is discrete;
    so is the one of a standalone split type-category.

    Original, following Jacobs, "Categorical Logic and Type Theory"
    (1999), Definition 10.4.2 (p. 613): a comprehension category "is
    called split (or cloven) whenever the fibration cod ∘ P : E → B is
    split (or cloven)". Here a comprehension category of
    [ComprehensionCat] comes with its cleaving, so split is a property
    of that cleaving, [Categories/SplitFibration]'s [IsSplitCleaving].

    Contents:
    1. Split comprehension categories
    2. The comprehension category of a split type-category

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Fibration ElementsFibration SplitFibration
  ElementsDiscrete.
From Quince.TypeTheory Require Import TypeCategory ComprehensionCat ComprehensionTypeCat
  TypeCatStandalone.

(** * 1. Split comprehension categories *)

Definition IsSplitComprehension {B : PreCategory} (T : ComprehensionCat B) : Type
  := IsSplitCleaving (cc_p T) (cc_cleaving T).

(** A comprehension category whose fibration is discrete. *)
Definition IsDiscreteComprehension {B : PreCategory} (T : ComprehensionCat B) : Type
  := IsDiscreteFibration (cc_p T).

(** * 2. The comprehension category of a split type-category *)

Section TypeCat.

  Context `{Funext} {C : PreCategory}.

  Theorem issplit_comprehension_cat_typecat (T : SplitTypeCat C)
    : IsSplitComprehension (comprehension_cat_typecat T).
  Proof. exact (issplit_cleaving_elements_proj (ox_ty (stc_objext T))). Qed.

  Theorem isdiscrete_comprehension_cat_typecat (T : SplitTypeCat C)
    : IsDiscreteComprehension (comprehension_cat_typecat T).
  Proof. exact (isdiscrete_elements_proj (ox_ty (stc_objext T))). Qed.

  (** The comprehension category of a standalone split type-category. *)
  Definition comprehension_cat_standalone (S : TypeCatStandalone C) : ComprehensionCat C
    := comprehension_cat_typecat (equiv_standalone_regrouped S).

  Example comprehension_cat_standalone_ext (S : TypeCatStandalone C) (Γ : C) (A : sa_ty S Γ)
    : cs_ext (cc_str (comprehension_cat_standalone S)) (Γ; A) = sa_ext S Γ A := idpath.

  Corollary issplit_comprehension_cat_standalone (S : TypeCatStandalone C)
    : IsSplitComprehension (comprehension_cat_standalone S).
  Proof. exact (issplit_comprehension_cat_typecat _). Qed.

End TypeCat.
