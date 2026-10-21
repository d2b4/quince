(** Isomorphisms of precategories. A functor is an isomorphism of
    precategories when it is fully faithful and an equivalence on
    objects. The identity is one. An isomorphism is split essentially
    surjective, the preimage of [b] being [F⁻¹ b] with the isomorphism
    of the path [F (F⁻¹ b) = b], so it is an adjoint equivalence.
    Between univalent categories the converse holds: the unit and
    counit of an adjoint equivalence are isomorphisms, hence paths
    [G (F a) = a] and [F (G b) = b], so [F] is an equivalence on
    objects and the adjoint equivalence an isomorphism.

    Translated from UniMath CategoryTheory.catiso ([is_catiso],
    [catiso], [identity_catiso], [catiso_ob_weq],
    [adj_equivalence_of_cats_to_cat_iso]; the module names no author)
    and Equivalences.Core
    ([adj_equiv_of_cats_is_weq_of_objects]; Benedikt Ahrens, Chris
    Kapulkin, Mike Shulman) into the Coq-HoTT foundation; reproved onto
    the record of Functor, the equivalence on objects from [isotoid] of
    the unit and counit rather than from univalence of functor
    categories.

    Contents:
    1. The record [Catiso]
    2. Isomorphisms are adjoint equivalences
    3. Between univalent categories, adjoint equivalences are
       isomorphisms

    Layer: Categories.
    Dependencies: Category, Functor, Iso, Univalent, FullyFaithful,
    Equivalence, EquivalenceFromFF; Hierarchy Operations, Notations;
    HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Iso Univalent FullyFaithful Equivalence
  EquivalenceFromFF.

(** * 1. The record [Catiso] *)

Record Catiso (C D : PreCategory) := {
  catiso_functor :> Functor C D ;
  catiso_ff : fully_faithful catiso_functor ;
  catiso_ob : IsEquiv (fobj catiso_functor) }.

Arguments catiso_functor {C D} _.
Arguments catiso_ff {C D} _ _ _.
Arguments catiso_ob {C D} _.

Definition catiso_id (C : PreCategory) : Catiso C C
  := Build_Catiso C C (functor_identity C) (identity_fully_faithful C) (isequiv_idmap _).

Example catiso_id_fobj (C : PreCategory) (a : C) : catiso_id C a = a := idpath.

Definition catiso_ob_equiv {C D : PreCategory} (F : Catiso C D) : C <~> D
  := Build_Equiv _ _ (fobj F) (catiso_ob F).

Definition catiso_hom_equiv {C D : PreCategory} (F : Catiso C D) (a b : C)
  : hom a b <~> hom (F a) (F b)
  := Build_Equiv _ _ (@fmor C D F a b) (catiso_ff F a b).

(** * 2. Isomorphisms are adjoint equivalences *)

Definition catiso_split_essentially_surjective {C D : PreCategory} (F : Catiso C D)
  : split_essentially_surjective F
  := fun b => ((catiso_ob_equiv F)^-1 b; idtoiso (eisretr (catiso_ob_equiv F) b)).

Definition catiso_adj_equivalence {C D : PreCategory} (F : Catiso C D) : AdjEquivalence F
  := rad_adj_equivalence (catiso_ff F) (catiso_split_essentially_surjective F).

Example catiso_id_adj_equivalence_ob (C : PreCategory) (b : C)
  : ae_inv (catiso_adj_equivalence (catiso_id C)) b = b := idpath.

(** * 3. Between univalent categories, adjoint equivalences are
    isomorphisms *)

Section Univalent.

  Context {C D : PreCategory} (UC : IsUnivalent C) (UD : IsUnivalent D)
    {F : Functor C D} (E : AdjEquivalence F).

  Lemma isequiv_fobj_adj_equivalence : IsEquiv (fobj F).
  Proof.
    exact (isequiv_adjointify (fobj F) (fobj (ae_inv E))
             (fun d => isotoid UD (ae_counit E d)) (fun c => (isotoid UC (ae_unit E c))^)).
  Defined. (* data: the inverse, which the examples of catiso_id reduce *)

  Definition adj_equivalence_catiso : Catiso C D
    := Build_Catiso C D F (ae_fully_faithful E) isequiv_fobj_adj_equivalence.

  Example adj_equivalence_catiso_functor : catiso_functor adj_equivalence_catiso = F := idpath.

End Univalent.
