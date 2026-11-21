(** The precategory of sections of a functor [R : C -> D]: its objects
    are the functors [s : D -> C] with [R ∘ s] the identity, its
    morphisms the natural transformations between them. It is the full
    subcategory of the functor precategory over the family "is a section
    of [R]". Functors into a strict category form a set, so the sections
    of a functor between strict categories form a strict category.

    Re-proved from Coq-HoTT Categories.CategoryOfSections.Core
    ([SectionOfFunctor], [section_of_functor_sig'],
    [category_of_sections], [isstrict_category_of_sections]); Jason
    Gross. The precategory is [SigmaCategory.full_subcategory] of
    [FunctorCategory.functor_precategory], where Coq-HoTT builds it
    again from natural transformations, and a section is a dependent
    pair, where Coq-HoTT declares a record equivalent to it.

    Contents:
    1. Functors as a dependent tuple; functors into a strict category
    2. The precategory of sections

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.CategoryOfSections,
    CategoryOfSections.Core; commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    67 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory SigmaCategory
  StrictCategory.

(** * 1. Functors as a dependent tuple; functors into a strict category *)

Definition issig_functor (C D : PreCategory)
  : {fo : C -> D
     & {fm : forall a b : C, hom a b -> hom (fo a) (fo b)
        & {_ : forall a : C, fm a a (cat_id a) = cat_id (fo a)
           & forall (a b c : C) (f : hom a b) (g : hom b c),
               fm a c (cat_comp f g) = cat_comp (fm a b f) (fm b c g)}}}
    <~> Functor C D
  := ltac:(issig).

(** Functors into a strict category form a set. *)
Global Instance ishset_functor `{Funext} (C D : PreCategory) `{IsStrictCategory D}
  : IsHSet (Functor C D).
Proof. exact (istrunc_equiv_istrunc _ (issig_functor C D)). Qed.

(** * 2. The precategory of sections *)

Section Sections.

  Context `{Funext} {C D : PreCategory} (R : Functor C D).

  (** A section of [R] is a functor [s] back with [R ∘ s] the identity. *)
  Definition IsSectionOfFunctor (s : Functor D C) : Type
    := functor_compose s R = functor_identity D.

  Definition SectionOfFunctor : Type := sig IsSectionOfFunctor.

  (** The precategory of sections of [R] and natural transformations. *)
  Definition section_precategory : PreCategory
    := full_subcategory (functor_precategory D C) IsSectionOfFunctor.

  Example section_precategory_ob : cat_ob section_precategory = SectionOfFunctor := idpath.

  Example section_precategory_hom (s t : section_precategory)
    : hom s t = NatTrans s.1 t.1 := idpath.

  (** Between strict categories, the precategory of sections is strict. *)
  Global Instance isstrict_section_precategory `{IsStrictCategory C, IsStrictCategory D}
    : IsStrictCategory section_precategory.
  Proof. unfold section_precategory, full_subcategory, IsSectionOfFunctor. cbn. exact _. Qed.

End Sections.

(** The identity is a section of itself, by conversion. *)
Example section_identity `{Funext} (C : PreCategory)
  : SectionOfFunctor (functor_identity C)
  := (functor_identity C; idpath).
