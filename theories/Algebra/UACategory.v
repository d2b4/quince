(** The precategory of algebras. For a signature [σ], the algebras and
    their homomorphisms form a precategory, the homomorphisms being a
    set. Its isomorphisms are exactly the isomorphisms of algebras, the
    homomorphisms whose maps are equivalences, and under [Univalence]
    the precategory is univalent: [idtoiso] is the equivalence of paths
    and isomorphisms of [UAIsomorphic], read through that
    correspondence.

    Re-proved from Coq-HoTT Classes.categories.ua_category
    ([precategory_algebra], [catiso_to_uaiso], [uaiso_to_catiso],
    [isequiv_catiso_to_uaiso], [path_idtoiso_isomorphic_id],
    [iscategory_algebra], [category_algebra]; the module names no
    author), onto Quince's [PreCategory] of Categories/Category, whose
    composition is written in diagrammatic order. Every algebra of
    [UAlgebra] has set carriers, so the objects are all algebras.

    Contents:
    1. The precategory [ualgebra_precategory]
    2. Isomorphisms are isomorphisms of algebras
    3. Univalence

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Classes.categories.ua_category; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 82 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Iso Univalent.
From Quince.Algebra Require Import UAlgebra UAHom UASubalgebra UAIsomorphic.

Section UACategory.

  Context `{Funext} (σ : Signature).

  (** * 1. The precategory [ualgebra_precategory] *)

  #[local] Instance hom_ualgebra : Hom (UAlgebra σ) := fun A B => UAHom A B.
  #[local] Instance catid_ualgebra : CatId (UAlgebra σ) := fun A => uahom_id A.
  #[local] Instance catcomp_ualgebra : CatComp (UAlgebra σ) := fun A B C f g => uahom_compose g f.

  #[local] Instance isprecategory_ualgebra : IsPreCategory (UAlgebra σ).
  Proof.
    snapply Build_IsPreCategory.
    - intros A B. exact (ishset_uahom A B).
    - intros A B f. exact (uahom_compose_id_r f).
    - intros A B f. exact (uahom_compose_id_l f).
    - intros A B C D f g h. exact (uahom_compose_assoc h g f).
  Qed.

  Definition ualgebra_precategory : PreCategory := Build_PreCategory (UAlgebra σ) _ _ _ _.

  Example ualgebra_precategory_comp (A B C : UAlgebra σ) (f : UAHom A B) (g : UAHom B C)
    (s : ua_sort σ) (x : A s)
    : uahom_map (@cat_comp ualgebra_precategory _ _ A B C f g) s x = g s (f s x) := idpath.

  (** * 2. Isomorphisms are isomorphisms of algebras *)

  Definition uaiso_of_iso {A B : ualgebra_precategory} (i : Iso A B) : UAIsomorphic A B.
  Proof.
    snapply (Build_UAIsomorphic (uahom_map (iso_mor i))).
    snapply Build_IsUAIso; [exact _ |]. intro s.
    snapply (isequiv_adjointify _ (uahom_map (iso_inv (iso_is_iso i)) s)).
    - exact (apD10_uahom (iso_retr (iso_is_iso i)) s).
    - exact (apD10_uahom (iso_sect (iso_is_iso i)) s).
  Defined. (* data: its maps are computed with *)

  Definition iso_of_uaiso {A B : ualgebra_precategory} (F : UAIsomorphic A B) : Iso A B.
  Proof.
    refine (Build_Iso ualgebra_precategory A B (Build_UAHom (uaiso_map F))
              (Build_IsIso ualgebra_precategory A B _ (Build_UAHom (fun s => (F s)^-1)) _ _));
      apply path_uahom; funext s x; cbn.
    - apply eissect.
    - apply eisretr.
  Defined. (* data: its morphisms are computed with *)

  Theorem equiv_iso_uaiso (A B : ualgebra_precategory) : Iso A B <~> UAIsomorphic A B.
  Proof.
    snapply (equiv_adjointify uaiso_of_iso iso_of_uaiso).
    - intro F. by apply path_uaisomorphic.
    - intro i. apply path_iso. by apply path_uahom.
  Defined. (* data: an equivalence, whose map is uaiso_of_iso *)

  Example uaiso_of_iso_id (A : ualgebra_precategory) (s : ua_sort σ) (x : A s)
    : uaiso_of_iso (iso_id A) s x = x := idpath.

  Example iso_of_uaiso_id (A : ualgebra_precategory)
    : iso_mor (iso_of_uaiso (uaiso_id A)) = cat_id A := idpath.

End UACategory.

(** * 3. Univalence *)

Section Univalent.

  Context `{Univalence} (σ : Signature).

  Lemma uaiso_of_iso_idtoiso {A B : ualgebra_precategory σ} (p : A = B)
    : uaiso_of_iso σ (idtoiso p) = uaiso_of_path p.
  Proof. destruct p. by apply path_uaisomorphic. Qed.

  (** [idtoiso] is the equivalence of paths and isomorphisms of
      algebras, followed by that of isomorphisms of algebras and of the
      precategory. *)
  Theorem isunivalent_ualgebra : IsUnivalent (ualgebra_precategory σ).
  Proof.
    intros A B.
    refine (isequiv_homotopic ((equiv_iso_uaiso σ A B)^-1 o @uaiso_of_path σ A B) _).
    intro p. apply moveR_equiv_V. symmetry. exact (uaiso_of_iso_idtoiso p).
  Defined. (* data: the equivalence of paths and isomorphisms *)

  Definition ualgebra_univalent_category : UnivalentCategory
    := Build_UnivalentCategory (ualgebra_precategory σ) isunivalent_ualgebra.

  Example ualgebra_univalent_category_ob : cat_ob ualgebra_univalent_category = UAlgebra σ
    := idpath.

End Univalent.
