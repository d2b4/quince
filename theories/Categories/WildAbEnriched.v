(** Homomorphisms of 0-groupoid abelian groups, and wild categories
    enriched in abelian groups. A homomorphism is a 0-functor that
    preserves addition up to a morphism; it then preserves zero,
    negation and subtraction. An enriched category is a wild
    1-category whose hom-types are 0-groupoid abelian groups, with composition a
    homomorphism in each variable. Composition then preserves zero,
    negatives and differences on either side. A preadditive precategory
    of section 7, with paths as its 2-cells, is one, so the results here
    apply to it.

    Composition is diagrammatic, as in [WildCore]: [cat_comp g f] is
    [g] then [f], where Coq-HoTT writes [f $o g].

    Re-proved from Coq-HoTT WildCat.AbEnriched ([IsGroupHom_0gpd],
    [grp_homo_unit_0gpd], [grp_homo_inv_0gpd], [grp_homo_op_inv_0gpd],
    [IsAbEnriched],
    [postcomp_op], [precomp_op], [postcomp_zero], [precomp_zero],
    [postcomp_inv], [precomp_inv], [postcomp_op_inv], [precomp_op_inv];
    the module names no author). The preadditive precategories are
    Quince's own example.

    Contents:
    1. Homomorphisms of 0-groupoid abelian groups
    2. Wild categories enriched in abelian groups
    3. Composition with sums, zero and negatives
    4. Preadditive precategories

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.AbEnriched (`IsGroupHom_0gpd`,
    `IsAbEnriched`, composition with sums, zero and negatives); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 344 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category WildCore WildPaths WildBifunctor WildPreCategory
  Preadditive WildAbGroup0Gpd.

Local Open Scope wild_scope.
Local Open Scope hierarchy_scope.

(** * 1. Homomorphisms of 0-groupoid abelian groups *)

Section Homomorphism.

  Context {A B : Type} `{IsAbGroup_0gpd A} `{IsAbGroup_0gpd B}.

  (** A homomorphism is a 0-functor that preserves addition up to a
      morphism. *)
  Class IsGroupHom_0gpd (f : A -> B) `{!Is0Functor f}
    := grp_homo_op_0gpd : forall a a' : A, f (a + a') $== f a + f a'.

  (** It then preserves zero and negation. *)
  Definition grp_homo_unit_0gpd (f : A -> B) `{IsGroupHom_0gpd f} : f 0 $== 0
    := cancelL_0gpd (f 0) _ _
         ((grp_homo_op_0gpd 0 0)^$ $@ fmap f (unit_l_0gpd 0) $@ (unit_r_0gpd (f 0))^$).

  Definition grp_homo_inv_0gpd (f : A -> B) `{IsGroupHom_0gpd f} (a : A)
    : f (- a) $== - f a
    := cancelL_0gpd (f a) _ _
         ((grp_homo_op_0gpd a (- a))^$ $@ fmap f (neg_r_0gpd a)
            $@ grp_homo_unit_0gpd f $@ (neg_r_0gpd (f a))^$).

  Definition grp_homo_op_inv_0gpd (f : A -> B) `{IsGroupHom_0gpd f} (a b : A)
    : f (a - b) $== f a - f b
    := grp_homo_op_0gpd a (- b) $@ fmap01 plus (f a) (grp_homo_inv_0gpd f b).

End Homomorphism.

(** The identity is a homomorphism, by the identity 2-cell. *)
Example isgrouphom_0gpd_idmap {A : Type} `{IsAbGroup_0gpd A}
  : IsGroupHom_0gpd (fun a : A => a)
  := fun a a' => cat_id (a + a').

(** * 2. Wild categories enriched in abelian groups *)

Class IsAbEnriched (A : Type) `{Is1Cat A} := {
  abgroup_abenriched :: forall a b : A, IsAbGroup_0gpd (hom a b) ;
  isgrouphom_postcomp_abenriched
    :: forall (a b c : A) (g : hom b c), IsGroupHom_0gpd (cat_postcomp a g) ;
  isgrouphom_precomp_abenriched
    :: forall (a b c : A) (f : hom a b), IsGroupHom_0gpd (cat_precomp c f) }.

(** * 3. Composition with sums, zero and negatives *)

Section AbEnriched.

  Context {A : Type} `{IsAbEnriched A}.

  Definition postcomp_op {B C D : A} (f : hom C D) (g h : hom B C)
    : cat_comp (g + h) f $== cat_comp g f + cat_comp h f
    := grp_homo_op_0gpd (f := cat_postcomp B f) g h.

  Definition precomp_op {B C D : A} (f : hom B C) (g h : hom C D)
    : cat_comp f (g + h) $== cat_comp f g + cat_comp f h
    := grp_homo_op_0gpd (f := cat_precomp D f) g h.

  Definition postcomp_zero {B C D : A} (f : hom C D)
    : cat_comp (0 : hom B C) f $== 0
    := grp_homo_unit_0gpd (cat_postcomp B f).

  Definition precomp_zero {B C D : A} (f : hom B C)
    : cat_comp f (0 : hom C D) $== 0
    := grp_homo_unit_0gpd (cat_precomp D f).

  Definition postcomp_inv {B C D : A} (f : hom C D) (g : hom B C)
    : cat_comp (- g) f $== - cat_comp g f
    := grp_homo_inv_0gpd (cat_postcomp B f) g.

  Definition precomp_inv {B C D : A} (f : hom B C) (g : hom C D)
    : cat_comp f (- g) $== - cat_comp f g
    := grp_homo_inv_0gpd (cat_precomp D f) g.

  Definition postcomp_op_inv {B C D : A} (f : hom C D) (g h : hom B C)
    : cat_comp (g - h) f $== cat_comp g f - cat_comp h f
    := grp_homo_op_inv_0gpd (cat_postcomp B f) g h.

  Definition precomp_op_inv {B C D : A} (f : hom B C) (g h : hom C D)
    : cat_comp f (g - h) $== cat_comp f g - cat_comp f h
    := grp_homo_op_inv_0gpd (cat_precomp D f) g h.

End AbEnriched.

(** * 4. Preadditive precategories *)

(** A preadditive precategory, with paths as 2-cells, is enriched in
    abelian groups: each hom-set is an abelian group with paths, and
    composition is additive in each variable. *)
Section Preadditive.

  Local Existing Instances is2graph_paths is1cat_isprecategory.

  Context (P : Preadditive).

  Global Instance isabenriched_preadditive : IsAbEnriched P.
  Proof.
    snapply Build_IsAbEnriched.
    - intros a b; exact (isabgroup_0gpd_paths (pa_add P a b) (pa_zero P a b) (pa_neg P a b)).
    - intros a b c g f f'; exact (comp_add_r f f' g).
    - intros a b c f g g'; exact (comp_add_l f g g').
  Defined. (* data: an enrichment, computed with *)

  Example isabenriched_preadditive_plus {a b : P} (f g : hom a b)
    : f + g = pa_add P a b f g
    := idpath.

End Preadditive.
