(** Groupoids as precategories. A precategory is a groupoid when every
    morphism is an isomorphism; being one is a proposition. A 1-type [X]
    is the groupoid precategory with [X] as objects and paths as
    morphisms (the HoTT Book's example 9.1.16); it is univalent, and
    strict when [X] is a set, where it is the discrete category of
    [StrictCategory]. Inverting paths makes it isomorphic to its
    opposite, and under Univalence equal to it.

    Re-proved from Coq-HoTT Categories.GroupoidCategory.Core
    ([IsGroupoid], [trunc_isgroupoid], [groupoid_category],
    [isgroupoid_groupoid_category], [isstrict_groupoid_category]),
    Categories.GroupoidCategory.Morphisms ([isotoid],
    [iscategory_groupoid_category]) and Categories.GroupoidCategory.Dual
    ([path_groupoid_dual]); Jason Gross. Coq-HoTT proves the path to the
    opposite by univalence on each component of the precategory; here
    it is the isomorphism of precategories that inverts paths, sent to
    a path by [CategoryEquality.equiv_catiso_path]. The wild
    categories' [WildGroupoid.Is1Gpd] is the corresponding notion for
    wild categories, where inverses are data up to 2-cells.

    The HoTT Book: The Univalent Foundations Program, Homotopy Type
    Theory, first edition, online build, example 9.1.16, p. 312.

    Contents:
    1. Groupoids
    2. The groupoid precategory of a 1-type
    3. Self-duality

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.GroupoidCategory,
    GroupoidCategory.Core, .Morphisms, .Dual; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 139 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso Univalent
  CategoryIso CategoryEquality.

(** * 1. Groupoids *)

(** A precategory is a groupoid when every morphism is an isomorphism. *)
Class IsGroupoid (C : PreCategory) := isgroupoid : forall (a b : C) (f : hom a b), IsIso f.

Global Instance ishprop_isgroupoid `{Funext} (C : PreCategory) : IsHProp (IsGroupoid C).
Proof. unfold IsGroupoid. exact _. Qed.

(** * 2. The groupoid precategory of a 1-type *)

Section Groupoid.

  Context (X : Type) `{IsTrunc 1 X}.

  Local Definition GroupoidOb : Type := X.

  #[local] Instance hom_groupoid : Hom GroupoidOb := fun a b => a = b.
  #[local] Instance catid_groupoid : CatId GroupoidOb := fun a => idpath a.
  #[local] Instance catcomp_groupoid : CatComp GroupoidOb := fun a b c p q => p @ q.

  #[local] Instance isprecategory_groupoid : IsPreCategory GroupoidOb.
  Proof.
    snapply Build_IsPreCategory; cbn.
    - intros a b. exact _.
    - intros a b p. exact (concat_1p p).
    - intros a b p. exact (concat_p1 p).
    - intros a b c d p q r. exact (concat_p_pp p q r).
  Qed.

  Definition groupoid_precategory : PreCategory := Build_PreCategory GroupoidOb _ _ _ _.

  Example groupoid_precategory_comp (a b c : X) (p : a = b) (q : b = c)
    : @cat_comp groupoid_precategory _ _ a b c p q = p @ q := idpath.

  (** Every morphism is an isomorphism, with the inverse path as
      inverse. *)
  Definition groupoid_iso {a b : groupoid_precategory} (p : hom a b) : Iso a b
    := Build_Iso groupoid_precategory a b p
         (Build_IsIso groupoid_precategory a b p (p^ : @hom groupoid_precategory _ b a)
            (concat_pV p) (concat_Vp p)).

  Global Instance isgroupoid_groupoid_precategory : IsGroupoid groupoid_precategory
    := fun a b p => iso_is_iso (groupoid_iso p).

  Lemma idtomor_groupoid {a b : groupoid_precategory} (p : a = b) : idtomor p = p.
  Proof. destruct p. reflexivity. Qed.

  Theorem isunivalent_groupoid : IsUnivalent groupoid_precategory.
  Proof.
    intros a b.
    snapply (isequiv_adjointify _ (fun s : Iso a b => (iso_mor s : a = b))).
    - intro s. apply path_iso. exact (idtoiso_mor _ @ idtomor_groupoid _).
    - intro p. exact (idtoiso_mor p @ idtomor_groupoid p).
  Qed.

  (** The groupoid precategory of a set is strict. *)
  Lemma isstrict_groupoid `{IsHSet X} : IsHSet (cat_ob groupoid_precategory).
  Proof. exact _. Qed.

(** * 3. Self-duality *)

  (** Inverting paths, the identity on objects. *)
  Definition groupoid_opposite_functor
    : Functor (opposite groupoid_precategory) groupoid_precategory.
  Proof.
    snapply (Build_Functor (opposite groupoid_precategory) groupoid_precategory idmap
               (fun a b (p : b = a) => (p^ : @hom groupoid_precategory _ a b))).
    - intro a. reflexivity.
    - intros a b c p q. exact (inv_pp q p).
  Defined. (* data: its value is computed with *)

  Example groupoid_opposite_functor_fmor (a b : X) (p : b = a)
    : @fmor _ _ groupoid_opposite_functor a b p = p^ := idpath.

  Definition groupoid_opposite_catiso
    : Catiso (opposite groupoid_precategory) groupoid_precategory.
  Proof.
    snapply (Build_Catiso _ _ groupoid_opposite_functor).
    - intros a b. exact (isequiv_path_inverse b a).
    - exact (isequiv_idmap X).
  Defined. (* data: its value is computed with *)

  Theorem path_groupoid_opposite `{Univalence}
    : opposite groupoid_precategory = groupoid_precategory.
  Proof. exact (equiv_catiso_path _ _ groupoid_opposite_catiso). Qed.

End Groupoid.
