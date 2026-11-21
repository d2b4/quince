(** Univalent categories. A precategory is univalent when [idtoiso] is
    an equivalence on every pair of objects; this is a proposition under
    Funext, and its inverse is [isotoid]. A partial order gives a
    univalent category, since both paths and isomorphisms between two
    elements are propositions and each gives the other; and under
    Univalence the precategory of sets is univalent, an isomorphism of
    sets being an equivalence and an equivalence of sets a path.

    Translated from UniMath CategoryTheory.Core.Univalence
    ([is_univalent], [isaprop_is_univalent], [univalent_category],
    [isotoid]; Benedikt Ahrens, Chris Kapulkin, Mike Shulman),
    CategoryTheory.Core.PosetCat (univalence of a poset category) and
    CategoryTheory.Categories.HSET.Univalence ([is_univalent_HSET])
    into the Coq-HoTT foundation; the kernel's
    [equiv_path_trunctype] supplies univalence for sets.

    Contents:
    1. [IsUnivalent] and [isotoid]
    2. Partial orders
    3. Sets

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Core.Univalence,
    Core.PosetCat, Categories.HSET.Univalence; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 680 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Universes.HSet Universes.TruncType.
From Quince.Hierarchy Require Import Operations Orders OrderStructures.
From Quince.Categories Require Import Category Iso.
Local Open Scope hierarchy_scope.

(** * 1. [IsUnivalent] and [isotoid] *)

Definition IsUnivalent (C : PreCategory) : Type := forall a b : C, IsEquiv (@idtoiso C a b).

Global Instance ishprop_isunivalent `{Funext} (C : PreCategory) : IsHProp (IsUnivalent C).
Proof. unfold IsUnivalent. exact _. Qed.

Definition isotoid {C : PreCategory} (U : IsUnivalent C) {a b : C} : Iso a b -> a = b
  := @equiv_inv _ _ (@idtoiso C a b) (U a b).

Lemma idtoiso_isotoid {C : PreCategory} (U : IsUnivalent C) {a b : C} (s : Iso a b)
  : idtoiso (isotoid U s) = s.
Proof. exact (@eisretr _ _ _ (U a b) s). Qed.

Record UnivalentCategory := {
  uc_precategory :> PreCategory ;
  uc_univalent : IsUnivalent uc_precategory }.

(** * 2. Partial orders *)

Definition poset_preorder (P : Poset) : Preorder
  := Build_Preorder (poset_carrier P) (poset_order P)
       (@partial_order_preorder _ _ (poset_is_partial_order P)).

Lemma isunivalent_poset (P : Poset) : IsUnivalent (preorder_precategory (poset_preorder P)).
Proof.
  intros a b.
  pose proof (@partial_order_preorder _ _ (poset_is_partial_order P)) as pre.
  assert (hs : IsHSet (poset_carrier P)).
  { refine (@ishset_hrel_subpaths _ (fun x y => prod (@le _ (poset_order P) x y)
                                                   (@le _ (poset_order P) y x))
              (fun x => (preorder_reflexive x, preorder_reflexive x)) _ _).
    intros x y [p q]. exact (partial_order_antisymmetric (IsPartialOrder := poset_is_partial_order P)
                               x y p q). }
  assert (hi : IsHProp (@Iso (preorder_precategory (poset_preorder P)) a b)).
  { apply hprop_allpath. intros s t. apply path_iso.
    exact (@path_ishprop _ (preorder_mere (IsPreOrder := pre) a b) _ _). }
  refine (isequiv_iff_hprop _ _).
  intro s. exact (partial_order_antisymmetric (IsPartialOrder := poset_is_partial_order P)
                    a b (iso_mor s) (iso_inv (iso_is_iso s))).
Qed.

Definition poset_univalent_category (P : Poset) : UnivalentCategory
  := Build_UnivalentCategory _ (isunivalent_poset P).

(** * 3. Sets *)

Section Sets.

  Context `{Univalence}.

  Definition iso_of_equiv {A B : HSet} (e : A <~> B) : @Iso hset_precategory A B.
  Proof.
    refine (Build_Iso hset_precategory A B (e : A -> B)
              (Build_IsIso hset_precategory A B _ (e^-1 : B -> A) _ _)).
    - exact (path_forall _ _ (eissect e)).
    - exact (path_forall _ _ (eisretr e)).
  Defined. (* data: its value is computed with *)

  Definition equiv_of_iso {A B : HSet} (s : @Iso hset_precategory A B) : A <~> B.
  Proof.
    refine (equiv_adjointify (iso_mor s : A -> B) (iso_inv (iso_is_iso s) : B -> A) _ _).
    - exact (apD10 (iso_retr (iso_is_iso s))).
    - exact (apD10 (iso_sect (iso_is_iso s))).
  Defined. (* data: its value is computed with *)

  Definition equiv_iso_equiv (A B : HSet) : @Iso hset_precategory A B <~> (A <~> B).
  Proof.
    refine (equiv_adjointify equiv_of_iso iso_of_equiv _ _).
    - intro e. apply path_equiv. reflexivity.
    - intro s. apply path_iso. reflexivity.
  Defined. (* data: its value is computed with *)

  Lemma idtoiso_hset (A B : HSet) (p : A = B)
    : idtoiso (C := hset_precategory) p = iso_of_equiv ((equiv_path_trunctype A B)^-1 p).
  Proof. destruct p. apply path_iso. reflexivity. Qed.

  Theorem isunivalent_hset : IsUnivalent hset_precategory.
  Proof.
    intros A B.
    refine (isequiv_homotopic ((equiv_iso_equiv A B)^-1 o (equiv_path_trunctype A B)^-1) _).
    intro p. exact (idtoiso_hset A B p)^.
  Qed.

  Definition hset_univalent_category : UnivalentCategory
    := Build_UnivalentCategory hset_precategory isunivalent_hset.

End Sets.

Example isotoid_example (P : Poset) (a : poset_carrier P)
  : isotoid (isunivalent_poset P) (iso_id (C := preorder_precategory (poset_preorder P)) a)
    = idpath a
  := @eissect _ _ _ (isunivalent_poset P a a) idpath.
