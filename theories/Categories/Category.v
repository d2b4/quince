(** Precategories in the hierarchy's three kinds of declaration: the
    operation classes [Hom], [CatId] and [CatComp] over an explicit
    type of objects; the property class [IsPreCategory], hom-types that
    are sets with the unit and associativity laws, a proposition under
    Funext; the structure record [PreCategory]. Composition is written
    in diagrammatic order, [cat_comp f g] for f then g, as UniMath's
    [f · g]. The precategory induced along a map into the objects, a
    full subcategory when the map is an embedding. The opposite
    precategory, the precategory of a preorder and the precategory of
    sets are the examples.

    Translated from UniMath CategoryTheory.Core.Categories (precategory
    data, [is_precategory], [has_homsets], [id_left], [id_right],
    [assoc]; Benedikt Ahrens, Chris Kapulkin, Mike Shulman),
    CategoryTheory.opp_precat (the opposite; the same authors),
    CategoryTheory.Categories.HSET.Core ([HSET]; the same authors and
    Anders Mörtberg), CategoryTheory.Core.TransportMorphisms
    ([induced_precategory]) and CategoryTheory.Core.PosetCat
    ([poset_to_precategory], stated there for a poset; antisymmetry is
    not used, so here for any preorder) into the Coq-HoTT foundation;
    reproved onto operation and property classes in place of iterated
    sigma types, hom-sets a field of the class as in the HoTT Book's
    definition 9.1.1.

    Contents:
    1. Operation classes
    2. [IsPreCategory] and the record [PreCategory]
    3. Laws derived from the class
    4. The opposite precategory
    5. Induced precategories
    6. Examples: preorders, sets, the unit

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Core.Categories,
    opp_precat, Categories.HSET.Core, Core.PosetCat, Core.TransportMorphisms
    (induced_precategory, added 2026-10-21); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1474 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Orders OrderStructures.
Local Open Scope hierarchy_scope.

(** * 1. Operation classes *)

Class Hom (A : Type) := hom : A -> A -> Type.
Class CatId (A : Type) `{Hom A} := cat_id : forall a : A, hom a a.
Class CatComp (A : Type) `{Hom A} := cat_comp : forall {a b c : A}, hom a b -> hom b c -> hom a c.

Arguments cat_id {A _ _} a.
Arguments cat_comp {A _ _ a b c} f g.

(** * 2. [IsPreCategory] and the record [PreCategory] *)

Class IsPreCategory (A : Type) `{Hom A} `{!CatId A, !CatComp A} := {
  cat_homsets :: forall a b : A, IsHSet (hom a b) ;
  id_left : forall (a b : A) (f : hom a b), cat_comp (cat_id a) f = f ;
  id_right : forall (a b : A) (f : hom a b), cat_comp f (cat_id b) = f ;
  assoc : forall (a b c d : A) (f : hom a b) (g : hom b c) (h : hom c d),
    cat_comp f (cat_comp g h) = cat_comp (cat_comp f g) h }.

Arguments id_left {A _ _ _ _ a b} f.
Arguments id_right {A _ _ _ _ a b} f.
Arguments assoc {A _ _ _ _ a b c d} f g h.

Global Instance ishprop_isprecategory `{Funext} {A : Type} `{Hom A} `{!CatId A, !CatComp A}
  : IsHProp (IsPreCategory A).
Proof.
  apply hprop_allpath. intros [hs l r a] [hs' l' r' a'].
  destruct (path_ishprop hs hs'), (path_ishprop l l'), (path_ishprop r r'),
    (path_ishprop a a').
  reflexivity.
Qed.

Record PreCategory := {
  cat_ob :> Type ;
  cat_hom :: Hom cat_ob ;
  cat_idm :: CatId cat_ob ;
  cat_compm :: CatComp cat_ob ;
  cat_is_precategory :: IsPreCategory cat_ob }.

(** * 3. Laws derived from the class *)

Section Laws.

  Context {A : Type} `{IsPreCategory A}.

  Lemma assoc' {a b c d : A} (f : hom a b) (g : hom b c) (h : hom c d)
    : cat_comp (cat_comp f g) h = cat_comp f (cat_comp g h).
  Proof. exact (assoc f g h)^. Qed.

  Lemma assoc4 {a b c d e : A} (f : hom a b) (g : hom b c) (h : hom c d) (k : hom d e)
    : cat_comp (cat_comp (cat_comp f g) h) k = cat_comp f (cat_comp (cat_comp g h) k).
  Proof. rewrite (assoc' f g h). exact (assoc' f _ k). Qed.

  Lemma cancel_precomposition {a b c : A} (f : hom a b) (g g' : hom b c)
    : g = g' -> cat_comp f g = cat_comp f g'.
  Proof. intro p. exact (ap (cat_comp f) p). Qed.

  Lemma cancel_postcomposition {a b c : A} (f f' : hom a b) (g : hom b c)
    : f = f' -> cat_comp f g = cat_comp f' g.
  Proof. intro p. exact (ap (fun w => cat_comp w g) p). Qed.

  (** A morphism of a path between objects. *)
  Definition idtomor {a b : A} (p : a = b) : hom a b
    := match p with idpath => cat_id a end.

  Example idtomor_idpath (a : A) : idtomor (idpath a) = cat_id a := idpath.

End Laws.

(** * 4. The opposite precategory *)

Definition opposite (C : PreCategory) : PreCategory.
Proof.
  refine {| cat_ob := cat_ob C ; cat_hom := fun a b => @hom C _ b a ;
            cat_idm := fun a => @cat_id C _ _ a ;
            cat_compm := fun a b c (f : @hom C _ b a) (g : @hom C _ c b) => @cat_comp C _ _ c b a g f |}.
  snapply Build_IsPreCategory; cbn.
  - intros a b. exact (cat_homsets b a).
  - intros a b f. exact (@id_right C _ _ _ _ b a f).
  - intros a b f. exact (@id_left C _ _ _ _ b a f).
  - intros a b c d f g h. exact (@assoc' C _ _ _ _ d c b a h g f).
Defined. (* data: its value is computed with *)

Example opposite_comp (C : PreCategory) (a b c : C) (f : hom b a) (g : hom c b)
  : @cat_comp (opposite C) _ _ a b c f g = @cat_comp C _ _ c b a g f := idpath.

Lemma opposite_opposite_ob (C : PreCategory) : cat_ob (opposite (opposite C)) = cat_ob C.
Proof. reflexivity. Qed.

(** * 5. Induced precategories *)

(** The precategory induced along a map [j] into the objects of [C]:
    its objects are those of [X], its morphisms from [a] to [b] those
    of [C] from [j a] to [j b]. For an embedding [j] this is the full
    subcategory on the image. *)
Definition induced_precategory (C : PreCategory) {X : Type} (j : X -> C) : PreCategory.
Proof.
  refine {| cat_ob := X ; cat_hom := fun a b => @hom C _ (j a) (j b) ;
            cat_idm := fun a => @cat_id C _ _ (j a) ;
            cat_compm := fun a b c => @cat_comp C _ _ (j a) (j b) (j c) |}.
  snapply Build_IsPreCategory; cbn.
  - intros a b. exact (cat_homsets (j a) (j b)).
  - intros a b f. exact (@id_left C _ _ _ _ (j a) (j b) f).
  - intros a b f. exact (@id_right C _ _ _ _ (j a) (j b) f).
  - intros a b c d f g h. exact (@assoc C _ _ _ _ (j a) (j b) (j c) (j d) f g h).
Defined. (* data: its value is computed with *)

Example induced_precategory_comp (C : PreCategory) {X : Type} (j : X -> C) (a b c : X)
  (f : @hom C _ (j a) (j b)) (g : @hom C _ (j b) (j c))
  : @cat_comp (induced_precategory C j) _ _ a b c f g = cat_comp f g := idpath.

(** * 6. Examples: preorders, sets, the unit *)

(** A preorder is a precategory with at most one morphism between two
    objects. *)
Definition preorder_precategory (P : Preorder) : PreCategory.
Proof.
  refine {| cat_ob := preorder_carrier P ; cat_hom := @le P (preorder_order P) ;
            cat_idm := @preorder_reflexive P _ (preorder_is_preorder P) ;
            cat_compm := @preorder_transitive P _ (preorder_is_preorder P) |}.
  snapply Build_IsPreCategory; intros; [exact _ |..];
    exact (@path_ishprop _ (@preorder_mere _ _ (preorder_is_preorder P) _ _) _ _).
Defined. (* data: its value is computed with *)

Section Sets.

  Context `{Funext}.

  #[local] Instance hom_hset : Hom HSet := fun A B => A -> B.
  #[local] Instance catid_hset : CatId HSet := fun A => idmap.
  #[local] Instance catcomp_hset : CatComp HSet := fun A B C f g => g o f.

  #[local] Instance isprecategory_hset : IsPreCategory HSet.
  Proof.
    snapply Build_IsPreCategory; intros.
    - unfold hom, hom_hset. exact _.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.

  (** The precategory of sets and functions. *)
  Definition hset_precategory : PreCategory := Build_PreCategory HSet _ _ _ _.

  Example hset_precategory_comp (A B C : HSet) (f : A -> B) (g : B -> C)
    : @cat_comp hset_precategory _ _ A B C f g = g o f := idpath.

End Sets.

(** The one-object, one-morphism precategory. *)
Definition unit_precategory : PreCategory.
Proof.
  refine {| cat_ob := Unit ; cat_hom := fun _ _ => Unit ;
            cat_idm := fun _ => tt ; cat_compm := fun _ _ _ _ _ => tt |}.
  snapply Build_IsPreCategory; intros; [exact _ | by destruct f ..].
Defined. (* data: its value is computed with *)

Example unit_precategory_comp
  : @cat_comp unit_precategory _ _ tt tt tt tt tt = tt := idpath.
