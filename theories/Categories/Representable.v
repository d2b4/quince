(** Representable presheaves. Under Funext, an element [u] of [X a],
    for a presheaf [X] on [C], is universal when every [v : X x] is
    [X f u] for exactly one [f : x -> a]; a representation of [X] is an
    object with a universal element. Its universal map sends [v] to
    that [f], and is the unique solution, with the identity at [u]. A
    universal element is exactly an initial object of the category of
    elements of [X]. A representation makes the transformation
    [g ↦ X g u] from the Yoneda presheaf of [a] an isomorphism of
    presheaves, two representations have isomorphic objects, and the
    Yoneda presheaf of [a] is represented by the identity of [a].

    Translated from UniMath CategoryTheory.RepresentableFunctors.Representation
    ([isUniversal], [Universal], [Representation], [universalMap],
    [universalMapProperty], [universalMapUniqueness],
    [universalMapIdentity], [Hom1_Representation],
    [Representation_to_z_iso]; the module names no author) into the Coq-HoTT
    foundation; the comparison with initial objects of the category of
    elements and the uniqueness of representations reproved through it.

    Contents:
    1. Universal elements and representations
    2. Initial objects of the category of elements
    3. Representations as isomorphisms and their uniqueness

    Layer: Categories.
    Dependencies: Category, Iso, Functor, NaturalTransformation,
    FullyFaithful, Terminal, Yoneda, Presheaf, Elements; Hierarchy
    Operations, Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Iso Functor NaturalTransformation FullyFaithful
  Terminal Yoneda Presheaf Elements.

Section Representable.

  Context `{Funext} {C : PreCategory} (X : Functor (opposite C) hset_precategory).

  (** * 1. Universal elements and representations *)

  Definition IsUniversal {a : C} (u : X a) : Type
    := forall x : C, IsEquiv (fun f : @hom C _ x a => @fmor _ _ X a x f u).

  Global Instance ishprop_isuniversal {a : C} (u : X a) : IsHProp (IsUniversal u).
  Proof. unfold IsUniversal. exact _. Defined.

  Record Representation := {
    rep_ob : C ;
    rep_el : X rep_ob ;
    rep_universal : IsUniversal rep_el }.

  Context (r : Representation).

  Definition rep_map {x : C} (v : X x) : hom x (rep_ob r)
    := @equiv_inv _ _ _ (rep_universal r x) v.

  Example rep_map_unfold {x : C} (v : X x)
    : rep_map v = @equiv_inv _ _ _ (rep_universal r x) v := idpath.

  Lemma rep_map_el {x : C} (v : X x) : @fmor _ _ X _ x (rep_map v) (rep_el r) = v.
  Proof. exact (@eisretr _ _ _ (rep_universal r x) v). Defined.

  Lemma rep_map_unique {x : C} (v : X x) (f : hom x (rep_ob r))
    : @fmor _ _ X _ x f (rep_el r) = v -> f = rep_map v.
  Proof.
    intro e. refine ((@eissect _ _ _ (rep_universal r x) f)^ @ _).
    exact (ap (@equiv_inv _ _ _ (rep_universal r x)) e).
  Qed.

  Lemma rep_map_id : rep_map (rep_el r) = cat_id (rep_ob r).
  Proof. symmetry. apply rep_map_unique. exact (ap10 (fmor_id X _) _). Qed.

End Representable.

Arguments rep_ob {H C X} r.
Arguments rep_el {H C X} r.
Arguments rep_universal {H C X} r x.

(** * 2. Initial objects of the category of elements *)

Theorem universal_initial `{Funext} {C : PreCategory} (X : Functor (opposite C) hset_precategory)
  (a : C) (u : X a) : IsUniversal X u <~> IsInitial (C := elements X) (a; u).
Proof.
  apply equiv_iff_hprop.
  - intros U [x v]. exact (@contr_map_isequiv _ _ _ (U x) v).
  - intros I x. apply isequiv_contr_map. intro v. exact (I (x; v)).
Defined.

(** * 3. Representations as isomorphisms and their uniqueness *)

Section Uniqueness.

  Context `{Funext} {C : PreCategory} {X : Functor (opposite C) hset_precategory}.

  Definition representation_iso (r : Representation X)
    : Iso (C := presheaf_precategory C) (yoneda_obj C (rep_ob r)) X
    := iso_functor_hset_pointwise (yoneda_inv C X (rep_ob r) (rep_el r)) (rep_universal r).

  Example representation_iso_component (r : Representation X) (x : C) (g : hom x (rep_ob r))
    : iso_mor (representation_iso r) x g = @fmor _ _ X _ x g (rep_el r) := idpath.

  (** An isomorphism of the opposite precategory, read in [C]. *)
  Definition iso_unop {a b : C} (s : Iso (C := opposite C) a b) : Iso b a
    := Build_Iso C b a (iso_mor s)
         (Build_IsIso C b a _ (iso_inv (iso_is_iso s)) (iso_retr (iso_is_iso s))
            (iso_sect (iso_is_iso s))).

  Example iso_unop_mor {a b : C} (s : Iso (C := opposite C) a b) : iso_mor (iso_unop s) = iso_mor s
    := idpath.

  Definition iso_representation (r r' : Representation X) : Iso (rep_ob r) (rep_ob r')
    := iso_unop (functor_on_iso (elements_forget X)
         (iso_initial (C := elements X) (i := (rep_ob r'; rep_el r')) (i' := (rep_ob r; rep_el r))
            (universal_initial X _ _ (rep_universal r')) (universal_initial X _ _ (rep_universal r)))).

End Uniqueness.

(** The Yoneda presheaf of [a] is represented by the identity of [a]. *)
Definition yoneda_representation `{Funext} {C : PreCategory} (a : C)
  : Representation (yoneda_obj C a)
  := Build_Representation (yoneda_obj C a) a (cat_id a)
       (fun x => isequiv_adjointify _ idmap (fun g => id_right g) (fun g => id_right g)).

Example yoneda_representation_map `{Funext} {C : PreCategory} (a x : C) (g : hom x a)
  : rep_map _ (yoneda_representation a) (x := x) g = g := idpath.
