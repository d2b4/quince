(** Isomorphisms in a precategory. [IsIso f] carries an inverse and the
    two inverse laws; since hom-types are sets and an inverse is unique,
    it is a proposition, so an isomorphism [Iso a b] is determined by
    its morphism ([path_iso]). Identities, composites and inverses of
    isomorphisms, and [idtoiso], the isomorphism of a path between
    objects. An isomorphism of the opposite precategory is one of the
    precategory read backwards, with the same morphism.

    Translated from UniMath CategoryTheory.Core.Isos, its isomorphisms
    with an inverse ([is_z_isomorphism], [inverse_unique_precat],
    [isaprop_is_z_isomorphism], [z_iso], [z_iso_eq], [isaset_z_iso],
    [identity_z_iso], [z_iso_comp], [z_iso_inv_from_z_iso]), not its
    [is_iso], which asks precomposition to be an equivalence;
    CategoryTheory.opp_precat ([opp_z_iso], [z_iso_from_opp]); and
    CategoryTheory.Core.Univalence ([idtoiso], [eq_idtoiso_idtomor]);
    Benedikt Ahrens, Chris Kapulkin, Mike Shulman; into the Coq-HoTT
    foundation; records with named projections in place of sigma types,
    the inverse a field of [IsIso] as in the HoTT Book's definition
    9.1.2.

    Contents:
    1. [IsIso], a proposition
    2. The record [Iso]
    3. Identity, composition, inverse
    4. [idtoiso]
    5. Isomorphisms of the opposite

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Core.Isos (z_iso:
    identity, composite, inverse), opp_precat (opp_z_iso), Core.Univalence
    (idtoiso); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1917 upstream
    lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category.

(** * 1. [IsIso], a proposition *)

Record IsIso {C : PreCategory} {a b : C} (f : hom a b) := {
  iso_inv : hom b a ;
  iso_sect : cat_comp f iso_inv = cat_id a ;
  iso_retr : cat_comp iso_inv f = cat_id b }.

Arguments iso_inv {C a b f} _.
Arguments iso_sect {C a b f} _.
Arguments iso_retr {C a b f} _.

Definition issig_isiso {C : PreCategory} {a b : C} (f : hom a b)
  : {g : hom b a & {_ : cat_comp f g = cat_id a & cat_comp g f = cat_id b}} <~> IsIso f
  := ltac:(issig).

(** An inverse is unique. *)
Lemma iso_inv_unique {C : PreCategory} {a b : C} (f : hom a b) (s t : IsIso f)
  : iso_inv s = iso_inv t.
Proof.
  refine ((id_right (iso_inv s))^ @ _).
  refine (ap (cat_comp (iso_inv s)) (iso_sect t)^ @ _).
  refine (assoc _ _ _ @ _).
  refine (ap (fun w => cat_comp w (iso_inv t)) (iso_retr s) @ _).
  exact (id_left _).
Qed.

Global Instance ishprop_isiso {C : PreCategory} {a b : C} (f : hom a b) : IsHProp (IsIso f).
Proof.
  apply hprop_allpath. intros s t.
  apply ((equiv_ap' (issig_isiso f)^-1 s t)^-1).
  srapply path_sigma_hprop. exact (iso_inv_unique f s t).
Qed.

(** * 2. The record [Iso] *)

Record Iso {C : PreCategory} (a b : C) := {
  iso_mor :> hom a b ;
  iso_is_iso : IsIso iso_mor }.

Arguments iso_mor {C a b} _.
Arguments iso_is_iso {C a b} _.

Definition issig_iso {C : PreCategory} (a b : C) : {f : hom a b & IsIso f} <~> Iso a b
  := ltac:(issig).

Lemma path_iso {C : PreCategory} {a b : C} (s t : Iso a b) : iso_mor s = iso_mor t -> s = t.
Proof.
  intro e. apply ((equiv_ap' (issig_iso a b)^-1 s t)^-1).
  srapply path_sigma_hprop. exact e.
Qed.

Global Instance ishset_iso {C : PreCategory} (a b : C) : IsHSet (Iso a b).
Proof. exact (istrunc_equiv_istrunc _ (issig_iso a b)). Qed.

(** * 3. Identity, composition, inverse *)

Definition iso_id {C : PreCategory} (a : C) : Iso a a
  := Build_Iso C a a (cat_id a) (Build_IsIso C a a _ (cat_id a) (id_left _) (id_left _)).

Example iso_id_mor {C : PreCategory} (a : C) : iso_mor (iso_id a) = cat_id a := idpath.

Definition iso_comp {C : PreCategory} {a b c : C} (s : Iso a b) (t : Iso b c) : Iso a c.
Proof.
  refine (Build_Iso C a c (cat_comp (iso_mor s) (iso_mor t))
            (Build_IsIso C a c _ (cat_comp (iso_inv (iso_is_iso t)) (iso_inv (iso_is_iso s))) _ _)).
  - refine (assoc' _ _ _ @ _). refine (ap (cat_comp (iso_mor s)) (assoc _ _ _) @ _).
    refine (ap (fun w => cat_comp (iso_mor s) (cat_comp w (iso_inv (iso_is_iso s))))
              (iso_sect (iso_is_iso t)) @ _).
    refine (ap (cat_comp (iso_mor s)) (id_left _) @ _). exact (iso_sect (iso_is_iso s)).
  - refine (assoc' _ _ _ @ _). refine (ap (cat_comp (iso_inv (iso_is_iso t))) (assoc _ _ _) @ _).
    refine (ap (fun w => cat_comp (iso_inv (iso_is_iso t)) (cat_comp w (iso_mor t)))
              (iso_retr (iso_is_iso s)) @ _).
    refine (ap (cat_comp (iso_inv (iso_is_iso t))) (id_left _) @ _).
    exact (iso_retr (iso_is_iso t)).
Defined. (* data: its value is computed with *)

Definition iso_inverse {C : PreCategory} {a b : C} (s : Iso a b) : Iso b a
  := Build_Iso C b a (iso_inv (iso_is_iso s)) (Build_IsIso C b a _ (iso_mor s) (iso_retr (iso_is_iso s)) (iso_sect (iso_is_iso s))).

(** * 4. [idtoiso] *)

Definition idtoiso {C : PreCategory} {a b : C} (p : a = b) : Iso a b
  := match p with idpath => iso_id a end.

Lemma idtoiso_mor {C : PreCategory} {a b : C} (p : a = b) : iso_mor (idtoiso p) = idtomor p.
Proof. destruct p. reflexivity. Qed.

Example idtoiso_idpath {C : PreCategory} (a : C) : idtoiso (idpath a) = iso_id a := idpath.

(** * 5. Isomorphisms of the opposite *)

Definition iso_opposite {C : PreCategory} {a b : C} (s : Iso a b) : @Iso (opposite C) b a
  := Build_Iso (opposite C) b a (iso_mor s)
       (Build_IsIso (opposite C) b a _ (iso_inv (iso_is_iso s)) (iso_retr (iso_is_iso s)) (iso_sect (iso_is_iso s))).

Definition iso_of_opposite {C : PreCategory} {a b : C} (s : @Iso (opposite C) a b) : Iso b a
  := Build_Iso C b a (iso_mor s)
       (Build_IsIso C b a _ (iso_inv (iso_is_iso s)) (iso_retr (iso_is_iso s)) (iso_sect (iso_is_iso s))).

Example iso_of_opposite_mor {C : PreCategory} {a b : C} (s : Iso a b)
  : iso_mor (iso_of_opposite (iso_opposite s)) = iso_mor s := idpath.
