(** Natural transformations between functors: the record [NatTrans] of
    components and naturality, with named projections. Naturality is a
    proposition because hom-types are sets, so under Funext two
    transformations are equal when their components are
    ([path_nattrans]) and transformations form a set. The identity,
    vertical composition and whiskering on either side.

    Translated from UniMath CategoryTheory.Core.NaturalTransformations
    ([nat_trans], [isaprop_is_nat_trans], [isaset_nat_trans],
    [nat_trans_eq], [nat_trans_id], [nat_trans_comp]; Benedikt Ahrens,
    Chris Kapulkin, Mike Shulman) and CategoryTheory.whiskering
    ([pre_whisker], [post_whisker]; the same authors) into the Coq-HoTT
    foundation; a record with named projections in place of a sigma
    type, related to the sigma type once by [issig].

    Contents:
    1. The record [NatTrans]
    2. Paths between natural transformations
    3. Identity and vertical composition
    4. Whiskering

    Layer: Categories.

    Provenance: UniMath; module
    UniMath.CategoryTheory.Core.NaturalTransformations, whiskering; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1016 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor.

(** * 1. The record [NatTrans] *)

Record NatTrans {C D : PreCategory} (F G : Functor C D) := {
  nt_component :> forall a : C, hom (F a) (G a) ;
  nt_natural : forall (a b : C) (f : hom a b),
    cat_comp (fmor F f) (nt_component b) = cat_comp (nt_component a) (fmor G f) }.

Arguments nt_component {C D F G} _ _.
Arguments nt_natural {C D F G} _ {a b} _.

(** * 2. Paths between natural transformations *)

Definition issig_nattrans {C D : PreCategory} (F G : Functor C D)
  : {c : forall a : C, hom (F a) (G a)
     & forall (a b : C) (f : hom a b), cat_comp (fmor F f) (c b) = cat_comp (c a) (fmor G f)}
    <~> NatTrans F G
  := ltac:(issig).

Section Paths.

  Context `{Funext} {C D : PreCategory} {F G : Functor C D}.

  Lemma path_nattrans (s t : NatTrans F G) : (forall a, s a = t a) -> s = t.
  Proof.
    intro h.
    apply ((equiv_ap' (issig_nattrans F G)^-1 s t)^-1).
    apply path_sigma_hprop. exact (path_forall _ _ h).
  Qed.

  Global Instance ishset_nattrans : IsHSet (NatTrans F G).
  Proof. exact (istrunc_equiv_istrunc _ (issig_nattrans F G)). Qed.

End Paths.

(** * 3. Identity and vertical composition *)

Definition nattrans_id {C D : PreCategory} (F : Functor C D) : NatTrans F F.
Proof.
  srapply (Build_NatTrans C D F F (fun a => cat_id (F a))).
  intros a b f. exact (id_right _ @ (id_left _)^).
Defined. (* data: its value is computed with *)

Example nattrans_id_component {C D : PreCategory} (F : Functor C D) (a : C)
  : nattrans_id F a = cat_id (F a) := idpath.

Definition nattrans_comp {C D : PreCategory} {F G H : Functor C D}
  (s : NatTrans F G) (t : NatTrans G H) : NatTrans F H.
Proof.
  srapply (Build_NatTrans C D F H (fun a => cat_comp (s a) (t a))).
  intros a b f.
  refine (assoc _ _ _ @ _).
  refine (ap (fun w => cat_comp w (t b)) (nt_natural s f) @ _).
  refine (assoc' _ _ _ @ _).
  refine (ap (cat_comp (s a)) (nt_natural t f) @ _).
  exact (assoc _ _ _).
Defined. (* data: its value is computed with *)

Example nattrans_comp_component {C D : PreCategory} {F G H : Functor C D}
  (s : NatTrans F G) (t : NatTrans G H) (a : C)
  : nattrans_comp s t a = cat_comp (s a) (t a) := idpath.

(** * 4. Whiskering *)

(** [F] followed by [s] : G => H. *)
Definition pre_whisker {B C D : PreCategory} (F : Functor B C) {G H : Functor C D}
  (s : NatTrans G H) : NatTrans (functor_compose F G) (functor_compose F H).
Proof.
  srapply (Build_NatTrans B D (functor_compose F G) (functor_compose F H) (fun a => s (F a))).
  intros a b f. exact (nt_natural s (fmor F f)).
Defined. (* data: its value is computed with *)

(** [s] : F => G followed by [H]. *)
Definition post_whisker {B C D : PreCategory} {F G : Functor B C}
  (s : NatTrans F G) (H : Functor C D) : NatTrans (functor_compose F H) (functor_compose G H).
Proof.
  srapply (Build_NatTrans B D (functor_compose F H) (functor_compose G H)
             (fun a => fmor H (s a))).
  intros a b f. cbn.
  exact ((fmor_comp H _ _)^ @ ap (fmor H) (nt_natural s f) @ fmor_comp H _ _).
Defined. (* data: its value is computed with *)

Example pre_whisker_component {B C D : PreCategory} (F : Functor B C) {G H : Functor C D}
  (s : NatTrans G H) (a : B)
  : pre_whisker F s a = s (F a) := idpath.
