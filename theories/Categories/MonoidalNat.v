(** Monoidal natural transformations. A natural transformation
    [α : F => G] between lax monoidal functors is monoidal when it
    commutes with the comparison maps: [μ_F · α_(x ⊗ y)] is
    [(α_x ⊗ α_y) · μ_G], and [ε_F · α_I] is [ε_G]. Being monoidal is a
    proposition under Funext. The identity transformation is monoidal,
    and so is the vertical composite of monoidal transformations, by the
    functoriality of the tensor of morphisms.

    Translated from UniMath CategoryTheory.Monoidal.Functors
    ([is_mon_nat_trans_tensorlaw], [is_mon_nat_trans_unitlaw],
    [is_mon_nat_trans], [isaprop_is_mon_nat_trans],
    [is_mon_nat_trans_identity], [is_mon_nat_trans_comp]; the module
    names no author) into the Coq-HoTT foundation; a record in place of
    the product.

    Contents:
    1. Monoidal natural transformations
    2. Identities and composites

    Layer: Categories.
    Dependencies: Category, Functor, NaturalTransformation, Monoidal,
    MonoidalFunctor; Hierarchy Operations, Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Monoidal
  MonoidalFunctor.

(** * 1. Monoidal natural transformations *)

Record IsMonoidalNat {C D : PreCategory} {M : Monoidal C} {N : Monoidal D} {F G : Functor C D}
  (LF : LaxMonoidal M N F) (LG : LaxMonoidal M N G) (s : NatTrans F G) := {
  monnat_tensor : forall x y : C,
    cat_comp (lax_tensor LF x y) (s (tensor M x y))
    = cat_comp (tensor_mor N (s x) (s y)) (lax_tensor LG x y) ;
  monnat_unit : cat_comp (lax_unit LF) (s (mon_unit M)) = lax_unit LG }.

Arguments monnat_tensor {C D M N F G LF LG s} _ x y : rename.
Arguments monnat_unit {C D M N F G LF LG s} _ : rename.

Definition issig_ismonoidalnat {C D : PreCategory} {M : Monoidal C} {N : Monoidal D}
  {F G : Functor C D} (LF : LaxMonoidal M N F) (LG : LaxMonoidal M N G) (s : NatTrans F G)
  : _ <~> IsMonoidalNat LF LG s
  := ltac:(issig).

Global Instance ishprop_ismonoidalnat `{Funext} {C D : PreCategory} {M : Monoidal C}
  {N : Monoidal D} {F G : Functor C D} (LF : LaxMonoidal M N F) (LG : LaxMonoidal M N G)
  (s : NatTrans F G) : IsHProp (IsMonoidalNat LF LG s).
Proof. exact (istrunc_equiv_istrunc _ (issig_ismonoidalnat LF LG s)). Qed.

(** * 2. Identities and composites *)

Definition ismonoidalnat_id {C D : PreCategory} {M : Monoidal C} {N : Monoidal D}
  {F : Functor C D} (LF : LaxMonoidal M N F) : IsMonoidalNat LF LF (nattrans_id F).
Proof.
  snrefine (Build_IsMonoidalNat C D M N F F LF LF (nattrans_id F) _ _).
  - intros x y. cbn. rewrite (tensor_mor_id N). exact (id_right _ @ (id_left _)^).
  - exact (id_right _).
Defined. (* data: its value is computed with *)

Definition ismonoidalnat_comp {C D : PreCategory} {M : Monoidal C} {N : Monoidal D}
  {F G K : Functor C D} {LF : LaxMonoidal M N F} {LG : LaxMonoidal M N G}
  {LK : LaxMonoidal M N K} {s : NatTrans F G} {t : NatTrans G K}
  (ms : IsMonoidalNat LF LG s) (mt : IsMonoidalNat LG LK t)
  : IsMonoidalNat LF LK (nattrans_comp s t).
Proof.
  snrefine (Build_IsMonoidalNat C D M N F K LF LK (nattrans_comp s t) _ _).
  - intros x y. cbn. rewrite (tensor_mor_comp N).
    refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (monnat_tensor ms x y) @ _).
    refine (assoc' _ _ _ @ ap (cat_comp _) (monnat_tensor mt x y) @ assoc _ _ _).
  - cbn. exact (assoc _ _ _ @ ap (fun w => cat_comp w _) (monnat_unit ms) @ monnat_unit mt).
Defined. (* data: its value is computed with *)

Example ismonoidalnat_id_unit {C D : PreCategory} {M : Monoidal C} {N : Monoidal D}
  {F : Functor C D} (LF : LaxMonoidal M N F)
  : monnat_unit (ismonoidalnat_id LF) = id_right _ := idpath.
