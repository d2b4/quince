(** Additive categories. An additive precategory is a preadditive one
    with a zero object and a chosen direct sum of every two objects.
    Two morphisms [f : a -> c], [g : b -> d] give their direct sum
    [f ⊕ g : a ⊕ b -> c ⊕ d], the map with components [p1 · f] and
    [p2 · g]; it preserves identities and composites. The opposite of
    an additive precategory is additive, injections and projections
    exchanging roles, and the one-object precategory is additive.

    Translated from UniMath CategoryTheory.Additive
    ([AdditiveStructure], [CategoryWithAdditiveStructure], [to_Zero],
    [to_BinDirectSums], [to_BinProducts], [to_BinCoproducts],
    [oppositeAdditiveCategory]) and CategoryTheory.Limits.BinDirectSums
    ([BinDirectSumIndAr], [BinDirectSumIndArEq1],
    [BinDirectSumIndArEq2], [BinDirectSumIndArComp]); the modules name no
    author; into the Coq-HoTT foundation, with chosen structure rather
    than its mere existence.

    Contents:
    1. Additive precategories
    2. The direct sum of morphisms
    3. The opposite; the one-object precategory

    Layer: Categories.
    Dependencies: Category, BinProduct, ZeroObject, Preadditive,
    DirectSum; Hierarchy Operations, Notations, Monoid; HoTT Basics,
    Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Categories Require Import Category BinProduct ZeroObject Preadditive DirectSum.

(** * 1. Additive precategories *)

Record Additive := {
  ad_pre :> Preadditive ;
  ad_zero : ZeroObject ad_pre ;
  ad_sum : forall a b : ad_pre, DirectSum (padd := pa_add ad_pre) (pzero := pa_zero ad_pre) a b }.

Section Additive.

  Context (A : Additive).

  Definition ad_binproduct (a b : A) : BinProduct a b := ds_binproduct (ad_sum A a b).

  Example ad_binproduct_ob (a b : A) : bp_ob (ad_binproduct a b) = ds_ob (ad_sum A a b) := idpath.

  (** * 2. The direct sum of morphisms *)

  Local Notation S a b := (ad_sum A a b).

  Definition ds_map {a b c d : A} (f : hom a c) (g : hom b d) : hom (ds_ob (S a b)) (ds_ob (S c d))
    := ds_pair (S c d) (cat_comp (ds_pr1 (S a b)) f) (cat_comp (ds_pr2 (S a b)) g).

  Example ds_map_unfold {a b c d : A} (f : hom a c) (g : hom b d)
    : ds_map f g = ds_pair (S c d) (cat_comp (ds_pr1 (S a b)) f) (cat_comp (ds_pr2 (S a b)) g)
    := idpath.

  Lemma ds_map_pr1 {a b c d : A} (f : hom a c) (g : hom b d)
    : cat_comp (ds_map f g) (ds_pr1 (S c d)) = cat_comp (ds_pr1 (S a b)) f.
  Proof. exact (ds_pair_pr1 (S c d) _ _). Qed.

  Lemma ds_map_pr2 {a b c d : A} (f : hom a c) (g : hom b d)
    : cat_comp (ds_map f g) (ds_pr2 (S c d)) = cat_comp (ds_pr2 (S a b)) g.
  Proof. exact (ds_pair_pr2 (S c d) _ _). Qed.

  Lemma ds_map_id (a b : A) : ds_map (cat_id a) (cat_id b) = cat_id (ds_ob (S a b)).
  Proof.
    apply (ds_ext_to (S a b)).
    - rewrite ds_map_pr1, id_right. exact (id_left _)^.
    - rewrite ds_map_pr2, id_right. exact (id_left _)^.
  Qed.

  Lemma ds_map_comp {a b c d e f : A} (f1 : hom a c) (f2 : hom c e) (g1 : hom b d) (g2 : hom d f)
    : ds_map (cat_comp f1 f2) (cat_comp g1 g2) = cat_comp (ds_map f1 g1) (ds_map f2 g2).
  Proof.
    apply (ds_ext_to (S e f)).
    - refine (ds_map_pr1 _ _ @ _). symmetry.
      refine (assoc' _ _ _ @ ap (cat_comp _) (ds_map_pr1 f2 g2) @ assoc _ _ _ @ _).
      exact (ap (fun w => cat_comp w f2) (ds_map_pr1 f1 g1) @ assoc' _ _ _).
    - refine (ds_map_pr2 _ _ @ _). symmetry.
      refine (assoc' _ _ _ @ ap (cat_comp _) (ds_map_pr2 f2 g2) @ assoc _ _ _ @ _).
      exact (ap (fun w => cat_comp w g2) (ds_map_pr2 f1 g1) @ assoc' _ _ _).
  Qed.

End Additive.

(** * 3. The opposite; the one-object precategory *)

Definition opposite_zero {C : PreCategory} (Z : ZeroObject C) : ZeroObject (opposite C)
  := Build_ZeroObject (opposite C) (zero_ob Z) (snd (zero_is Z), fst (zero_is Z)).

Example opposite_zero_ob {C : PreCategory} (Z : ZeroObject C) : zero_ob (opposite_zero Z) = zero_ob Z
  := idpath.

Definition opposite_direct_sum (P : Preadditive) {a b : P}
  (D : DirectSum (padd := pa_add P) (pzero := pa_zero P) a b)
  : DirectSum (C := opposite P) (padd := fun x y => pa_add P y x) (pzero := fun x y => pa_zero P y x) a b.
Proof.
  refine (@Build_DirectSum (opposite P) (fun x y => pa_add P y x) (fun x y => pa_zero P y x) a b
            (ds_ob D) (ds_pr1 D) (ds_pr2 D) (ds_in1 D) (ds_in2 D) _).
  destruct (ds_is D) as [h1 h2 h12 h21 hs]. constructor.
  - exact h1.
  - exact h2.
  - exact h21.
  - exact h12.
  - exact hs.
Defined.

Definition opposite_additive (A : Additive) : Additive
  := {| ad_pre := opposite_preadditive A ; ad_zero := opposite_zero (ad_zero A) ;
        ad_sum := fun a b => opposite_direct_sum A (ad_sum A a b) |}.

Example opposite_additive_in1 (A : Additive) (a b : A)
  : ds_in1 (ad_sum (opposite_additive A) a b) = ds_pr1 (ad_sum A a b) := idpath.

Definition unit_additive : Additive.
Proof.
  refine {| ad_pre := unit_preadditive ; ad_zero := unit_zero ;
            ad_sum := fun a b => @Build_DirectSum unit_preadditive (pa_add unit_preadditive)
                                   (pa_zero unit_preadditive) a b (tt : unit_precategory) tt tt tt tt _ |}.
  constructor; reflexivity.
Defined.

Example unit_additive_sum : ds_ob (ad_sum unit_additive tt tt) = (tt : unit_precategory) := idpath.
