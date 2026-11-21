(** Binary direct sums in a preadditive precategory. A direct sum of
    [a] and [b] is an object [s] with injections [i1 : a -> s],
    [i2 : b -> s] and projections [p1 : s -> a], [p2 : s -> b] such that
    [i1 · p1 = 1], [i2 · p2 = 1], [i1 · p2 = 0], [i2 · p1 = 0] and
    [p1 · i1 + p2 · i2 = 1]. A map into [s] is the sum of its components
    through the projections, [h = (h · p1) · i1 + (h · p2) · i2], and a
    map out of [s] dually; so [f · i1 + g · i2] is the unique map with
    components [f], [g], and [s] is a binary product with the
    projections and a binary coproduct with the injections. The
    injections are monic and the projections epi.

    Translated from UniMath CategoryTheory.Limits.BinDirectSums
    ([isBinDirectSum], [BinDirectSum], [ToBinDirectSumFormula],
    [FromBinDirectSumFormula], [ToBinDirectSumFormulaUnique],
    [FromBinDirectSumFormulaUnique], [ToBinDirectSumsEq],
    [FromBinDirectSumsEq], [to_isBinProduct], [to_isBinCoproduct],
    [BinDirectSum_BinProduct], [BinDirectSum_BinCoproduct],
    [to_In1_isMonic], [to_In2_isMonic], [to_Pr1_isEpi], [to_Pr2_isEpi];
    the module names no author) into the Coq-HoTT foundation, over the
    Preadditive class.

    Contents:
    1. Direct sums
    2. Maps into and out of a direct sum
    3. Direct sums are products and coproducts
    4. Injections monic, projections epi

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Limits.BinDirectSums;
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 902 upstream lines;
    reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Monoid.
From Quince.Categories Require Import Category BinProduct MonicEpi Preadditive.

Section DirectSum.

  Context {C : PreCategory} {padd : forall a b : C, hom a b -> hom a b -> hom a b}
    {pzero : forall a b : C, hom a b} {pneg : forall a b : C, hom a b -> hom a b}
    `{!IsPreadditive C padd pzero pneg}.

  (** * 1. Direct sums *)

  Record IsDirectSum {a b s : C} (i1 : hom a s) (i2 : hom b s) (p1 : hom s a) (p2 : hom s b) := {
    ds_id1 : cat_comp i1 p1 = cat_id a ;
    ds_id2 : cat_comp i2 p2 = cat_id b ;
    ds_zero12 : cat_comp i1 p2 = pzero a b ;
    ds_zero21 : cat_comp i2 p1 = pzero b a ;
    ds_sum : padd s s (cat_comp p1 i1) (cat_comp p2 i2) = cat_id s }.

  Record DirectSum (a b : C) := {
    ds_ob : C ;
    ds_in1 : hom a ds_ob ;
    ds_in2 : hom b ds_ob ;
    ds_pr1 : hom ds_ob a ;
    ds_pr2 : hom ds_ob b ;
    ds_is : IsDirectSum ds_in1 ds_in2 ds_pr1 ds_pr2 }.

  Arguments ds_ob {a b} _.
  Arguments ds_in1 {a b} _.
  Arguments ds_in2 {a b} _.
  Arguments ds_pr1 {a b} _.
  Arguments ds_pr2 {a b} _.
  Arguments ds_is {a b} _.

  Context {a b : C} (D : DirectSum a b).

  Local Notation s := (ds_ob D).
  Local Notation i1 := (ds_in1 D).
  Local Notation i2 := (ds_in2 D).
  Local Notation p1 := (ds_pr1 D).
  Local Notation p2 := (ds_pr2 D).

  (** * 2. Maps into and out of a direct sum *)

  Definition ds_pair {c : C} (f : hom c a) (g : hom c b) : hom c s
    := padd c s (cat_comp f i1) (cat_comp g i2).

  Definition ds_copair {c : C} (f : hom a c) (g : hom b c) : hom s c
    := padd s c (cat_comp p1 f) (cat_comp p2 g).

  Example ds_pair_unfold {c : C} (f : hom c a) (g : hom c b)
    : ds_pair f g = padd c s (cat_comp f i1) (cat_comp g i2) := idpath.

  Example ds_copair_unfold {c : C} (f : hom a c) (g : hom b c)
    : ds_copair f g = padd s c (cat_comp p1 f) (cat_comp p2 g) := idpath.

  Lemma ds_pair_pr1 {c : C} (f : hom c a) (g : hom c b) : cat_comp (ds_pair f g) p1 = f.
  Proof.
    unfold ds_pair. rewrite comp_add_r, !assoc', (ds_id1 _ _ _ _ (ds_is D)),
      (ds_zero21 _ _ _ _ (ds_is D)), id_right, comp_zero_l.
    exact (monoid_unit_r f).
  Qed.

  Lemma ds_pair_pr2 {c : C} (f : hom c a) (g : hom c b) : cat_comp (ds_pair f g) p2 = g.
  Proof.
    unfold ds_pair. rewrite comp_add_r, !assoc', (ds_id2 _ _ _ _ (ds_is D)),
      (ds_zero12 _ _ _ _ (ds_is D)), id_right, comp_zero_l.
    exact (monoid_unit_l g).
  Qed.

  Lemma in1_ds_copair {c : C} (f : hom a c) (g : hom b c) : cat_comp i1 (ds_copair f g) = f.
  Proof.
    unfold ds_copair. rewrite comp_add_l, !assoc, (ds_id1 _ _ _ _ (ds_is D)),
      (ds_zero12 _ _ _ _ (ds_is D)), id_left, comp_zero_r.
    exact (monoid_unit_r f).
  Qed.

  Lemma in2_ds_copair {c : C} (f : hom a c) (g : hom b c) : cat_comp i2 (ds_copair f g) = g.
  Proof.
    unfold ds_copair. rewrite comp_add_l, !assoc, (ds_id2 _ _ _ _ (ds_is D)),
      (ds_zero21 _ _ _ _ (ds_is D)), id_left, comp_zero_r.
    exact (monoid_unit_l g).
  Qed.

  Lemma ds_split_to {c : C} (h : hom c s) : h = ds_pair (cat_comp h p1) (cat_comp h p2).
  Proof.
    refine ((id_right h)^ @ ap (cat_comp h) (ds_sum _ _ _ _ (ds_is D))^ @ comp_add_l h _ _ @ _).
    exact (ap011 (padd c s) (assoc h p1 i1) (assoc h p2 i2)).
  Qed.

  Lemma ds_split_from {c : C} (h : hom s c) : h = ds_copair (cat_comp i1 h) (cat_comp i2 h).
  Proof.
    refine ((id_left h)^ @ ap (fun w => cat_comp w h) (ds_sum _ _ _ _ (ds_is D))^ @ comp_add_r _ _ h @ _).
    exact (ap011 (padd s c) (assoc' p1 i1 h) (assoc' p2 i2 h)).
  Qed.

  Lemma ds_ext_to {c : C} (h k : hom c s)
    : cat_comp h p1 = cat_comp k p1 -> cat_comp h p2 = cat_comp k p2 -> h = k.
  Proof. intros q1 q2. rewrite (ds_split_to h), (ds_split_to k), q1, q2. reflexivity. Qed.

  Lemma ds_ext_from {c : C} (h k : hom s c)
    : cat_comp i1 h = cat_comp i1 k -> cat_comp i2 h = cat_comp i2 k -> h = k.
  Proof. intros q1 q2. rewrite (ds_split_from h), (ds_split_from k), q1, q2. reflexivity. Qed.

  (** * 3. Direct sums are products and coproducts *)

  Theorem isbinproduct_ds : IsBinProduct p1 p2.
  Proof.
    intros c f g. apply (Build_Contr _ (ds_pair f g; (ds_pair_pr1 f g, ds_pair_pr2 f g))).
    intros [h [q1 q2]]. apply path_sigma_hprop. cbn.
    apply ds_ext_to; [rewrite ds_pair_pr1 | rewrite ds_pair_pr2]; symmetry; assumption.
  Qed.

  Theorem isbincoproduct_ds : IsBinCoproduct i1 i2.
  Proof.
    intros c f g. apply (Build_Contr _ (ds_copair f g; (in1_ds_copair f g, in2_ds_copair f g))).
    intros [h [q1 q2]]. apply path_sigma_hprop. cbn.
    apply ds_ext_from; [rewrite in1_ds_copair | rewrite in2_ds_copair]; symmetry; assumption.
  Qed.

  Definition ds_binproduct : BinProduct a b := Build_BinProduct C a b s p1 p2 isbinproduct_ds.

  Definition ds_bincoproduct : BinCoproduct a b := Build_BinCoproduct C a b s i1 i2 isbincoproduct_ds.

  Example ds_binproduct_ob : bp_ob ds_binproduct = s := idpath.

  Example ds_bincoproduct_in1 : bc_in1 _ _ ds_bincoproduct = i1 := idpath.

  (** * 4. Injections monic, projections epi *)

  Lemma ismonic_ds_in1 : IsMonic i1.
  Proof. apply (ismonic_cancel i1 p1). rewrite (ds_id1 _ _ _ _ (ds_is D)). exact (ismonic_id a). Qed.

  Lemma ismonic_ds_in2 : IsMonic i2.
  Proof. apply (ismonic_cancel i2 p2). rewrite (ds_id2 _ _ _ _ (ds_is D)). exact (ismonic_id b). Qed.

  Lemma isepi_ds_pr1 : IsEpi p1.
  Proof. apply (isepi_cancel i1 p1). rewrite (ds_id1 _ _ _ _ (ds_is D)). exact (isepi_id a). Qed.

  Lemma isepi_ds_pr2 : IsEpi p2.
  Proof. apply (isepi_cancel i2 p2). rewrite (ds_id2 _ _ _ _ (ds_is D)). exact (isepi_id b). Qed.

End DirectSum.

Arguments ds_ob {C padd pzero a b} _.
Arguments ds_in1 {C padd pzero a b} _.
Arguments ds_in2 {C padd pzero a b} _.
Arguments ds_pr1 {C padd pzero a b} _.
Arguments ds_pr2 {C padd pzero a b} _.
Arguments ds_is {C padd pzero a b} _.
