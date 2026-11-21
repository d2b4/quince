(** Zero, monics and kernels in a preadditive precategory. With a zero
    object, the zero morphisms are the units of the hom-groups. A
    morphism [f] is monic exactly when [g · f = 0] forces [g = 0], since
    [g · f = h · f] gives [(g - h) · f = 0]; dually for epis. The
    negative of a monic is monic and of an epi epi. Factoring through a
    kernel or a cokernel is additive: the factorisation of [h1 + h2] is
    the sum of the factorisations.

    Translated from UniMath CategoryTheory.PreAdditive
    ([PreAdditive_unel_zero], [to_inv_isMonic], [to_inv_isEpi],
    [KernelInOp], [CokernelOutOp]) and CategoryTheory.Additive
    ([to_isMonic], [to_isEpi]); the modules name no author; into the
    Coq-HoTT foundation. UniMath proves only that vanishing composites
    make a morphism monic or epi, in an additive category; here both
    directions, in a preadditive precategory with no zero object.

    Contents:
    1. Zero morphisms are the units
    2. Monics and epis by vanishing composites
    3. Negatives of monics and epis
    4. Factorisations through kernels and cokernels are additive

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.PreAdditive, Additive
    (the monics and epis sections); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1716 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Monoid Group.
From Quince.Categories Require Import Category ZeroObject MonicEpi Kernel Cokernel Preadditive.

Section PreadditiveKernel.

  Context {C : PreCategory} {padd : forall a b : C, hom a b -> hom a b -> hom a b}
    {pzero : forall a b : C, hom a b} {pneg : forall a b : C, hom a b -> hom a b}
    `{!IsPreadditive C padd pzero pneg}.

  (** * 1. Zero morphisms are the units *)

  Lemma zero_arrow_unit (Z : ZeroObject C) (a b : C) : zero_arrow Z a b = pzero a b.
  Proof.
    unfold zero_arrow. rewrite (zero_from_unique Z (zero_from Z b) (pzero _ b)).
    exact (comp_zero_l _).
  Qed.

  (** * 2. Monics and epis by vanishing composites *)

  Lemma sub_zero_path {a b : C} (g h : hom a b) : padd a b g (pneg a b h) = pzero a b -> g = h.
  Proof.
    intro q. refine ((monoid_unit_r g)^ @ ap (padd a b g) (group_inv_l h)^ @ sg_assoc _ _ _ @ _).
    exact (ap (fun w => padd a b w h) q @ monoid_unit_l h).
  Qed.

  Theorem ismonic_vanish {a b : C} (f : hom a b)
    : IsMonic f <-> (forall (z : C) (g : hom z a), cat_comp g f = pzero z b -> g = pzero z a).
  Proof.
    split.
    - intros m z g p. exact (m z g _ (p @ (comp_zero_r f)^)).
    - intros v z g h p. apply sub_zero_path, v.
      rewrite comp_add_r, comp_neg_r, p. exact (group_inv_r _).
  Qed.

  Theorem isepi_vanish {a b : C} (f : hom a b)
    : IsEpi f <-> (forall (z : C) (g : hom b z), cat_comp f g = pzero a z -> g = pzero b z).
  Proof.
    split.
    - intros m z g p. exact (m z g _ (p @ (comp_zero_l f)^)).
    - intros v z g h p. apply sub_zero_path, v.
      rewrite comp_add_l, comp_neg_l, p. exact (group_inv_r _).
  Qed.

  (** * 3. Negatives of monics and epis *)

  Lemma neg_zero_path {a b : C} (g : hom a b) : pneg a b g = pzero a b -> g = pzero a b.
  Proof. intro p. exact ((group_inv_inv g)^ @ ap (pneg a b) p @ group_inv_unit). Qed.

  Lemma ismonic_neg {a b : C} (f : hom a b) : IsMonic f -> IsMonic (pneg a b f).
  Proof.
    intro m. apply (snd (ismonic_vanish _)). intros z g p.
    apply (fst (ismonic_vanish f) m). apply neg_zero_path. exact ((comp_neg_l g f)^ @ p).
  Qed.

  Lemma isepi_neg {a b : C} (f : hom a b) : IsEpi f -> IsEpi (pneg a b f).
  Proof.
    intro m. apply (snd (isepi_vanish _)). intros z g p.
    apply (fst (isepi_vanish f) m). apply neg_zero_path. exact ((comp_neg_r f g)^ @ p).
  Qed.

  (** * 4. Factorisations through kernels and cokernels are additive *)

  Context (Z : ZeroObject C).

  Theorem ker_in_add {a b w : C} {f : hom a b} (K : Kernel Z f) (h1 h2 : hom w a)
    (p1 : cat_comp h1 f = zero_arrow Z w b) (p2 : cat_comp h2 f = zero_arrow Z w b)
    (p : cat_comp (padd w a h1 h2) f = zero_arrow Z w b)
    : ker_in K (padd w a h1 h2) p = padd w _ (ker_in K h1 p1) (ker_in K h2 p2).
  Proof.
    symmetry. apply ker_unique. rewrite comp_add_r, !ker_beta. reflexivity.
  Qed.

  Theorem coker_out_add {a b w : C} {f : hom a b} (K : Cokernel Z f) (h1 h2 : hom b w)
    (p1 : cat_comp f h1 = zero_arrow Z a w) (p2 : cat_comp f h2 = zero_arrow Z a w)
    (p : cat_comp f (padd b w h1 h2) = zero_arrow Z a w)
    : coker_out K (padd b w h1 h2) p = padd _ w (coker_out K h1 p1) (coker_out K h2 p2).
  Proof.
    symmetry. apply coker_unique. rewrite comp_add_l, !coker_beta. reflexivity.
  Qed.

End PreadditiveKernel.

Example zero_arrow_unit_preadditive
  : zero_arrow unit_zero (tt : unit_precategory) tt = pa_zero unit_preadditive tt tt := idpath.
