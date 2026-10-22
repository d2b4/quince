(** The four lemmas. Take two rows of morphisms in an abelian
    precategory joined by vertical maps [f_i], every square commuting.
    For rows [a1 -> a2 -> a3 -> a4] and [b1 -> b2 -> b3 -> b4], exact
    at the inner objects, with [f1] epi and [f2], [f4] monic, the map
    [f3] is monic. For rows [a2 -> ... -> a5] and [b2 -> ... -> b5],
    exact at the inner objects, with [f2], [f4] epi and [f5] monic, the
    map [f3] is epi. Both are diagram chases. An element of an object
    is a morphism into it; where the chase in abelian groups picks a
    preimage, here a cover replaces the element by its composite with
    an epi and gives a lift, and the epis accumulate in front of the
    element being chased. A morphism vanishing after an epi vanishes,
    and an element of [b3] with a cover along [f3] for the identity
    makes [f3] epi.

    Translated from UniMath CategoryTheory.FiveLemma
    ([FiveLemma_isMonic], [FiveLemma_isEpi]; the module names no
    author) into the Coq-HoTT foundation. UniMath chases
    pseudo-elements, morphisms into an object up to an equivalence
    relation; the chase here keeps the epis explicit as covers, which
    needs no quotient.

    Contents:
    1. The monic four lemma
    2. The epi four lemma

    Layer: Categories.
    Dependencies: Category, ZeroObject, MonicEpi, Preadditive,
    PreadditiveKernel, Additive, Abelian, AbelianPullback, Exact;
    Hierarchy Operations, Notations, Monoid; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group.
From Quince.Categories Require Import Category ZeroObject MonicEpi Preadditive PreadditiveKernel
  Additive Abelian AbelianPullback Exact.

(** * 1. The monic four lemma *)

Section FourLemmaMonic.

  Context (A : Abelian) {a1 a2 a3 a4 b1 b2 b3 b4 : A}
    {u1 : hom a1 a2} {u2 : hom a2 a3} {u3 : hom a3 a4}
    {v1 : hom b1 b2} {v2 : hom b2 b3} {v3 : hom b3 b4}
    {f1 : hom a1 b1} {f2 : hom a2 b2} {f3 : hom a3 b3} {f4 : hom a4 b4}
    (sq1 : cat_comp u1 f2 = cat_comp f1 v1) (sq2 : cat_comp u2 f3 = cat_comp f2 v2)
    (sq3 : cat_comp u3 f4 = cat_comp f3 v3)
    (exA2 : IsExact A u1 u2) (exA3 : IsExact A u2 u3) (exB2 : IsExact A v1 v2).

  Local Notation Z := (ad_zero A).

  Theorem four_lemma_monic : IsEpi f1 -> IsMonic f2 -> IsMonic f4 -> IsMonic f3.
  Proof.
    intros e1 m2 m4.
    apply (snd (ismonic_vanish (padd := pa_add A) (pzero := pa_zero A) (pneg := pa_neg A) f3)).
    intros d x3 p.
    assert (q1 : cat_comp (cat_comp x3 u3) f4 = pa_zero A d b4).
    { rewrite <- assoc, sq3, assoc, p. exact (comp_zero_r _). }
    pose proof (fst (ismonic_vanish f4) m4 _ _ q1) as q2.
    pose (C1 := exact_cover exA3 x3 (q2 @ (zero_arrow_unit Z _ _)^)). clearbody C1.
    assert (q3 : cat_comp (cat_comp (cover_lift C1) f2) v2 = pa_zero A _ b3).
    { rewrite <- assoc, <- sq2, assoc, (cover_comm C1), <- assoc, p. exact (comp_zero_l _). }
    pose (C2 := exact_cover exB2 _ (q3 @ (zero_arrow_unit Z _ _)^)). clearbody C2.
    pose (C3 := epi_cover A f1 e1 (cover_lift C2)). clearbody C3.
    assert (q4 : cat_comp (cover_lift C3) u1
                 = cat_comp (cover_epi C3) (cat_comp (cover_epi C2) (cover_lift C1))).
    { apply m2. rewrite <- assoc, sq1, assoc, (cover_comm C3), <- assoc, (cover_comm C2), !assoc.
      reflexivity. }
    assert (q5 : cat_comp (cat_comp (cover_epi C3) (cat_comp (cover_epi C2) (cover_epi C1))) x3
                 = pa_zero A _ a3).
    { rewrite <- !assoc, <- (cover_comm C1), (assoc (cover_epi C2)), (assoc (cover_epi C3)), <- q4.
      rewrite <- assoc, (exact_zero exA2), zero_arrow_unit. exact (comp_zero_l _). }
    exact (fst (isepi_vanish _)
              (isepi_comp _ _ (cover_isepi C3) (isepi_comp _ _ (cover_isepi C2) (cover_isepi C1)))
              _ x3 q5).
  Qed.

End FourLemmaMonic.

(** * 2. The epi four lemma *)

Section FourLemmaEpi.

  Context (A : Abelian) {a2 a3 a4 a5 b2 b3 b4 b5 : A}
    {u2 : hom a2 a3} {u3 : hom a3 a4} {u4 : hom a4 a5}
    {v2 : hom b2 b3} {v3 : hom b3 b4} {v4 : hom b4 b5}
    {f2 : hom a2 b2} {f3 : hom a3 b3} {f4 : hom a4 b4} {f5 : hom a5 b5}
    (sq2 : cat_comp u2 f3 = cat_comp f2 v2) (sq3 : cat_comp u3 f4 = cat_comp f3 v3)
    (sq4 : cat_comp u4 f5 = cat_comp f4 v4)
    (exA4 : IsExact A u3 u4) (exB3 : IsExact A v2 v3) (exB4 : IsExact A v3 v4)
    (e2 : IsEpi f2) (e4 : IsEpi f4) (m5 : IsMonic f5).

  Local Notation Z := (ad_zero A).
  Local Notation padd := (pa_add A).
  Local Notation pneg := (pa_neg A).

  Definition four_lemma_cover {d : A} (y : hom d b3) : Cover f3 y.
  Proof.
    pose (C1 := epi_cover A f4 e4 (cat_comp y v3)). clearbody C1.
    assert (q1 : cat_comp (cat_comp (cover_lift C1) u4) f5 = pa_zero A _ b5).
    { rewrite <- assoc, sq4, assoc, (cover_comm C1), <- !assoc, (exact_zero exB4), zero_arrow_unit.
      rewrite comp_zero_l. exact (comp_zero_l _). }
    pose proof (fst (ismonic_vanish f5) m5 _ _ q1) as q2.
    pose (C2 := exact_cover exA4 (cover_lift C1) (q2 @ (zero_arrow_unit Z _ _)^)). clearbody C2.
    pose (E21 := cat_comp (cover_epi C2) (cover_epi C1)).
    pose (t := padd _ _ (cat_comp (cover_lift C2) f3) (pneg _ _ (cat_comp E21 y))).
    assert (q3 : cat_comp t v3 = pa_zero A _ b4).
    { assert (r : cat_comp (cat_comp (cover_lift C2) f3) v3 = cat_comp (cat_comp E21 y) v3).
      { unfold E21. rewrite <- assoc, <- sq3, assoc, (cover_comm C2), <- assoc, (cover_comm C1).
        rewrite !assoc. reflexivity. }
      unfold t. rewrite comp_add_r, comp_neg_r, r. exact (group_inv_r _). }
    pose (C3 := exact_cover exB3 t (q3 @ (zero_arrow_unit Z _ _)^)). clearbody C3.
    pose (C4 := epi_cover A f2 e2 (cover_lift C3)). clearbody C4.
    pose (E := cat_comp (cover_epi C4) (cat_comp (cover_epi C3) E21)).
    pose (X := cat_comp (cat_comp (cover_epi C4) (cat_comp (cover_epi C3) (cover_lift C2))) f3).
    refine {| cover_ob := cover_ob C4 ; cover_epi := E ;
              cover_lift := padd _ _ (cat_comp (cover_epi C4) (cat_comp (cover_epi C3) (cover_lift C2)))
                              (pneg _ _ (cat_comp (cover_lift C4) u2)) ;
              cover_isepi := _ ; cover_comm := _ |}.
    - exact (isepi_comp _ _ (cover_isepi C4)
               (isepi_comp _ _ (cover_isepi C3) (isepi_comp _ _ (cover_isepi C2) (cover_isepi C1)))).
    - assert (s : cat_comp (cat_comp (cover_lift C4) u2) f3 = padd _ _ X (pneg _ _ (cat_comp E y))).
      { rewrite <- assoc, sq2, assoc, (cover_comm C4), <- assoc, (cover_comm C3).
        unfold t, X, E, E21. rewrite !comp_add_l, !comp_neg_l, !assoc. reflexivity. }
      rewrite comp_add_r, comp_neg_r, s. fold X.
      rewrite group_inv_op, group_inv_inv, (abgroup_comm (cat_comp E y)), sg_assoc, group_inv_r.
      exact (monoid_unit_l _).
  Defined. (* data: its value is computed with *)

  Example four_lemma_cover_comm {d : A} (y : hom d b3)
    : cat_comp (cover_lift (four_lemma_cover y)) f3 = cat_comp (cover_epi (four_lemma_cover y)) y
    := cover_comm _.

  Theorem four_lemma_epi : IsEpi f3.
  Proof. apply isepi_cover_id. exact (four_lemma_cover (cat_id b3)). Qed.

End FourLemmaEpi.
