(** The five lemma. Take two rows of five objects in an abelian
    precategory, exact at the three inner objects, joined by vertical
    maps [f1, ..., f5] with every square commuting. If [f1] is epi,
    [f2] and [f4] are isomorphisms and [f5] is monic, then [f3] is an
    isomorphism: the monic four lemma makes it monic, the epi four
    lemma epi, and a monic epimorphism of an abelian precategory is an
    isomorphism. For a map of short exact sequences
    [0 -> x1 -> x2 -> x3 -> 0] to [0 -> y1 -> y2 -> y3 -> 0] whose
    outer components are isomorphisms, the middle one is an isomorphism
    (the short five lemma): pad the rows with the zero object, where
    exactness is the monic and the epi.

    Translated from UniMath CategoryTheory.FiveLemma ([FiveLemma],
    [ShortExactFiveLemma]; the module names no author) into the
    Coq-HoTT foundation, over the four lemmas of [FourLemma]. UniMath's
    [FiveLemma] asks that all four outer maps be isomorphisms; here
    [f1] need only be epi and [f5] monic.

    Contents:
    1. The five lemma
    2. The short five lemma

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.FiveLemma; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 639 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Iso ZeroObject MonicEpi Preadditive Additive
  Abelian Exact ShortExact FourLemma.

(** * 1. The five lemma *)

Section FiveLemma.

  Context (A : Abelian) {a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : A}
    {u1 : hom a1 a2} {u2 : hom a2 a3} {u3 : hom a3 a4} {u4 : hom a4 a5}
    {v1 : hom b1 b2} {v2 : hom b2 b3} {v3 : hom b3 b4} {v4 : hom b4 b5}
    {f1 : hom a1 b1} {f2 : hom a2 b2} {f3 : hom a3 b3} {f4 : hom a4 b4} {f5 : hom a5 b5}
    (sq1 : cat_comp u1 f2 = cat_comp f1 v1) (sq2 : cat_comp u2 f3 = cat_comp f2 v2)
    (sq3 : cat_comp u3 f4 = cat_comp f3 v3) (sq4 : cat_comp u4 f5 = cat_comp f4 v4)
    (exA2 : IsExact A u1 u2) (exA3 : IsExact A u2 u3) (exA4 : IsExact A u3 u4)
    (exB2 : IsExact A v1 v2) (exB3 : IsExact A v2 v3) (exB4 : IsExact A v3 v4).

  Theorem five_lemma_isiso : IsEpi f1 -> IsIso f2 -> IsIso f4 -> IsMonic f5 -> IsIso f3.
  Proof.
    intros e1 i2 i4 m5. apply (monic_epi_isiso A f3).
    - exact (four_lemma_monic A sq1 sq2 sq3 exA2 exA3 exB2 e1
               (ismonic_iso (Build_Iso _ _ _ f2 i2)) (ismonic_iso (Build_Iso _ _ _ f4 i4))).
    - exact (four_lemma_epi A sq2 sq3 sq4 exA4 exB3 exB4
               (isepi_iso (Build_Iso _ _ _ f2 i2)) (isepi_iso (Build_Iso _ _ _ f4 i4)) m5).
  Qed.

  Definition five_lemma_iso (e1 : IsEpi f1) (i2 : IsIso f2) (i4 : IsIso f4) (m5 : IsMonic f5)
    : Iso a3 b3 := Build_Iso _ _ _ f3 (five_lemma_isiso e1 i2 i4 m5).

  Example five_lemma_iso_mor (e1 : IsEpi f1) (i2 : IsIso f2) (i4 : IsIso f4) (m5 : IsMonic f5)
    : iso_mor (five_lemma_iso e1 i2 i4 m5) = f3 := idpath.

End FiveLemma.

(** * 2. The short five lemma *)

Section ShortFiveLemma.

  Context (A : Abelian) {x1 x2 x3 y1 y2 y3 : A}
    {f : hom x1 x2} {g : hom x2 x3} {f' : hom y1 y2} {g' : hom y2 y3}
    {h1 : hom x1 y1} {h2 : hom x2 y2} {h3 : hom x3 y3}
    (sq1 : cat_comp f h2 = cat_comp h1 f') (sq2 : cat_comp g h3 = cat_comp h2 g')
    (S : ShortExact A f g) (S' : ShortExact A f' g').

  Local Notation Z := (ad_zero A).

  Theorem short_five_lemma : IsIso h1 -> IsIso h3 -> IsIso h2.
  Proof.
    intros i1 i3.
    exact (five_lemma_isiso A
             (zero_from_unique Z (cat_comp (zero_from Z x1) h1) (cat_comp (cat_id _) (zero_from Z y1)))
             sq1 sq2
             (zero_to_unique Z (cat_comp (zero_to Z x3) (cat_id _)) (cat_comp h3 (zero_to Z y3)))
             (fst (ismonic_exact A f) (se_monic S)) (se_exact S) (fst (isepi_exact A g) (se_epi S))
             (fst (ismonic_exact A f') (se_monic S')) (se_exact S')
             (fst (isepi_exact A g') (se_epi S'))
             (isepi_id _) i1 i3 (ismonic_id _)).
  Qed.

  Definition short_five_iso (i1 : IsIso h1) (i3 : IsIso h3) : Iso x2 y2
    := Build_Iso _ _ _ h2 (short_five_lemma i1 i3).

  Example short_five_iso_mor (i1 : IsIso h1) (i3 : IsIso h3) : iso_mor (short_five_iso i1 i3) = h2
    := idpath.

End ShortFiveLemma.
