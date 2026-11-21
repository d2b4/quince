(** The four lemmas. Take two rows of morphisms in an abelian
    precategory joined by vertical maps [f_i], every square commuting.
    For rows [a1 -> a2 -> a3 -> a4] and [b1 -> b2 -> b3 -> b4], the
    first exact at [a2] and [a3] and the second at [b2], with [f1] epi
    and [f2], [f4] monic, the map [f3] is monic. For rows
    [a2 -> ... -> a5] and [b2 -> ... -> b5], the first exact at [a4]
    and the second at [b3] and [b4], with [f2], [f4] epi and [f5]
    monic, the map [f3] is epi.

    Both are the weak four lemmas of [WildFourLemma], in the abelian
    epi-stable wild category [AbelianEpiStable] makes of an abelian
    precategory: an exact pair gives an exact pair by generalized
    elements, and epis and monos are epic and monic by definition. Of
    the three exact pairs each lemma takes, the wild lemma needs only
    that one is a complex: [a1 -> a2 -> a3] for the monic lemma,
    [b3 -> b4 -> b5] for the epi lemma.

    After UniMath CategoryTheory.FiveLemma ([FiveLemma_isMonic],
    [FiveLemma_isEpi]; the module names no author), in the Coq-HoTT
    foundation. UniMath's lemmas take rows of five objects, exact at
    the three inner ones, and all four outer maps isomorphisms; these
    take four objects, two exact pairs on one row and one on the other,
    and only the epis and monics its proof uses. UniMath chases
    pseudo-elements; the chase here is [WildFourLemma]'s, after Coq-HoTT
    WildCat.HomologicalAlgebra ([weak_four_mono], [weak_four_epi]).

    Contents:
    1. The monic four lemma
    2. The epi four lemma

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.FiveLemma; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 639 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category MonicEpi Preadditive Additive
  Abelian Exact WildPaths WildPreCategory WildAbEpiStable WildFourLemma
  AbelianEpiStable.

(** * 1. The monic four lemma *)

Section FourLemmaMonic.

  Local Existing Instances is2graph_paths is1cat_isprecategory.

  Context (A : Abelian) {a1 a2 a3 a4 b1 b2 b3 b4 : A}
    {u1 : hom a1 a2} {u2 : hom a2 a3} {u3 : hom a3 a4}
    {v1 : hom b1 b2} {v2 : hom b2 b3} {v3 : hom b3 b4}
    {f1 : hom a1 b1} {f2 : hom a2 b2} {f3 : hom a3 b3} {f4 : hom a4 b4}
    (sq1 : cat_comp u1 f2 = cat_comp f1 v1) (sq2 : cat_comp u2 f3 = cat_comp f2 v2)
    (sq3 : cat_comp u3 f4 = cat_comp f3 v3)
    (exA2 : IsExact A u1 u2) (exA3 : IsExact A u2 u3) (exB2 : IsExact A v1 v2).

  Theorem four_lemma_monic : IsEpi f1 -> IsMonic f2 -> IsMonic f4 -> IsMonic f3.
  Proof.
    intros e1 m2 m4.
    exact (weak_four_mono u1 u2 u3 v1 v2 v3 f1 f2 f3 f4 sq1 sq2 sq3
      (CatIsAbExact0 := catisabexact_isexact A u2 u3 exA3)
      (CatIsAbExact1 := catisabexact_isexact A v1 v2 exB2) (Epic0 := e1) (Monic0 := m4)
      (complex_bcd := isabcomplex (CatIsAbExact := catisabexact_isexact A u1 u2 exA2))
      (Monic1 := m2)).
  Qed.

End FourLemmaMonic.

(** * 2. The epi four lemma *)

Section FourLemmaEpi.

  Local Existing Instances is2graph_paths is1cat_isprecategory.

  Context (A : Abelian) {a2 a3 a4 a5 b2 b3 b4 b5 : A}
    {u2 : hom a2 a3} {u3 : hom a3 a4} {u4 : hom a4 a5}
    {v2 : hom b2 b3} {v3 : hom b3 b4} {v4 : hom b4 b5}
    {f2 : hom a2 b2} {f3 : hom a3 b3} {f4 : hom a4 b4} {f5 : hom a5 b5}
    (sq2 : cat_comp u2 f3 = cat_comp f2 v2) (sq3 : cat_comp u3 f4 = cat_comp f3 v3)
    (sq4 : cat_comp u4 f5 = cat_comp f4 v4)
    (exA4 : IsExact A u3 u4) (exB3 : IsExact A v2 v3) (exB4 : IsExact A v3 v4)
    (e2 : IsEpi f2) (e4 : IsEpi f4) (m5 : IsMonic f5).

  Theorem four_lemma_epi : IsEpi f3.
  Proof.
    exact (weak_four_epi u2 u3 u4 v2 v3 v4 f2 f3 f4 f5 sq2 sq3 sq4
      (CatIsAbExact0 := catisabexact_isexact A u3 u4 exA4)
      (CatIsAbExact1 := catisabexact_isexact A v2 v3 exB3) (Epic0 := e2) (Monic0 := m5)
      (complex_cde' := isabcomplex (CatIsAbExact := catisabexact_isexact A v3 v4 exB4))
      (Epic1 := e4)).
  Qed.

End FourLemmaEpi.
