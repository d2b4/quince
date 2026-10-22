(** The spider, incomplete snail and diamond lemmas in an abelian
    epi-stable wild category. The spider lemma: in two triangles
    [A1 -> X -> A2] and [B1 -> X -> B2] through a common [X] whose
    diagonals are short exact, [A1 -> A2] is monic, or epic, when
    [B1 -> B2] is. The incomplete snail lemma (Janelidze and Vitale's
    route to the snail lemma in a pointed regular category): in a
    diagram of three exact rows whose first column is exact and whose
    middle map is epic, the last column is exact. The diamond lemma: in
    a diamond of four exact diagonals around a square, a monic edge at
    the top gives a monic edge at the bottom left, and an epic edge at
    the bottom gives an epic edge at the top right. Every proof is a
    diagram chase with generalized elements, as in [WildFourLemma].

    Composition is diagrammatic, as in [WildCore]: [cat_comp f g] is
    [f] then [g], where Coq-HoTT writes [g $o f].

    Re-proved from Coq-HoTT WildCat.HomologicalAlgebra ([spider_mono],
    [spider_epi], [incomplete_snail], [diamond_lemma_mono],
    [diamond_lemma_epi]; the module names no author). Coq-HoTT chases
    with its [fix_lift] tactic, which rewrites with
    [WildCat.SetoidRewrite]; here each chase composes its 2-cells by
    hand.

    Contents:
    1. The spider lemma
    2. The incomplete snail lemma
    3. The diamond lemma

    Layer: Categories.
    Dependencies: Hierarchy Operations, Notations; Categories Category,
    WildCore, WildGroupoid, WildBifunctor, WildEpiStable,
    WildAbGroup0Gpd, WildAbEnriched, WildAbEpiStable, WildFourLemma;
    HoTT Basics.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category WildCore WildGroupoid WildBifunctor WildEpiStable
  WildAbGroup0Gpd WildAbEnriched WildAbEpiStable WildFourLemma.

Local Open Scope wild_scope.
Local Open Scope hierarchy_scope.

(** * 1. The spider lemma *)

Section Spider.

  Context {A : Type} `{IsAbEpiStable A}.

  (** The diagonals [A1 -> X -> B2] and [B1 -> X -> A2] are short
      exact, and the triangles commute. *)
  Context {A1 A2 X B1 B2 : A} (a : hom A1 A2) (ax : hom A1 X) (xa : hom X A2)
    (b : hom B1 B2) (bx : hom B1 X) (xb : hom X B2)
    (tr1 : cat_comp ax xa $== a) (tr2 : cat_comp bx xb $== b)
    `{!Monic ax} `{eaxb : !CatIsAbExact ax xb} `{!Epic xb}
    `{!Monic bx} `{ebxa : !CatIsAbExact bx xa} `{!Epic xa}.

  Definition spider_mono `{!Monic b} : Monic a.
  Proof.
    apply monic_via_elt_isemb_ab; intros P a1 p.
    apply (ismonic' ax a1).
    (** [a1] then [ax] lifts through [bx] to [b1], which is zero as [b]
        is monic. *)
    destruct (isabexact P (cat_comp a1 ax) (cat_assoc_opp _ _ _ $@ (a1 $@L tr1) $@ p))
      as [P1 [e1 [b1 lb1]]].
    assert (z : b1 $== 0).
    { apply (ismonic' b).
      exact ((b1 $@L tr2^$) $@ cat_assoc _ _ _ $@ (lb1 $@R xb) $@ cat_assoc_opp _ _ _
        $@ (_ $@L cat_assoc_opp _ _ _) $@ (_ $@L (a1 $@L isabcomplex (f := ax) (g := xb)))
        $@ (_ $@L precomp_zero a1) $@ precomp_zero _). }
    apply (epic_zero (hom_epi e1)).
    exact (lb1^$ $@ (z $@R bx) $@ postcomp_zero bx).
  Defined. (* data: a monomorphism's cancellation, computed with *)

  Definition spider_epi `{!Epic b} : Epic a.
  Proof.
    apply epic_elt_lift; intros P a2.
    (** Lift [a2] through [xa] to [x], and [x] then [xb] through [b] to
        [b1]. *)
    destruct (elt_lift_epic xa a2) as [P1 [e1 [x lx]]].
    destruct (elt_lift_epic b (cat_comp x xb)) as [P2 [e2 [b1 lb1]]].
    (** The difference of [x] and [b1] then [bx] lifts through [ax]. *)
    assert (q : cat_comp (cat_comp (hom_epi e2) x) xb $== cat_comp (cat_comp b1 bx) xb).
    { exact (cat_assoc_opp _ _ _ $@ lb1^$ $@ (b1 $@L tr2^$) $@ cat_assoc _ _ _). }
    destruct (isabexact P2 (cat_comp (hom_epi e2) x - cat_comp b1 bx)
      (postcomp_op_inv xb _ _ $@ inverse_r_homotopy_0gpd q)) as [P3 [e3 [a1 la1]]].
    apply (lift_helper e1), (lift_helper e2).
    refine (P3; (e3; (a1; _))).
    assert (z : cat_comp (cat_comp b1 bx) xa $== 0).
    { exact (cat_assoc_opp _ _ _ $@ (b1 $@L isabcomplex (f := bx) (g := xa))
        $@ precomp_zero b1). }
    exact ((a1 $@L tr1^$) $@ cat_assoc _ _ _ $@ (la1 $@R xa) $@ cat_assoc_opp _ _ _
      $@ (_ $@L (postcomp_op_inv xa _ _ $@ fmap01 plus _ (fmap neg z)
        $@ mon_unit_l_inv_0gpd $@ cat_assoc_opp _ _ _ $@ (_ $@L lx)))).
  Defined. (* data: a lift, computed with *)

End Spider.

(** * 2. The incomplete snail lemma *)

Section Snail.

  Context {A : Type} `{IsAbEpiStable A}.

  (** The diagram has the shape
<<
        W1 = = W1
        |      |
        v      v
  Y1 -> X ---> W2 ---> 0
  ||    |      |
  ||    v      v
  Y1 -> Y2 --> Z
>>
      with [w] the composite of [wx] and [xw], and [y] that of [yx] and
      [xy]. *)
  Context {W1 W2 X Y1 Y2 Z : A} (w : hom W1 W2) (wx : hom W1 X)
    (wz : hom W2 Z) (xw : hom X W2) (xy : hom X Y2)
    (y : hom Y1 Y2) (yx : hom Y1 X) (yz : hom Y2 Z)
    (tr1 : w $== cat_comp wx xw) (tr2 : y $== cat_comp yx xy)
    (sq1 : cat_comp xw wz $== cat_comp xy yz).

  Definition incomplete_snail `{!Epic xw} `{!CatIsAbExact wx xy}
    `{!CatIsAbExact yx xw} `{!CatIsAbExact y yz}
    : CatIsAbExact w wz.
  Proof.
    snapply Build_CatIsAbExact.
    - exact ((tr1 $@R wz) $@ cat_assoc_opp _ _ _ $@ (wx $@L sq1) $@ cat_assoc _ _ _
        $@ (isabcomplex (f := wx) (g := xy) $@R yz) $@ postcomp_zero yz).
    - intros P w2 p.
      (** Lift [w2] through [xw] to [x], and [x] then [xy] through [y]
          to [y1]. *)
      destruct (elt_lift_epic xw w2) as [P1 [e1 [x lx]]].
      destruct (isabexact P1 (cat_comp x xy)
        (cat_assoc_opp _ _ _ $@ (x $@L sq1^$) $@ cat_assoc _ _ _ $@ (lx $@R wz)
          $@ cat_assoc_opp _ _ _ $@ (_ $@L p) $@ precomp_zero _))
        as [P2 [e2 [y1 ly1]]].
      (** The difference of [x] and [y1] then [yx] lifts through [wx]. *)
      assert (q : cat_comp (cat_comp (hom_epi e2) x) xy $== cat_comp (cat_comp y1 yx) xy).
      { exact (cat_assoc_opp _ _ _ $@ ly1^$ $@ (y1 $@L tr2) $@ cat_assoc _ _ _). }
      destruct (isabexact P2 (cat_comp (hom_epi e2) x - cat_comp y1 yx)
        (postcomp_op_inv xy _ _ $@ inverse_r_homotopy_0gpd q)) as [P3 [e3 [w1 lw1]]].
      apply (lift_helper e1), (lift_helper e2).
      refine (P3; (e3; (w1; _))).
      assert (z : cat_comp (cat_comp y1 yx) xw $== 0).
      { exact (cat_assoc_opp _ _ _ $@ (y1 $@L isabcomplex (f := yx) (g := xw))
          $@ precomp_zero y1). }
      exact ((w1 $@L tr1) $@ cat_assoc _ _ _ $@ (lw1 $@R xw) $@ cat_assoc_opp _ _ _
        $@ (_ $@L (postcomp_op_inv xw _ _ $@ fmap01 plus _ (fmap neg z)
          $@ mon_unit_l_inv_0gpd $@ cat_assoc_opp _ _ _ $@ (_ $@L lx)))).
  Defined. (* data: an exact pair, computed with *)

End Snail.

(** * 3. The diamond lemma *)

Section Diamond.

  Context {Ae : Type} `{IsAbEpiStable Ae}.

  (** The diagram has the shape
<<
          A
         / \
        v   v
      H ----> B
     /|       |\
    v |       | v
  G   |       |   C
    \ |       | /
     vv       vv
      F ----> D
        \   /
         v v
          E
>>
      where each diagonal is exact and the triangles and the square
      commute. The object [H] is [H'] here, as [H] names the hom
      instance. *)
  Context {A B C D E F G H' : Ae}
    (ab : hom A B) (bc : hom B C) (cd : hom C D) (de : hom D E)
    (ah : hom A H') (hg : hom H' G) (gf : hom G F) (fe : hom F E)
    (hb : hom H' B) (bd : hom B D) (hf : hom H' F) (fd : hom F D)
    (tru : ab $== cat_comp ah hb) (trr : bd $== cat_comp bc cd)
    (trd : fe $== cat_comp fd de) (trl : hf $== cat_comp hg gf)
    (sq : cat_comp hb bd $== cat_comp hf fd)
    `{!CatIsAbExact ab bc} `{!CatIsAbExact cd de}
    `{!CatIsAbExact ah hg} `{!CatIsAbExact gf fe}
    `{!Epic hg} `{!Monic cd}.

  (** An element of [H] then [hb], [bc] and [cd] is the element then
      [hg], then [gf] and [fd]. *)
  Definition diamond_chase {P : Ae} (h : hom P H')
    : cat_comp (cat_comp (cat_comp h hb) bc) cd
        $== cat_comp (cat_comp h hg) (cat_comp gf fd)
    := cat_assoc_opp _ _ _ $@ (_ $@L trr^$) $@ cat_assoc_opp _ _ _ $@ (h $@L sq)
         $@ (h $@L (trl $@R fd)) $@ (h $@L cat_assoc_opp _ _ _) $@ cat_assoc _ _ _.

  Example diamond_chase_unfold {P : Ae} (h : hom P H')
    : diamond_chase h
      = cat_assoc_opp _ _ _ $@ (_ $@L trr^$) $@ cat_assoc_opp _ _ _ $@ (h $@L sq)
          $@ (h $@L (trl $@R fd)) $@ (h $@L cat_assoc_opp _ _ _) $@ cat_assoc _ _ _
    := idpath.

  (** If [hb] is monic, so is [gf]. *)
  Definition diamond_lemma_mono `{!Monic hb} : Monic gf.
  Proof.
    apply monic_via_elt_isemb_ab; intros P g p.
    (** Lift [g] through [hg] to [h], and [h] then [hb] through [ab] to
        [a]. *)
    destruct (elt_lift_epic hg g) as [P1 [e1 [h lh]]].
    assert (pb : cat_comp (cat_comp h hb) bc $== 0).
    { apply (ismonic' cd).
      exact (diamond_chase h $@ (lh $@R _) $@ cat_assoc_opp _ _ _ $@ (_ $@L cat_assoc _ _ _)
        $@ (_ $@L (p $@R fd)) $@ (_ $@L postcomp_zero fd) $@ precomp_zero _). }
    destruct (isabexact P1 (cat_comp h hb) pb) as [P2 [e2 [a la]]].
    (** As [hb] is monic, [a] lifts [h]. *)
    assert (la' : cat_comp a ah $== cat_comp (hom_epi e2) h).
    { apply (ismonic hb).
      exact (cat_assoc_opp _ _ _ $@ (a $@L tru^$) $@ la $@ cat_assoc _ _ _). }
    apply (epic_zero (hom_epi e1)), (epic_zero (hom_epi e2)).
    exact ((_ $@L lh^$) $@ cat_assoc _ _ _ $@ (la'^$ $@R hg) $@ cat_assoc_opp _ _ _
      $@ (a $@L isabcomplex (f := ah) (g := hg)) $@ precomp_zero a).
  Defined. (* data: a monomorphism's cancellation, computed with *)

  (** If [fd] is epic, so is [bc]. *)
  Definition diamond_lemma_epi `{!Epic fd} : Epic bc.
  Proof.
    apply epic_elt_lift; intros P c.
    (** Lift [c] then [cd] through [fd] to [f], [f] through [gf] to [g],
        and [g] through [hg] to [h]. *)
    destruct (elt_lift_epic fd (cat_comp c cd)) as [P1 [e1 [f lf]]].
    assert (pf : cat_comp f fe $== 0).
    { exact ((f $@L trd) $@ cat_assoc _ _ _ $@ (lf $@R de) $@ cat_assoc_opp _ _ _
        $@ (_ $@L cat_assoc_opp _ _ _) $@ (_ $@L (c $@L isabcomplex (f := cd) (g := de)))
        $@ (_ $@L precomp_zero c) $@ precomp_zero _). }
    destruct (isabexact P1 f pf) as [P2 [e2 [g lg]]].
    destruct (elt_lift_epic hg g) as [P3 [e3 [h lh]]].
    (** The lift is [h] then [hb], as [cd] is monic. *)
    apply (lift_helper e1), (lift_helper e2).
    refine (P3; (e3; (cat_comp h hb; _))).
    apply (ismonic cd).
    exact (diamond_chase h $@ (lh $@R _) $@ cat_assoc_opp _ _ _ $@ (_ $@L cat_assoc _ _ _)
      $@ (_ $@L (lg $@R fd)) $@ (_ $@L cat_assoc_opp _ _ _) $@ (_ $@L (_ $@L lf))
      $@ (_ $@L (_ $@L cat_assoc _ _ _)) $@ (_ $@L cat_assoc _ _ _) $@ cat_assoc _ _ _).
  Defined. (* data: a lift, computed with *)

End Diamond.
