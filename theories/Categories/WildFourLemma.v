(** The weak four lemmas and the two-by-three lemmas in an abelian
    epi-stable wild category. Given a ladder

<<
  B ---> C ---> D ---> E
  |g     |h     |i     |j
  v      v      v      v
  B' --> C' --> D' --> E'
>>

    with [g] epic, [j] monic, [C -> D -> E] and [B' -> C' -> D'] exact:
    if [i] is epic and the bottom right is a complex, [h] is epic; if
    [h] is monic and the top left is a complex, [i] is monic. Given a
    morphism of composable pairs whose left map is epic and right map
    monic, exactness passes down when the middle map is epic and up
    when it is monic.

    Every proof is a diagram chase with generalized elements: each lift
    is taken after an epimorphism, and the goal is moved along that
    epimorphism with [lift_helper] or cancelled with [isepic].

    Composition is diagrammatic, as in [WildCore]: [cat_comp f g] is
    [f] then [g], where Coq-HoTT writes [g $o f]; a square
    [sq : cat_comp bc h $== cat_comp g bc'] is Coq-HoTT's
    [h $o bc $== bc' $o g].

    Re-proved from Coq-HoTT WildCat.HomologicalAlgebra
    ([weak_four_epi], [weak_four_mono], [two_by_three_epi],
    [two_by_three_mono]; the module names no author). Coq-HoTT chases
    with its [fix_lift] tactic, which rewrites with
    [WildCat.SetoidRewrite]; here each chase composes its 2-cells by
    hand.

    Contents:
    1. Chasing with zero
    2. The weak four lemmas
    3. The two-by-three lemmas

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.HomologicalAlgebra (the weak
    four lemmas, the two-by-three lemmas); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 816 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category WildCore WildGroupoid WildBifunctor WildEpiStable
  WildAbGroup0Gpd WildAbEnriched WildAbEpiStable.

Local Open Scope wild_scope.
Local Open Scope hierarchy_scope.

(** * 1. Chasing with zero *)

Section Zero.

  Context {A : Type} `{IsAbEpiStable A}.

  (** A morphism that is zero after an epimorphism is zero. *)
  Definition epic_zero {P' P X : A} (e : hom P' P) `{!Epic e} {x : hom P X}
    (p : cat_comp e x $== 0)
    : x $== 0
    := isepic e x 0 (p $@ (precomp_zero e)^$).

  (** A sum [y + (z - y)] is [z]. *)
  Definition plus_minus_0gpd {X Y : A} (y z : hom X Y) : y + (z - y) $== z
    := comm_0gpd y (z - y) $@ inv_gV_g_0gpd z y.

End Zero.

Example epic_zero_id {A : Type} `{IsAbEpiStable A} {P X : A} {x : hom P X}
  (p : cat_comp (cat_id P) x $== 0)
  : epic_zero (cat_id P) p = isepic (cat_id P) x 0 (p $@ (precomp_zero (cat_id P))^$)
  := idpath.

(** * 2. The weak four lemmas *)

Section FourLemma.

  Context {A : Type} `{IsAbEpiStable A}.

  Context {B C D E B' C' D' E' : A}
    (bc : hom B C) (cd : hom C D) (de : hom D E)
    (bc' : hom B' C') (cd' : hom C' D') (de' : hom D' E')
    (g : hom B B') (h : hom C C') (i : hom D D') (j : hom E E')
    (sq2 : cat_comp bc h $== cat_comp g bc')
    (sq3 : cat_comp cd i $== cat_comp h cd')
    (sq4 : cat_comp de j $== cat_comp i de')
    `{!CatIsAbExact cd de} `{!CatIsAbExact bc' cd'} `{!Epic g} `{!Monic j}.

  (** If moreover the bottom right is a complex and [i] is epic, [h] is
      epic. *)
  Definition weak_four_epi {complex_cde' : cat_comp cd' de' $== 0} `{!Epic i}
    : Epic h.
  Proof.
    apply epic_elt_lift; intros P c'.
    (** Lift [c'] then [cd'] through [i] to [d]. *)
    destruct (elt_lift_epic i (cat_comp c' cd')) as [P1 [e1 [d ld]]].
    (** [d] goes to zero in [E], as [j] is monic, so it lifts to [c]. *)
    assert (pd : cat_comp d de $== 0).
    { apply (ismonic' j).
      exact (cat_assoc_opp _ _ _ $@ (d $@L sq4) $@ cat_assoc _ _ _ $@ (ld $@R de')
        $@ cat_assoc_opp _ _ _ $@ (_ $@L cat_assoc_opp _ _ _)
        $@ (_ $@L (c' $@L complex_cde')) $@ (_ $@L precomp_zero c') $@ precomp_zero _). }
    destruct (isabexact P1 d pd) as [P2 [e2 [c lc]]].
    (** The error [c'' - c] then [h], for [c''] the element [c'] moved to
        [P2], goes to zero in [D'], so it lifts to [b']. *)
    set (c'' := cat_comp (hom_epi e2) (cat_comp (hom_epi e1) c')).
    assert (pc : cat_comp c'' cd' $== cat_comp (cat_comp c h) cd').
    { exact (cat_assoc_opp _ _ _ $@ (_ $@L cat_assoc_opp _ _ _) $@ (_ $@L ld^$)
        $@ cat_assoc _ _ _ $@ (lc^$ $@R i) $@ cat_assoc_opp _ _ _ $@ (c $@L sq3)
        $@ cat_assoc _ _ _). }
    destruct (isabexact P2 (c'' - cat_comp c h)
      (postcomp_op_inv cd' _ _ $@ inverse_r_homotopy_0gpd pc)) as [P3 [e3 [b' lb']]].
    (** [b'] lifts through [g] to [b]. *)
    destruct (elt_lift_epic g b') as [P4 [e4 [b lb]]].
    (** The lift is [c] plus [b] then [bc], moved to [P4]. *)
    apply (lift_helper e1), (lift_helper e2), (lift_helper e3), (lift_helper e4).
    refine (P4; (id_epi P4;
      (cat_comp (hom_epi e4) (cat_comp (hom_epi e3) c) + cat_comp b bc; _))).
    refine (postcomp_op h _ _ $@ _ $@ (cat_idl _)^$).
    refine (fmap11 plus (cat_assoc_opp _ _ _ $@ (_ $@L cat_assoc_opp _ _ _)) _
      $@ plus_minus_0gpd _ _).
    exact (cat_assoc_opp _ _ _ $@ (b $@L sq2) $@ cat_assoc _ _ _ $@ (lb $@R bc')
      $@ cat_assoc_opp _ _ _ $@ (_ $@L lb') $@ (_ $@L precomp_op_inv _ _ _)
      $@ precomp_op_inv _ _ _).
  Defined. (* data: a lift, computed with *)

  (** If moreover the top left is a complex and [h] is monic, [i] is
      monic. *)
  Definition weak_four_mono {complex_bcd : cat_comp bc cd $== 0} `{!Monic h}
    : Monic i.
  Proof.
    apply monic_via_elt_isemb_ab; intros P d p.
    (** [d] goes to zero in [E], as [j] is monic, so it lifts to [c]. *)
    assert (pd : cat_comp d de $== 0).
    { apply (ismonic' j).
      exact (cat_assoc_opp _ _ _ $@ (d $@L sq4) $@ cat_assoc _ _ _ $@ (p $@R de')
        $@ postcomp_zero _). }
    destruct (isabexact P d pd) as [P1 [e1 [c lc]]].
    (** [c] then [h] goes to zero in [D'], so it lifts to [b']. *)
    assert (pc : cat_comp (cat_comp c h) cd' $== 0).
    { exact (cat_assoc_opp _ _ _ $@ (c $@L sq3^$) $@ cat_assoc _ _ _ $@ (lc $@R i)
        $@ cat_assoc_opp _ _ _ $@ (_ $@L p) $@ precomp_zero _). }
    destruct (isabexact P1 (cat_comp c h) pc) as [P2 [e2 [b' lb']]].
    (** [b'] lifts through [g] to [b]. *)
    destruct (elt_lift_epic g b') as [P3 [e3 [b lb]]].
    (** As [h] is monic, [b] lifts [c], moved to [P3]. *)
    assert (p' : cat_comp b bc $== cat_comp (hom_epi e3) (cat_comp (hom_epi e2) c)).
    { apply (ismonic h).
      exact (cat_assoc_opp _ _ _ $@ (b $@L sq2) $@ cat_assoc _ _ _ $@ (lb $@R bc')
        $@ cat_assoc_opp _ _ _ $@ (_ $@L lb') $@ (_ $@L cat_assoc _ _ _)
        $@ cat_assoc _ _ _). }
    (** So [d] lifts to [B], and [B -> C -> D] is a complex. *)
    apply (epic_zero (hom_epi e1)), (epic_zero (hom_epi e2)), (epic_zero (hom_epi e3)).
    exact ((_ $@L (_ $@L lc^$)) $@ (_ $@L cat_assoc _ _ _) $@ cat_assoc _ _ _
      $@ (p'^$ $@R cd) $@ cat_assoc_opp _ _ _ $@ (b $@L complex_bcd) $@ precomp_zero b).
  Defined. (* data: a monomorphism's cancellation, computed with *)

End FourLemma.

(** * 3. The two-by-three lemmas *)

Section TwoByThree.

  Context {A : Type} `{IsAbEpiStable A}.

  Context {A1 A2 B1 B2 C1 C2 : A}
    (f1 : hom A1 B1) (g1 : hom B1 C1) (f2 : hom A2 B2) (g2 : hom B2 C2)
    (a : hom A1 A2) (b : hom B1 B2) (c : hom C1 C2)
    (sq1 : cat_comp f1 b $== cat_comp a f2) (sq2 : cat_comp g1 c $== cat_comp b g2)
    `{!Epic a} `{!Monic c}.

  (** If [b] is epic and the top row is exact, the bottom row is
      exact. *)
  Definition two_by_three_epi `{!Epic b} `{!CatIsAbExact f1 g1}
    : CatIsAbExact f2 g2.
  Proof.
    snapply Build_CatIsAbExact.
    - apply (epic_zero a).
      exact (cat_assoc _ _ _ $@ (sq1^$ $@R g2) $@ cat_assoc_opp _ _ _ $@ (f1 $@L sq2^$)
        $@ cat_assoc _ _ _ $@ (isabcomplex $@R c) $@ postcomp_zero c).
    - intros P b2 p.
      destruct (elt_lift_epic b b2) as [P1 [e1 [b1 lb1]]].
      assert (pb : cat_comp b1 g1 $== 0).
      { apply (ismonic' c).
        exact (cat_assoc_opp _ _ _ $@ (b1 $@L sq2) $@ cat_assoc _ _ _ $@ (lb1 $@R g2)
          $@ cat_assoc_opp _ _ _ $@ (_ $@L p) $@ precomp_zero _). }
      destruct (isabexact P1 b1 pb) as [P2 [e2 [a1 la1]]].
      apply (lift_helper e1).
      refine (P2; (e2; (cat_comp a1 a; _))).
      exact (cat_assoc_opp _ _ _ $@ (a1 $@L sq1^$) $@ cat_assoc _ _ _ $@ (la1 $@R b)
        $@ cat_assoc_opp _ _ _ $@ (_ $@L lb1)).
  Defined. (* data: an exact pair, computed with *)

  (** If [b] is monic and the bottom row is exact, the top row is
      exact. *)
  Definition two_by_three_mono `{!Monic b} `{!CatIsAbExact f2 g2}
    : CatIsAbExact f1 g1.
  Proof.
    snapply Build_CatIsAbExact.
    - apply (ismonic' c).
      exact (cat_assoc_opp _ _ _ $@ (f1 $@L sq2) $@ cat_assoc _ _ _ $@ (sq1 $@R g2)
        $@ cat_assoc_opp _ _ _ $@ (a $@L isabcomplex) $@ precomp_zero a).
    - intros P b1 p.
      assert (pb : cat_comp (cat_comp b1 b) g2 $== 0).
      { exact (cat_assoc_opp _ _ _ $@ (b1 $@L sq2^$) $@ cat_assoc _ _ _ $@ (p $@R c)
          $@ postcomp_zero c). }
      destruct (isabexact P (cat_comp b1 b) pb) as [P1 [e1 [a2 la2]]].
      destruct (elt_lift_epic a a2) as [P2 [e2 [a1 la1]]].
      apply (lift_helper e1).
      refine (P2; (e2; (a1; _))).
      apply (ismonic b).
      exact (cat_assoc_opp _ _ _ $@ (a1 $@L sq1) $@ cat_assoc _ _ _ $@ (la1 $@R f2)
        $@ cat_assoc_opp _ _ _ $@ (_ $@L la2) $@ (_ $@L cat_assoc _ _ _)
        $@ cat_assoc _ _ _).
  Defined. (* data: an exact pair, computed with *)

End TwoByThree.
