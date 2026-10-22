(** The 3×3 lemmas in an abelian epi-stable wild category, as Mac Lane
    presents them in *Homology*. Given a commuting grid

<<
  X00 --f0i--> X01 --f0j--> X02
   |fi0         |fi1         |fi2
   v            v            v
  X10 --f1i--> X11 --f1j--> X12
   |fj0         |fj1         |fj2
   v            v            v
  X20 --f2i--> X21 --f2j--> X22
>>

    if the columns and the last two rows are short exact, the top row
    is short exact; if the columns and the outer rows are short exact
    and the middle row is a complex, the middle row is short exact.
    Each conclusion is proved in three parts (monic, exact, epic), each
    from the part of the hypotheses it uses.

    Every proof is a diagram chase with generalized elements, written
    as in [WildFourLemma]: each lift is taken after an epimorphism, and
    the goal is moved along that epimorphism with [lift_helper].

    Composition is diagrammatic, as in [WildCore]: [cat_comp f g] is
    [f] then [g], where Coq-HoTT writes [g $o f]; the square
    [sq1 : cat_comp f0i fi1 $== cat_comp fi0 f1i] is Coq-HoTT's
    [fi1 $o f0i $== f1i $o fi0].

    Re-proved from Coq-HoTT WildCat.HomologicalAlgebra, section
    ThreeByThree ([three_by_three_monic], [three_by_three_ex],
    [three_by_three_epi], [middle_three_by_three_mono],
    [middle_three_by_three_ex], [middle_three_by_three_epi]; the module
    names no author). Coq-HoTT chases with its [fix_lift] tactic, which
    rewrites with [WildCat.SetoidRewrite]; here each chase composes its
    2-cells by hand.

    Contents:
    1. The top row
    2. The middle row

    Layer: Categories.
    Dependencies: Hierarchy Operations, Notations; Categories Category,
    WildCore, WildGroupoid, WildBifunctor, WildEpiStable, WildAbGroup0Gpd,
    WildAbEnriched, WildAbEpiStable, WildFourLemma; HoTT Basics.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category WildCore WildGroupoid WildBifunctor WildEpiStable
  WildAbGroup0Gpd WildAbEnriched WildAbEpiStable WildFourLemma.

Local Open Scope wild_scope.
Local Open Scope hierarchy_scope.

Section ThreeByThree.

  Context {A : Type} `{Is1Cat A}.

  Context {X00 X01 X02 X10 X11 X12 X20 X21 X22 : A}
    (f0i : hom X00 X01) (f0j : hom X01 X02)
    (fi0 : hom X00 X10) (fi1 : hom X01 X11) (fi2 : hom X02 X12)
    (f1i : hom X10 X11) (f1j : hom X11 X12)
    (fj0 : hom X10 X20) (fj1 : hom X11 X21) (fj2 : hom X12 X22)
    (f2i : hom X20 X21) (f2j : hom X21 X22)
    (sq1 : cat_comp f0i fi1 $== cat_comp fi0 f1i)
    (sq2 : cat_comp f0j fi2 $== cat_comp fi1 f1j)
    (sq3 : cat_comp f1i fj1 $== cat_comp fj0 f2i)
    (sq4 : cat_comp f1j fj2 $== cat_comp fj1 f2j).

  (** * 1. The top row *)

  (** If [fi0], [fi1] and [f1i] are monic, so is [f0i]. *)
  Definition three_by_three_monic `{!Monic f1i} `{!Monic fi0} `{!Monic fi1}
    : Monic f0i.
  Proof.
    snapply (monic_cancel f0i fi1).
    exact (monic_homotopic _ _ sq1^$).
  Defined. (* data: a cancellation map, computed with *)

  Context `{!IsAbEpiStable A}.

  (** If [f2i], [fi1] and [fi2] are monic, the first column and the
      middle row are exact and the middle column is a complex, the top
      row is exact. *)
  Definition three_by_three_ex `{!Monic f2i} `{!Monic fi1} `{!Monic fi2}
    `{!CatIsAbExact fi0 fj0} `{!CatIsAbExact f1i f1j}
    {q : cat_comp fi1 fj1 $== 0}
    : CatIsAbExact f0i f0j.
  Proof.
    snapply Build_CatIsAbExact.
    - apply (ismonic' fi2).
      exact (cat_assoc_opp _ _ _ $@ (f0i $@L sq2) $@ cat_assoc _ _ _ $@ (sq1 $@R f1j)
        $@ cat_assoc_opp _ _ _ $@ (fi0 $@L isabcomplex) $@ precomp_zero fi0).
    - intros P x01 p.
      (** [x01] then [fi1] goes to zero in [X12], so it lifts to [x10]. *)
      assert (pa : cat_comp (cat_comp x01 fi1) f1j $== 0).
      { exact (cat_assoc_opp _ _ _ $@ (x01 $@L sq2^$) $@ cat_assoc _ _ _ $@ (p $@R fi2)
          $@ postcomp_zero fi2). }
      destruct (isabexact P (cat_comp x01 fi1) pa) as [P1 [e1 [x10 lx10]]].
      (** [x10] goes to zero in [X20], as [f2i] is monic, so it lifts to
          [x00]. *)
      assert (pb : cat_comp x10 fj0 $== 0).
      { apply (ismonic' f2i).
        exact (cat_assoc_opp _ _ _ $@ (x10 $@L sq3^$) $@ cat_assoc _ _ _ $@ (lx10 $@R fj1)
          $@ cat_assoc_opp _ _ _ $@ (_ $@L cat_assoc_opp _ _ _) $@ (_ $@L (x01 $@L q))
          $@ (_ $@L precomp_zero x01) $@ precomp_zero _). }
      destruct (isabexact P1 x10 pb) as [P2 [e2 [x00 lx00]]].
      (** As [fi1] is monic, [x00] lifts [x01]. *)
      apply (lift_helper e1).
      refine (P2; (e2; (x00; _))).
      apply (ismonic fi1).
      exact (cat_assoc_opp _ _ _ $@ (x00 $@L sq1) $@ cat_assoc _ _ _ $@ (lx00 $@R f1i)
        $@ cat_assoc_opp _ _ _ $@ (_ $@L lx10) $@ (_ $@L cat_assoc _ _ _)
        $@ cat_assoc _ _ _).
  Defined. (* data: an exact pair, computed with *)

  (** If [fi2] is monic, [f1j] and [fj0] epic, the last column and the
      middle row complexes, and the middle column and the bottom row
      exact, [f0j] is epic. *)
  Definition three_by_three_epi `{!Monic fi2} `{!Epic f1j} `{!Epic fj0}
    {complex_f_2 : cat_comp fi2 fj2 $== 0} {complex_f1_ : cat_comp f1i f1j $== 0}
    `{!CatIsAbExact fi1 fj1} `{!CatIsAbExact f2i f2j}
    : Epic f0j.
  Proof.
    apply epic_elt_lift; intros P x02.
    (** Lift [x02] then [fi2] through [f1j] to [x11]. *)
    destruct (elt_lift_epic f1j (cat_comp x02 fi2)) as [P1 [e1 [x11 lx11]]].
    (** [x11] then [fj1] goes to zero in [X22], so it lifts to [x20]. *)
    assert (pa : cat_comp (cat_comp x11 fj1) f2j $== 0).
    { exact (cat_assoc_opp _ _ _ $@ (x11 $@L sq4^$) $@ cat_assoc _ _ _ $@ (lx11 $@R fj2)
        $@ cat_assoc_opp _ _ _ $@ (_ $@L cat_assoc_opp _ _ _)
        $@ (_ $@L (x02 $@L complex_f_2)) $@ (_ $@L precomp_zero x02) $@ precomp_zero _). }
    destruct (isabexact P1 (cat_comp x11 fj1) pa) as [P2 [e2 [x20 lx20]]].
    (** [x20] lifts through [fj0] to [x10]. *)
    destruct (elt_lift_epic fj0 x20) as [P3 [e3 [x10 lx10]]].
    (** The error [x11' - x10 f1i], for [x11'] the element [x11] moved
        to [P3], goes to zero in [X21], so it lifts to [x01]. *)
    set (x11' := cat_comp (hom_epi e3) (cat_comp (hom_epi e2) x11)).
    assert (pb : cat_comp x11' fj1 $== cat_comp (cat_comp x10 f1i) fj1).
    { exact ((cat_assoc_opp _ _ _ $@ (x10 $@L sq3) $@ cat_assoc _ _ _ $@ (lx10 $@R f2i)
        $@ cat_assoc_opp _ _ _ $@ (_ $@L lx20) $@ (_ $@L cat_assoc _ _ _)
        $@ cat_assoc _ _ _)^$). }
    destruct (isabexact P3 (x11' - cat_comp x10 f1i)
      (postcomp_op_inv fj1 _ _ $@ inverse_r_homotopy_0gpd pb)) as [P4 [e4 [x01 lx01]]].
    (** As [fi2] is monic, [x01] lifts [x02]. *)
    apply (lift_helper e1), (lift_helper e2), (lift_helper e3).
    refine (P4; (e4; (x01; _))).
    apply (ismonic fi2).
    refine (cat_assoc_opp _ _ _ $@ (x01 $@L sq2) $@ cat_assoc _ _ _ $@ (lx01 $@R f1j)
      $@ cat_assoc_opp _ _ _ $@ (_ $@L postcomp_op_inv f1j _ _) $@ _).
    refine ((_ $@L fmap01 plus _ (fmap neg (cat_assoc_opp _ _ _ $@ (x10 $@L complex_f1_)
      $@ precomp_zero x10))) $@ (_ $@L mon_unit_l_inv_0gpd) $@ _).
    exact ((_ $@L (cat_assoc_opp _ _ _ $@ (_ $@L cat_assoc_opp _ _ _)
      $@ (_ $@L (_ $@L lx11)))) $@ (_ $@L (_ $@L (_ $@L cat_assoc _ _ _)))
      $@ (_ $@L (_ $@L cat_assoc _ _ _)) $@ (_ $@L cat_assoc _ _ _) $@ cat_assoc _ _ _).
  Defined. (* data: a cancellation map, computed with *)

  (** * 2. The middle row *)

  (** If [f0i], [f2i] and [fi1] are monic and the first column is
      exact, [f1i] is monic. *)
  Definition middle_three_by_three_mono
    `{!Monic f0i} `{!Monic f2i} `{!Monic fi1}
    `{!CatIsAbExact fi0 fj0}
    : Monic f1i.
  Proof.
    apply monic_via_elt_isemb_ab; intros P x10 p.
    (** [x10] goes to zero in [X20], as [f2i] is monic, so it lifts to
        [x00]. *)
    assert (pa : cat_comp x10 fj0 $== 0).
    { apply (ismonic' f2i).
      exact (cat_assoc_opp _ _ _ $@ (x10 $@L sq3^$) $@ cat_assoc _ _ _ $@ (p $@R fj1)
        $@ postcomp_zero fj1). }
    destruct (isabexact P x10 pa) as [P1 [e1 [x00 lx00]]].
    (** [x00] goes to zero in [X11], so it is zero, as [f0i] then [fi1]
        is monic; so is [x10], moved to [P1]. *)
    assert (pb : x00 $== 0).
    { apply (ismonic' (cat_comp f0i fi1)).
      exact ((x00 $@L sq1) $@ cat_assoc _ _ _ $@ (lx00 $@R f1i) $@ cat_assoc_opp _ _ _
        $@ (_ $@L p) $@ precomp_zero _). }
    apply (epic_zero (hom_epi e1)).
    exact (lx00^$ $@ (pb $@R fi0) $@ postcomp_zero fi0).
  Defined. (* data: a monomorphism's cancellation, computed with *)

  (** If the middle row is a complex, [fj0] is epic, [fi2] monic, and
      the outer rows and the middle column exact, the middle row is
      exact. *)
  Definition middle_three_by_three_ex {cpx : cat_comp f1i f1j $== 0}
    `{!Epic fj0} `{!Monic fi2} `{!CatIsAbExact f0i f0j}
    `{!CatIsAbExact f2i f2j} `{!CatIsAbExact fi1 fj1}
    : CatIsAbExact f1i f1j.
  Proof.
    snapply (Build_CatIsAbExact _ _ _ _ _ cpx).
    intros P x11 p.
    (** [x11] then [fj1] goes to zero in [X22], so it lifts to [x20]. *)
    assert (pa : cat_comp (cat_comp x11 fj1) f2j $== 0).
    { exact (cat_assoc_opp _ _ _ $@ (x11 $@L sq4^$) $@ cat_assoc _ _ _ $@ (p $@R fj2)
        $@ postcomp_zero fj2). }
    destruct (isabexact P (cat_comp x11 fj1) pa) as [P1 [e1 [x20 lx20]]].
    (** [x20] lifts through [fj0] to [x10]. *)
    destruct (elt_lift_epic fj0 x20) as [P2 [e2 [x10 lx10]]].
    (** The error [x11' - x10 f1i], for [x11'] the element [x11] moved
        to [P2], goes to zero in [X21], so it lifts to [x01]. *)
    set (x11' := cat_comp (hom_epi e2) (cat_comp (hom_epi e1) x11)).
    assert (pb : cat_comp x11' fj1 $== cat_comp (cat_comp x10 f1i) fj1).
    { exact ((cat_assoc_opp _ _ _ $@ (x10 $@L sq3) $@ cat_assoc _ _ _ $@ (lx10 $@R f2i)
        $@ cat_assoc_opp _ _ _ $@ (_ $@L lx20) $@ (_ $@L cat_assoc _ _ _)
        $@ cat_assoc _ _ _)^$). }
    destruct (isabexact P2 (x11' - cat_comp x10 f1i)
      (postcomp_op_inv fj1 _ _ $@ inverse_r_homotopy_0gpd pb)) as [P3 [e3 [x01 lx01]]].
    (** [x01] goes to zero in [X12], as [fi2] is monic, so it lifts to
        [x00]. *)
    assert (pc : cat_comp x01 f0j $== 0).
    { apply (ismonic' fi2).
      refine (cat_assoc_opp _ _ _ $@ (x01 $@L sq2) $@ cat_assoc _ _ _ $@ (lx01 $@R f1j)
        $@ cat_assoc_opp _ _ _ $@ (_ $@L postcomp_op_inv f1j _ _) $@ _).
      exact ((_ $@L (fmap11 plus (cat_assoc_opp _ _ _ $@ (_ $@L cat_assoc_opp _ _ _)
          $@ (_ $@L (_ $@L p)) $@ (_ $@L precomp_zero _) $@ precomp_zero _)
          (fmap neg (cat_assoc_opp _ _ _ $@ (x10 $@L cpx) $@ precomp_zero x10))
          $@ mon_unit_l_inv_0gpd)) $@ precomp_zero _). }
    destruct (isabexact P3 x01 pc) as [P4 [e4 [x00 lx00]]].
    (** The lift is [x00] then [fi0] plus [x10], moved to [P4]. *)
    apply (lift_helper e1), (lift_helper e2), (lift_helper e3).
    refine (P4; (e4;
      (cat_comp x00 fi0 + cat_comp (hom_epi e4) (cat_comp (hom_epi e3) x10); _))).
    refine (postcomp_op f1i _ _ $@ _).
    refine (fmap10 plus (cat_assoc_opp _ _ _ $@ (x00 $@L sq1^$) $@ cat_assoc _ _ _
      $@ (lx00 $@R fi1) $@ cat_assoc_opp _ _ _ $@ (_ $@L lx01)
      $@ (_ $@L precomp_op_inv _ _ _) $@ precomp_op_inv _ _ _) _ $@ _).
    exact (fmap01 plus _ (cat_assoc_opp _ _ _ $@ (_ $@L cat_assoc_opp _ _ _))
      $@ inv_gV_g_0gpd _ _).
  Defined. (* data: an exact pair, computed with *)

  (** If [f0j], [f2j] and [fj1] are epic and the last column is exact,
      [f1j] is epic. *)
  Definition middle_three_by_three_epi `{!Epic f0j} `{!Epic f2j}
    `{!Epic fj1} `{!CatIsAbExact fi2 fj2}
    : Epic f1j.
  Proof.
    apply epic_elt_lift; intros P x12.
    (** Lift [x12] then [fj2] through [fj1] then [f2j] to [x11]. *)
    destruct (elt_lift_epic (cat_comp fj1 f2j) (cat_comp x12 fj2)) as [P1 [e1 [x11 lx11]]].
    (** The error [x12' - x11 f1j], for [x12'] the element [x12] moved
        to [P1], goes to zero in [X22], so it lifts to [x02]. *)
    set (x12' := cat_comp (hom_epi e1) x12).
    assert (pa : cat_comp x12' fj2 $== cat_comp (cat_comp x11 f1j) fj2).
    { exact (cat_assoc_opp _ _ _ $@ lx11^$ $@ (x11 $@L sq4^$) $@ cat_assoc _ _ _). }
    destruct (isabexact P1 (x12' - cat_comp x11 f1j)
      (postcomp_op_inv fj2 _ _ $@ inverse_r_homotopy_0gpd pa)) as [P2 [e2 [x02 lx02]]].
    (** [x02] lifts through [f0j] to [x01]. *)
    destruct (elt_lift_epic f0j x02) as [P3 [e3 [x01 lx01]]].
    (** The lift is [x01] then [fi1] plus [x11], moved to [P3]. *)
    apply (lift_helper e1).
    refine (P3; ((cat_comp (hom_epi e3) (hom_epi e2); epic_compose _ _);
      (cat_comp x01 fi1 + cat_comp (hom_epi e3) (cat_comp (hom_epi e2) x11); _))).
    refine (postcomp_op f1j _ _ $@ _).
    refine (fmap10 plus (cat_assoc_opp _ _ _ $@ (x01 $@L sq2^$) $@ cat_assoc _ _ _
      $@ (lx01 $@R fi2) $@ cat_assoc_opp _ _ _ $@ (_ $@L lx02)
      $@ (_ $@L precomp_op_inv _ _ _) $@ precomp_op_inv _ _ _) _ $@ _).
    refine (fmap01 plus _ (cat_assoc_opp _ _ _ $@ (_ $@L cat_assoc_opp _ _ _)) $@ _).
    exact (inv_gV_g_0gpd _ _ $@ cat_assoc _ _ _).
  Defined. (* data: a cancellation map, computed with *)

End ThreeByThree.
