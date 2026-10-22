(** The twist construction, second part: a symmetric monoidal wild
    category from simpler pieces. Over [WildTwist]'s braiding, twist
    and associator, a right unitor with one coherence against the twist
    gives the left unitor (the braid, then the right unitor) and the
    triangle; a hexagon of twists and braids gives the hexagon; and a
    nine-sided diagram of twists and braids gives the pentagon.
    [WildTwistHexagon] derives a hexagon of twists alone.

    Composition is diagrammatic, as in [WildCore]: Coq-HoTT's
    [g $o f] is [cat_comp f g] here, bracket for bracket.

    Re-proved from Coq-HoTT WildCat.MonoidalTwistConstruction
    ([left_unitor_twist], [triangle_twist], [pentagon_twist],
    [hexagon_twist], [ismonoidal_twist], [issymmetricmonoidal_twist];
    the module names no author).

    Contents:
    1. The left unitor and the triangle
    2. The pentagon
    3. The hexagon and the symmetric monoidal structure
    4. Examples

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildConstructions,
    WildEquiv, WildEquivInstances, WildBifunctor, WildBifunctorCompose,
    WildNatTrans, WildNatEquiv, WildSquare, WildMonoidal, WildBraiding,
    WildTwist; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildConstructions WildEquiv
  WildEquivInstances WildBifunctor WildBifunctorCompose WildNatTrans WildNatEquiv
  WildSquare WildMonoidal WildBraiding WildTwist.

Local Open Scope wild_scope.

Section TwistMonoidal.

  Context {A : Type} `{HasEquivs A} (F : A -> A -> A) (unit : A)
    `{!Is0Bifunctor F, !Is1Bifunctor F, !SymmetricBraiding F}
    (twist : forall a b c, F a (F b c) $-> F b (F a c))
    (twist_twist : forall a b c, cat_comp (twist b a c) (twist a b c) $== cat_id _)
    (twist_nat : forall a a' b b' c c' (f : a $-> a') (g : b $-> b') (h : c $-> c'),
      cat_comp (fmap11 F f (fmap11 F g h)) (twist a' b' c')
      $== cat_comp (twist a b c) (fmap11 F g (fmap11 F f h)))
    `{!RightUnitor F unit}
    (twist_unitor : forall a b, fmap01 F a (cate_fun (right_unitor b))
      $== cat_comp (twist a b unit) (cat_comp (fmap01 F b (cate_fun (right_unitor a))) (braid b a))).

  Local Instance associator_twist_inst : Associator F := associator_twist F twist twist_twist twist_nat.

  Local Notation unfold := (associator_twist'_unfold F twist twist_twist).
  Local Notation moveL_twistL := (moveL_twistL F twist twist_twist).
  Local Notation moveL_twistR := (moveL_twistR F twist twist_twist).
  Local Notation moveR_twistL := (moveR_twistL F twist twist_twist).
  Local Notation moveR_twistR := (moveR_twistR F twist twist_twist).
  Local Notation moveL_fmap01_twistL := (moveL_fmap01_twistL F twist twist_twist).
  Local Notation moveL_fmap01_twistR := (moveL_fmap01_twistR F twist twist_twist).
  Local Notation moveR_fmap01_twistL := (moveR_fmap01_twistL F twist twist_twist).
  Local Notation moveR_fmap01_twistR := (moveR_fmap01_twistR F twist twist_twist).
  Local Notation twist_nat_l := (twist_nat_l F twist twist_nat).
  Local Notation twist_nat_m := (twist_nat_m F twist twist_nat).

  (** * 1. The left unitor and the triangle *)

  (** The braid, then the right unitor. *)
  Definition left_unitor_twist : LeftUnitor F unit.
  Proof.
    snapply Build_NatEquiv'.
    - snapply Build_WildNatTrans.
      + exact (fun a => cat_comp (braid unit a) (cate_fun (right_unitor a))).
      + snapply Build_Is1Natural.
        intros a b f.
        exact (vconcat (braid_nat_r f) (isnat_natequiv right_unitor f)).
    - intros a. exact _.
  Defined. (* data: a left unitor, computed with *)

  Local Existing Instance left_unitor_twist.

  (** The twist's coherence with the right unitor, then the braid's
      naturality. *)
  Definition triangle_twist : TriangleIdentity F unit.
  Proof.
    intros a b.
    refine (_ $@ (unfold a unit b $@R _)^$).
    refine (fmap02 F a (cate_buildequiv_fun _) $@ _); cbn.
    refine (fmap01_comp F _ _ _ $@ _).
    exact ((_ $@L (twist_unitor a b $@ (_ $@L braid_nat_r _))) $@ cat_assoc _ _ _
           $@ cat_assoc _ _ _).
  Defined. (* data: a 2-cell, computed with *)

  (** * 2. The pentagon *)

  Context
    (twist_hexagon : forall a b c,
      cat_comp (fmap01 F b (braid a c)) (cat_comp (twist b c a) (fmap01 F c (braid b a)))
      $== cat_comp (twist b a c) (cat_comp (fmap01 F a (braid b c)) (twist a c b)))
    (twist_9_gon : forall a b c d,
      cat_comp (fmap01 F a (braid b (F c d)))
        (cat_comp (twist a (F c d) b)
           (cat_comp (braid (F c d) (F a b))
              (cat_comp (twist (F a b) c d) (fmap01 F c (braid (F a b) d)))))
      $== cat_comp (fmap01 F a (twist b c d))
            (cat_comp (twist a c (F b d))
               (cat_comp (fmap01 F c (fmap01 F a (braid b d))) (fmap01 F c (twist a d b))))).

  (** Both sides unfolded, the braids and twists are moved across and
      cancelled until what is left is the nine-gon. *)
  Definition pentagon_twist : PentagonIdentity F.
  Proof.
    clear twist_unitor twist_hexagon.
    intros a b c d.
    refine ((_ $@@ _) $@ _ $@ ((fmap02 _ _ _ $@ _)^$ $@@ (_ $@@ (fmap20 _ _ _ $@ _))^$)).
    1,2,4,6,7: apply unfold.
    2: exact (fmap01_comp _ _ _ _ $@ (fmap01_comp _ _ _ _ $@R _)).
    2: exact (fmap10_comp _ _ _ _ $@ (fmap10_comp _ _ _ _ $@R _)).
    cbn.
    (** Brackets to the right on both sides. *)
    refine (cat_assoc _ _ _ $@ _).
    refine ((cat_assoc _ _ _ $@R _) $@ _).
    do 4 refine ((cat_assoc _ _ _)^$ $@ _).
    refine (_ $@ (_ $@L (_ $@L cat_assoc _ _ _))).
    do 2 refine (_ $@ (_ $@L cat_assoc _ _ _)).
    do 2 refine (_ $@ cat_assoc _ _ _).
    (** Two braids next to each other cancel. *)
    apply moveL_fmap01_fmap01_braidR.
    apply moveL_fmap01_twistR.
    refine (_ $@ (cat_assoc _ _ _)^$).
    refine (_ $@ ((_ $@R _) $@ cat_idl _)^$).
    2: refine ((fmap01_comp _ _ _ _)^$ $@ fmap02 _ _ _ $@ fmap01_id _ _ _).
    2: apply braid_braid.
    apply moveL_twistR.
    refine (_ $@ (cat_assoc _ _ _)^$).
    refine (_ $@ (_ $@R _)).
    2: apply braid_nat_r.
    refine (_ $@ cat_assoc _ _ _).
    apply moveL_fmap01_fmap01_braidR.
    refine (_ $@ (cat_assoc _ _ _)^$).
    refine (_ $@ (_ $@R _)).
    2: apply braid_nat_r.
    refine (_ $@ cat_assoc _ _ _).
    apply moveL_fmap01_twistR.
    refine (_ $@ _).
    2: apply braid_nat_r.
    (** Putting them back. *)
    apply moveR_fmap01_twistR.
    apply moveR_fmap01_fmap01_braidR.
    apply moveR_twistR.
    apply moveR_fmap01_twistR.
    (** Two braids on the left swap, and the twist is natural. *)
    refine (cat_assoc _ _ _ $@ _).
    refine ((_ $@R _) $@ _).
    1: refine ((fmap01_comp _ _ _ _)^$ $@ fmap02 _ _ _ $@ fmap01_comp _ _ _ _).
    1: apply braid_nat_r.
    refine ((cat_assoc _ _ _)^$ $@ _).
    apply moveR_fmap01_braidR.
    refine (cat_assoc _ _ _ $@ _).
    refine ((_ $@R _) $@ _).
    1: apply twist_nat_m.
    refine ((cat_assoc _ _ _)^$ $@ _).
    apply moveR_twistR.
    refine (cat_assoc _ _ _ $@ _).
    refine ((_ $@R _) $@ _).
    1: apply braid_nat_l.
    refine ((cat_assoc _ _ _)^$ $@ _).
    apply moveR_braidR.
    refine (cat_assoc _ _ _ $@ _).
    refine ((_ $@R _) $@ cat_idl _ $@ _).
    1: refine ((fmap01_comp _ _ _ _)^$ $@ fmap02 _ _ _ $@ fmap01_id _ _ _).
    1: apply braid_braid.
    apply moveL_braidR.
    apply moveL_twistR.
    apply moveL_fmap01_braidR.
    (** The inner braid on the left cancels. *)
    do 4 refine (_ $@ (cat_assoc _ _ _)^$).
    do 3 refine (cat_assoc _ _ _ $@ _).
    refine (_ $@R _).
    apply moveR_twistL.
    do 4 refine (_ $@ cat_assoc _ _ _).
    refine ((cat_assoc _ _ _)^$ $@ _).
    (** Terms moved round to a 2-cell between maps
        [F a (F b (F c d)) $-> F c (F d (F a b))]. *)
    apply moveL_fmap01_twistR.
    apply moveL_twistR.
    do 2 refine (_ $@ (cat_assoc _ _ _)^$).
    do 3 refine (cat_assoc _ _ _ $@ _).
    apply moveL_twistL.
    refine (_ $@ cat_assoc _ _ _).
    do 4 refine ((cat_assoc _ _ _)^$ $@ _).
    apply moveR_twistR.
    apply moveR_fmap01_twistR.
    do 3 refine (_ $@ (cat_assoc _ _ _)^$).
    do 2 refine (cat_assoc _ _ _ $@ _).
    apply moveL_fmap01_braidL.
    do 2 refine (_ $@ cat_assoc _ _ _).
    do 3 refine ((cat_assoc _ _ _)^$ $@ _).
    apply twist_9_gon.
  Defined. (* data: a 2-cell, computed with *)

  (** * 3. The hexagon and the symmetric monoidal structure *)

  (** Both sides of the hexagon, unfolded, reduce to the twist's
      hexagon: on the left by the braid's naturality, on the right by
      cancelling two braids. *)
  Definition hexagon_twist : HexagonIdentity F.
  Proof.
    clear twist_unitor twist_9_gon.
    intros a b c.
    refine ((_ $@L (unfold b a c $@R _)) $@ _ $@ (unfold b c a $@@ (_ $@L unfold a b c))^$).
    assert (L : cat_comp (cat_comp (cat_comp (fmap01 F b (braid a c)) (twist b c a))
                            (braid c (F b a))) (fmap10 F (braid b a) c)
                $== cat_comp (cat_comp (fmap01 F b (braid a c))
                                (cat_comp (twist b c a) (fmap01 F c (braid b a))))
                      (braid c (F a b))).
    { exact (cat_assoc_opp _ _ _ $@ (_ $@L (braid_nat_r _)^$) $@ cat_assoc _ _ _
             $@ (cat_assoc_opp _ _ _ $@R _)). }
    refine ((_ $@L (L $@ (twist_hexagon a b c $@R _))) $@ _).
    refine (_ $@ (cat_assoc_opp _ _ _
                  $@ (_ $@L (cat_assoc _ _ _ $@ (braid_braid _ _ $@R _) $@ cat_idl _)))^$).
    exact ((_ $@L cat_assoc_opp _ _ _) $@ cat_assoc _ _ _).
  Defined. (* data: a 2-cell, computed with *)

  Definition ismonoidal_twist : IsMonoidal A F unit
    := Build_IsMonoidal A _ _ _ _ _ _ F unit _ _ _ _ _ triangle_twist pentagon_twist.

  Definition issymmetricmonoidal_twist : IsSymmetricMonoidal A F unit
    := Build_IsSymmetricMonoidal A _ _ _ _ _ _ F unit ismonoidal_twist _ hexagon_twist.

End TwistMonoidal.

(** * 4. Examples *)

Example left_unitor_twist_fun {A : Type} `{HasEquivs A} (F : A -> A -> A) (unit : A)
  `{!Is0Bifunctor F, !Is1Bifunctor F, !SymmetricBraiding F, !RightUnitor F unit} (a : A)
  : cate_fun (left_unitor_twist F unit a)
    $== cat_comp (braid unit a) (cate_fun (right_unitor a))
  := cate_buildequiv_fun _.
