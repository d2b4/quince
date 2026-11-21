(** The twist construction, third part: a hexagon of twists alone.
    Given [WildTwist]'s braiding and twist, the twist's hexagon against
    the braid and the nine-gon of [WildTwistMonoidal], the two ways of
    reversing the first three of four factors agree:
    [F a (F b (F c d)) $-> F c (F b (F a d))] by twists in the order
    inner, outer, inner and outer, inner, outer.

    Composition is diagrammatic, as in [WildCore]: Coq-HoTT's
    [g $o f] is [cat_comp f g] here, bracket for bracket.

    Re-proved from Coq-HoTT WildCat.MonoidalTwistConstruction
    ([twist_hex']; the module names no author). The steps are
    Coq-HoTT's with the whiskerings mirrored, except one, where the
    diagrammatic brackets put the braid to cancel on the other side.

    Contents:
    1. The hexagon of twists
    2. Example

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.MonoidalTwistConstruction
    (`twist_hex'`); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 525
    upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildEquiv WildBifunctor WildSquare
  WildMonoidal WildBraiding WildTwist.

Local Open Scope wild_scope.

Section TwistHexagon.

  Context {A : Type} `{HasEquivs A} (F : A -> A -> A)
    `{!Is0Bifunctor F, !Is1Bifunctor F, !SymmetricBraiding F}
    (twist : forall a b c, F a (F b c) $-> F b (F a c))
    (twist_twist : forall a b c, cat_comp (twist b a c) (twist a b c) $== cat_id _)
    (twist_nat : forall a a' b b' c c' (f : a $-> a') (g : b $-> b') (h : c $-> c'),
      cat_comp (fmap11 F f (fmap11 F g h)) (twist a' b' c')
      $== cat_comp (twist a b c) (fmap11 F g (fmap11 F f h)))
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

  Local Notation moveL_twistR := (moveL_twistR F twist twist_twist).
  Local Notation moveR_twistR := (moveR_twistR F twist twist_twist).
  Local Notation moveL_fmap01_twistR := (moveL_fmap01_twistR F twist twist_twist).
  Local Notation moveR_fmap01_twistL := (moveR_fmap01_twistL F twist twist_twist).
  Local Notation moveR_twistL := (moveR_twistL F twist twist_twist).
  Local Notation twist_nat_l := (twist_nat_l F twist twist_nat).

  (** * 1. The hexagon of twists *)

  Definition twist_hex' (a b c d : A)
    : cat_comp (fmap01 F a (twist b c d))
        (cat_comp (twist a c (F b d)) (fmap01 F c (twist a b d)))
      $== cat_comp (twist a b (F c d))
            (cat_comp (fmap01 F b (twist a c d)) (twist b c (F a d))).
  Proof.
    (** The last twist on the right, and the first on the left, through
        the twist's hexagon. *)
    assert (p : twist a b (F c d)
      $== cat_comp (fmap01 F a (braid b (F c d)))
            (cat_comp (twist a (F c d) b)
               (cat_comp (fmap01 F (F c d) (braid a b))
                  (cat_comp (twist (F c d) b a) (fmap01 F b (braid (F c d) a)))))).
    { apply moveL_fmap01_braidR. apply moveL_twistR. symmetry. apply twist_hexagon. }
    refine (_ $@ (p^$ $@R _)); clear p.
    assert (p : fmap01 F c (twist a b d)
      $== cat_comp (cat_comp (fmap01 F c (fmap01 F a (braid b d)))
                      (cat_comp (fmap01 F c (twist a d b)) (fmap01 F c (fmap01 F d (braid a b)))))
            (cat_comp (fmap01 F c (twist d b a)) (fmap01 F c (fmap01 F b (braid d a))))).
    { refine (_ $@ ((_ $@L fmap01_comp F c _ _) $@R _)).
      refine (_ $@ (_ $@L fmap01_comp F c _ _)).
      refine (_ $@ (fmap01_comp F c _ _ $@R _)).
      refine (fmap02 F _ _ $@ fmap01_comp F c _ _).
      refine (_ $@ cat_assoc_opp _ _ _).
      apply moveL_fmap01_braidL.
      symmetry.
      apply moveR_twistL.
      exact (twist_hexagon b a d $@ cat_assoc _ _ _). }
    refine ((_ $@L (_ $@L p)) $@ _); clear p.
    (** Terms moved round to a symmetric fourteen-gon. *)
    do 3 refine (cat_assoc _ _ _ $@ _).
    apply moveR_fmap01_fmap01_braidL.
    apply moveR_fmap01_twistL.
    refine (cat_assoc_opp _ _ _ $@ _).
    do 3 refine (_ $@ cat_assoc _ _ _).
    apply moveL_fmap01_braidR.
    refine (_ $@ cat_assoc _ _ _).
    apply moveL_twistR.
    refine (_ $@ cat_assoc _ _ _).
    apply moveL_fmap01_braidR.
    refine (_ $@ cat_assoc _ _ _).
    apply moveL_twistR.
    apply moveL_fmap01_braidR.
    refine (_ $@ cat_assoc _ _ _).
    apply moveR_fmap01_braidR.
    apply moveR_twistR.
    apply moveR_fmap01_braidR.
    do 5 refine (cat_assoc _ _ _ $@ _).
    do 4 refine ((cat_assoc_opp _ _ _ $@R _) $@ _).
    (** The nine-gon rewrites both sides. *)
    assert (p : forall a' b',
      cat_comp (braid (F c d) (F b' a'))
        (cat_comp (twist (F b' a') c d) (fmap01 F c (braid (F b' a') d)))
      $== cat_comp (twist (F c d) b' a')
            (cat_comp (fmap01 F b' (braid (F c d) a'))
               (cat_comp (fmap01 F b' (twist a' c d))
                  (cat_comp (twist b' c (F a' d))
                     (cat_comp (fmap01 F c (fmap01 F b' (braid a' d)))
                        (fmap01 F c (twist b' d a'))))))).
    { intros. apply moveL_twistR. apply moveL_fmap01_braidR. apply twist_9_gon. }
    refine (((p b a)^$ $@R _) $@ _).
    refine (_ $@ (_ $@L p a b)); clear p.
    (** What is left is three naturality squares. *)
    change (cat_comp ?x ?w $== cat_comp ?z ?y) with (Square z w x y).
    refine (hconcat (transpose (braid_nat_r _)) _).
    refine (hconcat (transpose (twist_nat_l _ _ _)) _).
    exact (fmap01_square F (transpose (braid_nat_l _))).
  Defined. (* data: a 2-cell, computed with *)

End TwistHexagon.

(** * 2. Example *)

(** With all four factors equal, both sides start from the same object. *)
Example twist_hex'_diag {A : Type} `{HasEquivs A} (F : A -> A -> A)
  `{!Is0Bifunctor F, !Is1Bifunctor F, !SymmetricBraiding F}
  (twist : forall a b c, F a (F b c) $-> F b (F a c))
  (twist_twist : forall a b c, cat_comp (twist b a c) (twist a b c) $== cat_id _)
  (twist_nat : forall a a' b b' c c' (f : a $-> a') (g : b $-> b') (h : c $-> c'),
    cat_comp (fmap11 F f (fmap11 F g h)) (twist a' b' c')
    $== cat_comp (twist a b c) (fmap11 F g (fmap11 F f h)))
  twist_hexagon twist_9_gon (a : A)
  : cat_comp (fmap01 F a (twist a a a))
      (cat_comp (twist a a (F a a)) (fmap01 F a (twist a a a)))
    $== cat_comp (twist a a (F a a))
          (cat_comp (fmap01 F a (twist a a a)) (twist a a (F a a)))
  := twist_hex' F twist twist_twist twist_nat twist_hexagon twist_9_gon a a a a.
