(** The twist construction, first part: a bifunctor [F] on a wild
    1-category with a symmetric braiding and a twist
    [F a (F b c) $-> F b (F a c)], its own inverse and natural in all
    three variables, has an associator. The twist is an equivalence and
    natural in each variable; composites with a twist, alone or under
    the tensor in the second variable, move across a 2-cell; and the
    associator is [fmap01 F a (braid b c)], then [twist a c b], then
    [braid c (F a b)]. [WildTwistMonoidal] adds a right unitor and the
    twist's coherences and builds a symmetric monoidal structure.

    Composition is diagrammatic, as in [WildCore]: Coq-HoTT's
    [g $o f] is [cat_comp f g] here, bracket for bracket, so its
    [(_ $@L p)] is [(p $@R _)]. The move lemmas are [WildBraiding]'s
    cancellations of a section, where Coq-HoTT goes through the bundled
    equivalence [twiste] and its monic and epic laws.

    Re-proved from Coq-HoTT WildCat.MonoidalTwistConstruction
    ([twiste], [twist_nat_l], [twist_nat_m], [twist_nat_r],
    [moveL_twistL], [moveL_twistR], [moveR_twistL], [moveR_twistR],
    [moveL_fmap01_twistL], [moveL_fmap01_twistR],
    [moveR_fmap01_twistL], [moveR_fmap01_twistR], [associator_twist'],
    [associator_twist'_unfold], [associator_twist]; the module names no
    author).

    Contents:
    1. The twist as an equivalence, and its finer naturality
    2. Moving twists across 2-cells
    3. The associator
    4. Example

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildProd, WildEquiv,
    WildEquivFunctor, WildEquivInstances, WildBifunctor,
    WildBifunctorCompose, WildNatTrans, WildNatEquiv, WildSquare,
    WildMonoidal, WildBraiding; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildProd WildEquiv WildEquivFunctor
  WildEquivInstances WildBifunctor WildBifunctorCompose WildNatTrans WildNatEquiv
  WildSquare WildMonoidal WildBraiding.

Local Open Scope wild_scope.

Section Twist.

  Context {A : Type} `{HasEquivs A} (F : A -> A -> A)
    `{!Is0Bifunctor F, !Is1Bifunctor F, !SymmetricBraiding F}
    (twist : forall a b c, F a (F b c) $-> F b (F a c))
    (twist_twist : forall a b c, cat_comp (twist b a c) (twist a b c) $== cat_id _)
    (twist_nat : forall a a' b b' c c' (f : a $-> a') (g : b $-> b') (h : c $-> c'),
      cat_comp (fmap11 F f (fmap11 F g h)) (twist a' b' c')
      $== cat_comp (twist a b c) (fmap11 F g (fmap11 F f h))).

  (** * 1. The twist as an equivalence, and its finer naturality *)

  Definition twiste (a b c : A) : F a (F b c) $<~> F b (F a c)
    := cate_adjointify (twist a b c) (twist b a c) (twist_twist a b c) (twist_twist b a c).

  Definition twist_nat_l {a a' : A} (f : a $-> a') (b c : A)
    : cat_comp (fmap10 F f (F b c)) (twist a' b c)
      $== cat_comp (twist a b c) (fmap01 F b (fmap10 F f c)).
  Proof.
    refine ((_^$ $@R _) $@ twist_nat a a' b b c c f (cat_id _) (cat_id _) $@ (_ $@L _)).
    - exact (fmap12 F f (fmap11_id F b c) $@ fmap10_is_fmap11 F f _).
    - exact (fmap12 F _ (fmap10_is_fmap11 F f c) $@ fmap01_is_fmap11 F b _).
  Defined. (* data: a 2-cell, computed with *)

  Definition twist_nat_m (a : A) {b b' : A} (g : b $-> b') (c : A)
    : cat_comp (fmap01 F a (fmap10 F g c)) (twist a b' c)
      $== cat_comp (twist a b c) (fmap10 F g (F a c)).
  Proof.
    refine ((_^$ $@R _) $@ twist_nat a a b b' c c (cat_id _) g (cat_id _) $@ (_ $@L _)).
    - exact (fmap12 F _ (fmap10_is_fmap11 F g c) $@ fmap01_is_fmap11 F a _).
    - exact (fmap12 F g (fmap11_id F a c) $@ fmap10_is_fmap11 F g _).
  Defined. (* data: a 2-cell, computed with *)

  Definition twist_nat_r (a b : A) {c c' : A} (h : c $-> c')
    : cat_comp (fmap01 F a (fmap01 F b h)) (twist a b c')
      $== cat_comp (twist a b c) (fmap01 F b (fmap01 F a h)).
  Proof.
    refine ((_^$ $@R _) $@ twist_nat a a b b c c' (cat_id _) (cat_id _) h $@ (_ $@L _)).
    - exact (fmap12 F _ (fmap01_is_fmap11 F b h) $@ fmap01_is_fmap11 F a _).
    - exact (fmap12 F _ (fmap01_is_fmap11 F a h) $@ fmap01_is_fmap11 F b _).
  Defined. (* data: a 2-cell, computed with *)

  (** * 2. Moving twists across 2-cells *)

  Definition moveL_twistL {a b c d : A} (f : d $-> F a (F b c)) (g : d $-> F b (F a c))
    : cat_comp f (twist a b c) $== g -> f $== cat_comp g (twist b a c)
    := moveL_sect (twist_twist b a c).

  Definition moveL_twistR {a b c d : A} (f : F b (F a c) $-> d) (g : F a (F b c) $-> d)
    : cat_comp (twist a b c) f $== g -> f $== cat_comp (twist b a c) g
    := moveR_sect (twist_twist a b c).

  Definition moveR_twistL {a b c d : A} (f : d $-> F a (F b c)) (g : d $-> F b (F a c))
    : f $== cat_comp g (twist b a c) -> cat_comp f (twist a b c) $== g
    := fun p => (moveL_twistL g f p^$)^$.

  Definition moveR_twistR {a b c d : A} (f : F b (F a c) $-> d) (g : F a (F b c) $-> d)
    : f $== cat_comp (twist b a c) g -> cat_comp (twist a b c) f $== g
    := fun p => (moveL_twistR g f p^$)^$.

  Local Definition fmap01_twist_twist (a b c d : A)
    : cat_comp (fmap01 F a (twist b c d)) (fmap01 F a (twist c b d))
      $== cat_id (F a (F b (F c d)))
    := (fmap01_comp F a _ _)^$ $@ fmap02 F a (twist_twist c b d) $@ fmap01_id F a _.

  Definition moveL_fmap01_twistL {a b c d e : A}
    (f : e $-> F a (F b (F c d))) (g : e $-> F a (F c (F b d)))
    : cat_comp f (fmap01 F a (twist b c d)) $== g
      -> f $== cat_comp g (fmap01 F a (twist c b d))
    := moveL_sect (fmap01_twist_twist a b c d).

  Definition moveL_fmap01_twistR {a b c d e : A}
    (f : F a (F c (F b d)) $-> e) (g : F a (F b (F c d)) $-> e)
    : cat_comp (fmap01 F a (twist b c d)) f $== g
      -> f $== cat_comp (fmap01 F a (twist c b d)) g
    := moveR_sect (fmap01_twist_twist a c b d).

  Definition moveR_fmap01_twistL {a b c d e : A}
    (f : e $-> F a (F b (F c d))) (g : e $-> F a (F c (F b d)))
    : f $== cat_comp g (fmap01 F a (twist c b d))
      -> cat_comp f (fmap01 F a (twist b c d)) $== g
    := fun p => (moveL_fmap01_twistL g f p^$)^$.

  Definition moveR_fmap01_twistR {a b c d e : A}
    (f : F a (F c (F b d)) $-> e) (g : F a (F b (F c d)) $-> e)
    : f $== cat_comp (fmap01 F a (twist c b d)) g
      -> cat_comp (fmap01 F a (twist b c d)) f $== g
    := fun p => (moveL_fmap01_twistR g f p^$)^$.

  (** * 3. The associator *)

  Definition associator_twist' (a b c : A) : F a (F b c) $<~> F (F a b) c
    := compose_cate (compose_cate (emap01 F a (braide b c)) (twiste a c b))
         (braide c (F a b)).

  Definition associator_twist'_unfold (a b c : A)
    : cate_fun (associator_twist' a b c)
      $== cat_comp (cat_comp (fmap01 F a (braid b c)) (twist a c b)) (braid c (F a b)).
  Proof.
    refine (cate_buildequiv_fun _ $@ (_ $@@ cate_buildequiv_fun _)).
    refine (cate_buildequiv_fun _ $@ (_ $@@ cate_buildequiv_fun _)).
    exact (cate_buildequiv_fun _ $@ fmap02 F a (cate_buildequiv_fun _)).
  Defined. (* data: a 2-cell, computed with *)

  Definition associator_twist : Associator F.
  Proof.
    snapply (Build_Associator F associator_twist').
    snapply Build_Is1Natural.
    intros [[a b] c] [[a' b'] c'] [[f g] h]; cbn in f, g, h.
    change (Square (cate_fun (associator_twist' a b c)) (cate_fun (associator_twist' a' b' c'))
              (fmap11 F f (fmap11 F g h)) (fmap11 F (fmap11 F f g) h)).
    refine (hconcatL (associator_twist'_unfold a b c) _).
    refine (hconcatR _ (associator_twist'_unfold a' b' c')).
    refine (vconcat _ (braid_nat _ _)).
    refine (vconcat _ (twist_nat _ _ _ _ _ _ _ _ _)).
    refine (hconcatL (fmap01_is_fmap11 F a _)^$ (hconcatR _ (fmap01_is_fmap11 F a' _)^$)).
    exact (fmap11_square F (vrefl f) (braid_nat g h)).
  Defined. (* data: an associator, computed with *)

End Twist.

(** * 4. Example *)

Example twiste_fun {A : Type} `{HasEquivs A} (F : A -> A -> A)
  `{!Is0Bifunctor F, !Is1Bifunctor F}
  (twist : forall a b c, F a (F b c) $-> F b (F a c))
  (twist_twist : forall a b c, cat_comp (twist b a c) (twist a b c) $== cat_id _)
  (a b c : A)
  : cate_fun (twiste F twist twist_twist a b c) $== twist a b c
  := cate_buildequiv_fun _.
