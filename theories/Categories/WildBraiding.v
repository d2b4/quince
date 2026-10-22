(** Symmetric braidings of a bifunctor on a wild 1-category: the braid
    is its own inverse, hence an equivalence; composites with a braid,
    alone or under one or two applications of the tensor in the second
    variable, move across a 2-cell; the braid is natural in both
    variables and in each; and the opposite category has the braiding
    turned around, again symmetric.

    Composition is diagrammatic, as in [WildCore]: Coq-HoTT's
    [braid a b $o f] is [cat_comp f (braid a b)] here. The move lemmas
    are proved fresh from two cancellations of a section, where
    Coq-HoTT goes through the bundled equivalence [braide] and its
    monic and epic laws.

    Re-proved from Coq-HoTT WildCat.Monoidal ([catie_braid], [braide],
    [moveL_braidL], [moveL_braidR], [moveR_braidL], [moveR_braidR],
    [moveL_fmap01_braidL], [moveL_fmap01_braidR],
    [moveR_fmap01_braidL], [moveR_fmap01_braidR],
    [moveL_fmap01_fmap01_braidL], [moveL_fmap01_fmap01_braidR],
    [moveR_fmap01_fmap01_braidL], [moveR_fmap01_fmap01_braidR],
    [braid_nat], [braid_nat_l], [braid_nat_r], [symmetricbraiding_op],
    [symmetricbraiding_op']; the module names no author). The classes
    are in [WildMonoidal].

    Contents:
    1. The braid as an equivalence
    2. Moving braids across 2-cells
    3. Naturality and the opposite

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildOpposite,
    WildConstructions, WildEquiv, WildEquivInstances, WildBifunctor,
    WildBifunctorCompose, WildNatTrans, WildMonoidal; HoTT Basics,
    Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildOpposite WildConstructions
  WildEquiv WildEquivInstances WildBifunctor WildBifunctorCompose WildNatTrans
  WildMonoidal.

Local Open Scope wild_scope.

(** Cancelling [u] then [v], with [u] then [v] the identity, on either
    side of a 2-cell. *)
Local Definition moveL_sect {A : Type} `{Is1Cat A} {x y z : A}
  {u : y $-> z} {v : z $-> y} (s : cat_comp u v $== cat_id y)
  {f : x $-> y} {g : x $-> z} (p : cat_comp f u $== g)
  : f $== cat_comp g v
  := (cat_idr f)^$ $@ (f $@L s^$) $@ cat_assoc _ _ _ $@ (p $@R v).

Local Definition moveR_sect {A : Type} `{Is1Cat A} {x y z : A}
  {u : x $-> y} {v : y $-> x} (s : cat_comp v u $== cat_id y)
  {f : y $-> z} {g : x $-> z} (p : cat_comp u f $== g)
  : f $== cat_comp v g
  := (cat_idl f)^$ $@ (s^$ $@R f) $@ cat_assoc_opp _ _ _ $@ (v $@L p).

Section SymmetricBraid.

  Context {A : Type} `{HasEquivs A} {F : A -> A -> A}
    `{!Is0Bifunctor F, !Is1Bifunctor F, !SymmetricBraiding F}.

  (** * 1. The braid as an equivalence *)

  Global Instance catie_braid (a b : A) : CatIsEquiv (braid (F := F) a b)
    := catie_adjointify (braid a b) (braid b a) (braid_braid a b) (braid_braid b a).

  Definition braide (a b : A) : F a b $<~> F b a
    := Build_CatEquiv (braid a b).

  (** * 2. Moving braids across 2-cells *)

  Definition moveL_braidL {a b c : A} (f : c $-> F a b) (g : c $-> F b a)
    : cat_comp f (braid a b) $== g -> f $== cat_comp g (braid b a)
    := moveL_sect (braid_braid b a).

  Definition moveL_braidR {a b c : A} (f : F b a $-> c) (g : F a b $-> c)
    : cat_comp (braid a b) f $== g -> f $== cat_comp (braid b a) g
    := moveR_sect (braid_braid a b).

  Definition moveR_braidL {a b c : A} (f : c $-> F a b) (g : c $-> F b a)
    : f $== cat_comp g (braid b a) -> cat_comp f (braid a b) $== g
    := fun p => (moveL_braidL g f p^$)^$.

  Definition moveR_braidR {a b c : A} (f : F b a $-> c) (g : F a b $-> c)
    : f $== cat_comp (braid b a) g -> cat_comp (braid a b) f $== g
    := fun p => (moveL_braidR g f p^$)^$.

  Local Definition fmap01_braid_braid (a b c : A)
    : cat_comp (fmap01 F a (braid b c)) (fmap01 F a (braid c b)) $== cat_id (F a (F b c))
    := (fmap01_comp F a _ _)^$ $@ fmap02 F a (braid_braid c b) $@ fmap01_id F a _.

  Definition moveL_fmap01_braidL {a b c d : A}
    (f : d $-> F a (F b c)) (g : d $-> F a (F c b))
    : cat_comp f (fmap01 F a (braid b c)) $== g
      -> f $== cat_comp g (fmap01 F a (braid c b))
    := moveL_sect (fmap01_braid_braid a b c).

  Definition moveL_fmap01_braidR {a b c d : A}
    (f : F a (F c b) $-> d) (g : F a (F b c) $-> d)
    : cat_comp (fmap01 F a (braid b c)) f $== g
      -> f $== cat_comp (fmap01 F a (braid c b)) g
    := moveR_sect (fmap01_braid_braid a c b).

  Definition moveR_fmap01_braidL {a b c d : A}
    (f : d $-> F a (F b c)) (g : d $-> F a (F c b))
    : f $== cat_comp g (fmap01 F a (braid c b))
      -> cat_comp f (fmap01 F a (braid b c)) $== g
    := fun p => (moveL_fmap01_braidL g f p^$)^$.

  Definition moveR_fmap01_braidR {a b c d : A}
    (f : F a (F c b) $-> d) (g : F a (F b c) $-> d)
    : f $== cat_comp (fmap01 F a (braid c b)) g
      -> cat_comp (fmap01 F a (braid b c)) f $== g
    := fun p => (moveL_fmap01_braidR g f p^$)^$.

  Local Definition fmap01_fmap01_braid_braid (a b c d : A)
    : cat_comp (fmap01 F a (fmap01 F b (braid c d))) (fmap01 F a (fmap01 F b (braid d c)))
      $== cat_id (F a (F b (F c d)))
    := (fmap01_comp F a _ _)^$ $@ fmap02 F a (fmap01_braid_braid b c d) $@ fmap01_id F a _.

  Definition moveL_fmap01_fmap01_braidL {a b c d e : A}
    (f : e $-> F a (F b (F c d))) (g : e $-> F a (F b (F d c)))
    : cat_comp f (fmap01 F a (fmap01 F b (braid c d))) $== g
      -> f $== cat_comp g (fmap01 F a (fmap01 F b (braid d c)))
    := moveL_sect (fmap01_fmap01_braid_braid a b c d).

  Definition moveL_fmap01_fmap01_braidR {a b c d e : A}
    (f : F a (F b (F d c)) $-> e) (g : F a (F b (F c d)) $-> e)
    : cat_comp (fmap01 F a (fmap01 F b (braid c d))) f $== g
      -> f $== cat_comp (fmap01 F a (fmap01 F b (braid d c))) g
    := moveR_sect (fmap01_fmap01_braid_braid a b d c).

  Definition moveR_fmap01_fmap01_braidL {a b c d e : A}
    (f : e $-> F a (F b (F c d))) (g : e $-> F a (F b (F d c)))
    : f $== cat_comp g (fmap01 F a (fmap01 F b (braid d c)))
      -> cat_comp f (fmap01 F a (fmap01 F b (braid c d))) $== g
    := fun p => (moveL_fmap01_fmap01_braidL g f p^$)^$.

  Definition moveR_fmap01_fmap01_braidR {a b c d e : A}
    (f : F a (F b (F d c)) $-> e) (g : F a (F b (F c d)) $-> e)
    : f $== cat_comp (fmap01 F a (fmap01 F b (braid d c))) g
      -> cat_comp (fmap01 F a (fmap01 F b (braid c d))) f $== g
    := fun p => (moveL_fmap01_fmap01_braidR g f p^$)^$.

  (** * 3. Naturality and the opposite *)

  Definition braid_nat {a b c d : A} (f : a $-> c) (g : b $-> d)
    : cat_comp (fmap11 F f g) (braid c d) $== cat_comp (braid a b) (fmap11 F g f)
    := isnat braid_uncurried (a := (a, b)) (a' := (c, d)) (f, g).

  Definition braid_nat_l {a b c : A} (f : a $-> b)
    : cat_comp (fmap10 F f c) (braid b c) $== cat_comp (braid a c) (fmap01 F c f)
    := ((fmap10_is_fmap11 F f c)^$ $@R _)
       $@ isnat braid_uncurried (a := (a, c)) (a' := (b, c)) (f, cat_id c)
       $@ (_ $@L fmap01_is_fmap11 F c f).

  Definition braid_nat_r {a b c : A} (g : b $-> c)
    : cat_comp (fmap01 F a g) (braid a c) $== cat_comp (braid a b) (fmap10 F g a)
    := ((fmap01_is_fmap11 F a g)^$ $@R _)
       $@ isnat braid_uncurried (a := (a, b)) (a' := (a, c)) (cat_id a, g)
       $@ (_ $@L fmap10_is_fmap11 F g a).

  Global Instance symmetricbraiding_op : SymmetricBraiding (A := wild_op A) F.
  Proof.
    snapply Build_SymmetricBraiding.
    - exact _.
    - (** The instances named, since search would look in the opposite. *)
      intros a b.
      exact (@braid_braid A H Is2Graph0 CatId0 CatComp0 H0 F Is0Bifunctor0 Is1Bifunctor0
               _ a b).
  Defined. (* data: a symmetric braiding, computed with *)

End SymmetricBraid.

Definition symmetricbraiding_op' {A : Type} `{HasEquivs A} {F : A -> A -> A}
  `{!Is0Bifunctor F, !Is1Bifunctor F, H' : !SymmetricBraiding (A := wild_op A) F}
  : SymmetricBraiding F
  := symmetricbraiding_op (A := wild_op A) (F := F).

Example braide_fun {A : Type} `{HasEquivs A} {F : A -> A -> A}
  `{!Is0Bifunctor F, !Is1Bifunctor F, !SymmetricBraiding F} (a b : A)
  : cate_fun (braide (F := F) a b) $== braid a b
  := cate_buildequiv_fun _.
