(** The second hexagon identity of a symmetric monoidal wild 1-category,
    with inverse associators, and the opposite of a monoidal and of a
    symmetric monoidal wild category. Each identity is the inverse of
    one the structure gives: a 2-cell [l $== r] between morphisms with
    two-sided inverses [l'] and [r'] gives [l' $== r'].

    Composition is diagrammatic, as in [WildCore]. The proofs are
    fresh, by that inversion, where Coq-HoTT moves equivalences one at
    a time with its [cate_inv] lemmas.

    Re-proved from Coq-HoTT WildCat.Monoidal
    ([cat_symm_tensor_hexagon_inv_assoc], [ismonoidal_op],
    [issymmetricmonoidal_op]; the module names no author). The
    converses [ismonoidal_op'] and [issymmetricmonoidal_op'] wait on
    section 7's wild categories (e2b), whose cocartesian structure uses
    them: the opposite of the opposite has [A]'s 1-category up to
    conversion but not its equivalences, since [hasequivs_op] takes an
    inverse through [cate_fun], so they need a proof of their own.

    Contents:
    1. Inverting a 2-cell
    2. The second hexagon
    3. Opposites

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildOpposite,
    WildConstructions, WildEquiv, WildEquivInstances, WildBifunctor,
    WildBifunctorCompose, WildNatTrans, WildNatEquiv, WildMonoidal,
    WildBraiding; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildOpposite WildConstructions
  WildEquiv WildEquivInstances WildBifunctor WildBifunctorCompose WildNatTrans
  WildNatEquiv WildMonoidal WildBraiding.

Local Open Scope wild_scope.

(** * 1. Inverting a 2-cell *)

(** Three morphisms followed by their right inverses in reverse. *)
Local Definition cancel3 {A : Type} `{Is1Cat A} {x0 x1 x2 x3 : A}
  {u1 : x0 $-> x1} {u2 : x1 $-> x2} {u3 : x2 $-> x3}
  {v1 : x1 $-> x0} {v2 : x2 $-> x1} {v3 : x3 $-> x2}
  (s1 : cat_comp u1 v1 $== cat_id x0) (s2 : cat_comp u2 v2 $== cat_id x1)
  (s3 : cat_comp u3 v3 $== cat_id x2)
  : cat_comp (cat_comp u1 (cat_comp u2 u3)) (cat_comp v3 (cat_comp v2 v1)) $== cat_id x0.
Proof.
  refine (cat_assoc_opp _ _ _ $@ (u1 $@L _) $@ s1).
  refine (cat_assoc_opp _ _ _ $@ (u2 $@L _) $@ cat_assoc _ _ _ $@ (s2 $@R v1) $@ cat_idl v1).
  exact (cat_assoc _ _ _ $@ (s3 $@R _) $@ cat_idl _).
Defined. (* data: a 2-cell, computed with *)

(** A left inverse of [r] and a right inverse of [l] agree when [l] and
    [r] do. *)
Local Definition inverse_unique {A : Type} `{Is1Cat A} {x y : A}
  {l r : x $-> y} {l' r' : y $-> x} (h : l $== r)
  (i : cat_comp r' r $== cat_id y) (ii : cat_comp l l' $== cat_id x)
  : l' $== r'
  := (cat_idl l')^$ $@ (i^$ $@R l') $@ cat_assoc_opp _ _ _
     $@ (r' $@L ((h^$ $@R l') $@ ii)) $@ cat_idr r'.

(** * 2. The second hexagon *)

Global Instance cat_symm_tensor_hexagon_inv_assoc {A : Type} `{HasEquivs A}
  {F : A -> A -> A} {unit : A} `{!IsSymmetricMonoidal A F unit}
  : HexagonIdentityInverseAssoc F.
Proof.
  intros a b c.
  refine (inverse_unique (hexagon_identity F a b c) _ _).
  - refine (cancel3 _ _ _).
    + exact (cate_isretr _).
    + exact (braid_braid _ _).
    + exact (cate_isretr _).
  - refine (cancel3 _ _ _).
    + exact ((fmap01_comp F b _ _)^$ $@ fmap02 F b (braid_braid a c) $@ fmap01_id F b _).
    + exact (cate_issect _).
    + exact ((fmap10_comp F _ _ c)^$ $@ fmap20 F (braid_braid a b) c $@ fmap10_id F _ c).
Defined. (* data: a 2-cell, computed with *)

(** * 3. Opposites *)

(** The triangle and pentagon of the opposite are those of [A]
    inverted, after the components of the inverse natural equivalences
    are unfolded through [cate_buildequiv_fun]. *)
Global Instance ismonoidal_op {A : Type} (tensor : A -> A -> A) (unit : A)
  `{IsMonoidal A tensor unit}
  : IsMonoidal (wild_op A) tensor unit.
Proof.
  snapply Build_IsMonoidal.
  1-5: exact _.
  - intros a b; unfold wild_op in a, b; cbn.
    refine (fmap02 tensor a (cate_buildequiv_fun _) $@ _
            $@ ((fmap20 tensor (cate_buildequiv_fun _) b)^$ $@@ (cate_buildequiv_fun _)^$)).
    refine (inverse_unique (cat_tensor_triangle_identity a b) _ _).
    + refine (cat_assoc_opp _ _ _
              $@ (_ $@L (cat_assoc _ _ _ $@ (cate_isretr _ $@R _) $@ cat_idl _)) $@ _).
      exact ((fmap10_comp tensor _ _ b)^$ $@ fmap20 tensor (cate_isretr _) b
             $@ fmap10_id tensor _ b).
    + exact ((fmap01_comp tensor a _ _)^$ $@ fmap02 tensor a (cate_issect _)
             $@ fmap01_id tensor a _).
  - intros a b c d; unfold wild_op in a, b, c, d; cbn.
    refine ((cate_buildequiv_fun _ $@@ cate_buildequiv_fun _) $@ _
            $@ (((fmap20 tensor (cate_buildequiv_fun _) d)^$ $@@ (cate_buildequiv_fun _)^$)
                $@@ (fmap02 tensor a (cate_buildequiv_fun _))^$)).
    refine (inverse_unique (cat_tensor_pentagon_identity a b c d) _ _).
    + refine ((cat_assoc_opp _ _ _ $@R _) $@ cancel3 _ _ _).
      * exact ((fmap10_comp tensor _ _ d)^$ $@ fmap20 tensor (cate_isretr _) d
               $@ fmap10_id tensor _ d).
      * exact (cate_isretr _).
      * exact ((fmap01_comp tensor a _ _)^$ $@ fmap02 tensor a (cate_isretr _)
               $@ fmap01_id tensor a _).
    + exact (cat_assoc_opp _ _ _
             $@ (_ $@L (cat_assoc _ _ _ $@ (cate_issect _ $@R _) $@ cat_idl _))
             $@ cate_issect _).
Defined. (* data: a monoidal structure, computed with *)

(** The hexagon of the opposite is the second hexagon of [A]. *)
Global Instance issymmetricmonoidal_op {A : Type} (tensor : A -> A -> A) (unit : A)
  `{IsSymmetricMonoidal A tensor unit}
  : IsSymmetricMonoidal (wild_op A) tensor unit.
Proof.
  snapply Build_IsSymmetricMonoidal.
  - exact _.
  - exact _.
  - intros a b c; unfold wild_op in a, b, c; cbn.
    exact (((_ $@L cate_buildequiv_fun _) $@R _) $@ cat_assoc_opp _ _ _
           $@ hexagon_identity_inv_assoc tensor a b c $@ cat_assoc _ _ _
           $@ (((cate_buildequiv_fun _)^$ $@R _) $@@ (cate_buildequiv_fun _)^$)).
Defined. (* data: a symmetric monoidal structure, computed with *)

Example ismonoidal_op_associator {A : Type} (tensor : A -> A -> A) (unit : A)
  `{IsMonoidal A tensor unit}
  : @cat_tensor_associator (wild_op A) _ _ _ _ _ _ tensor unit (ismonoidal_op tensor unit)
    = associator_op
  := idpath.
