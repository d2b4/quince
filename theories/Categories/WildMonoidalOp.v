(** Monoidal structures from the opposite: a left or right unitor, a
    monoidal and a symmetric monoidal structure on [wild_op A] give one
    on [A]. The opposite of the opposite has [A]'s 1-category up to
    conversion but not its equivalences ([hasequivs_op] takes an
    inverse through [cate_fun]), so each unitor is rebuilt from its
    components with [Build_NatEquiv'], as [associator_op'] is, and the
    triangle, pentagon and hexagon are those of the opposite's opposite
    after [cate_buildequiv_fun] unfolds the rebuilt components. Section
    7's wild categories (e2b).

    Composition is diagrammatic, as in [WildCore].

    Re-proved from Coq-HoTT WildCat.Monoidal ([ismonoidal_op'],
    [issymmetricmonoidal_op']; the module names no author), where
    [A^op^op] is [A] with its equivalences and the converses are
    instances of [ismonoidal_op]; [left_unitor_op'] and
    [right_unitor_op'] are new, the analogues of [associator_op'].

    Contents:
    1. Unitors
    2. Monoidal and symmetric monoidal structures
    3. Example

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildOpposite,
    WildConstructions, WildEquiv, WildEquivInstances, WildBifunctor,
    WildBifunctorCompose, WildNatTrans, WildNatEquiv, WildMonoidal,
    WildBraiding, WildSymmetricMonoidal; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildOpposite WildConstructions
  WildEquiv WildEquivInstances WildBifunctor WildBifunctorCompose WildNatTrans
  WildNatEquiv WildMonoidal WildBraiding WildSymmetricMonoidal.

Local Open Scope wild_scope.

(** * 1. Unitors *)

Definition left_unitor_op' {A : Type} `{HasEquivs A} {F : A -> A -> A} (unit : A)
  `{!Is0Bifunctor F, !Is1Bifunctor F, lu : !LeftUnitor (A := wild_op A) F unit}
  : LeftUnitor F unit.
Proof.
  pose (lambda := left_unitor_op (A := wild_op A) (F := F) unit (LeftUnitor0 := lu)).
  snapply Build_NatEquiv'.
  - exact (wild_nattrans_natequiv lambda).
  - exact (fun a => cate_isequiv (lambda a)).
Defined. (* data: a natural equivalence, computed with *)

Definition right_unitor_op' {A : Type} `{HasEquivs A} {F : A -> A -> A} (unit : A)
  `{!Is0Bifunctor F, !Is1Bifunctor F, ru : !RightUnitor (A := wild_op A) F unit}
  : RightUnitor F unit.
Proof.
  pose (rho := right_unitor_op (A := wild_op A) (F := F) unit (RightUnitor0 := ru)).
  snapply Build_NatEquiv'.
  - exact (wild_nattrans_natequiv rho).
  - exact (fun a => cate_isequiv (rho a)).
Defined. (* data: a natural equivalence, computed with *)

(** * 2. Monoidal and symmetric monoidal structures *)

Definition ismonoidal_op' {A : Type} (tensor : A -> A -> A) (unit : A)
  `{HasEquivs A} `{M : !IsMonoidal (wild_op A) tensor unit}
  : IsMonoidal A tensor unit.
Proof.
  pose (M2 := ismonoidal_op (A := wild_op A) tensor unit).
  pose (J0 := @is0bifunctor_cat_tensor _ _ _ _ _ _ _ _ _ M).
  pose (J1 := @is1bifunctor_cat_tensor _ _ _ _ _ _ _ _ _ M).
  pose (I0 := is0bifunctor_op' tensor (Is0Bifunctor0 := J0)).
  pose (I1 := is1bifunctor_op' tensor (Is0Bifunctor0 := J0) (Is1Bifunctor0 := J1)).
  snapply (Build_IsMonoidal A _ _ _ _ _ _ tensor unit I0 I1
    (associator_op' (Is0Bifunctor0 := I0) (Is1Bifunctor0 := I1)
       (assoc := @cat_tensor_associator _ _ _ _ _ _ _ _ _ M))
    (left_unitor_op' unit (Is0Bifunctor0 := I0) (Is1Bifunctor0 := I1)
       (lu := @cat_tensor_left_unitor _ _ _ _ _ _ _ _ _ M))
    (right_unitor_op' unit (Is0Bifunctor0 := I0) (Is1Bifunctor0 := I1)
       (ru := @cat_tensor_right_unitor _ _ _ _ _ _ _ _ _ M))).
  - intros a b.
    refine (fmap02 tensor a (cate_buildequiv_fun _) $@ _
            $@ ((cate_buildequiv_fun _)^$ $@@ fmap20 tensor (cate_buildequiv_fun _)^$ b)).
    exact (@cat_tensor_triangle_identity _ _ _ _ _ _ _ _ _ M2 a b).
  - intros a b c d.
    refine ((cate_buildequiv_fun _ $@@ cate_buildequiv_fun _) $@ _
            $@ (fmap02 tensor a (cate_buildequiv_fun _)
                $@@ (cate_buildequiv_fun _ $@@ fmap20 tensor (cate_buildequiv_fun _) d))^$).
    exact (@cat_tensor_pentagon_identity _ _ _ _ _ _ _ _ _ M2 a b c d).
Defined. (* data: a monoidal structure, computed with *)

Definition issymmetricmonoidal_op' {A : Type} (tensor : A -> A -> A) (unit : A)
  `{HasEquivs A} `{S : !IsSymmetricMonoidal (wild_op A) tensor unit}
  : IsSymmetricMonoidal A tensor unit.
Proof.
  pose (S2 := issymmetricmonoidal_op (A := wild_op A) tensor unit).
  pose (M := @issymmetricmonoidal_ismonoidal _ _ _ _ _ _ _ _ _ S).
  pose (J0 := @is0bifunctor_cat_tensor _ _ _ _ _ _ _ _ _ M).
  pose (J1 := @is1bifunctor_cat_tensor _ _ _ _ _ _ _ _ _ M).
  snapply (Build_IsSymmetricMonoidal A _ _ _ _ _ _ tensor unit (ismonoidal_op' tensor unit)
    (symmetricbraiding_op' (Is0Bifunctor0 := is0bifunctor_op' tensor (Is0Bifunctor0 := J0))
       (Is1Bifunctor0 := is1bifunctor_op' tensor (Is0Bifunctor0 := J0) (Is1Bifunctor0 := J1))
       (H' := @cat_symm_tensor_braiding _ _ _ _ _ _ _ _ _ S))).
  1: exact _.
  intros a b c.
  refine ((_ $@L (cate_buildequiv_fun _ $@R _)) $@ _
          $@ (cate_buildequiv_fun _ $@@ (_ $@L cate_buildequiv_fun _))^$).
  exact (@cat_symm_tensor_hexagon _ _ _ _ _ _ _ _ _ S2 a b c).
Defined. (* data: a symmetric monoidal structure, computed with *)

(** * 3. Example *)

Example left_unitor_op'_fun {A : Type} `{HasEquivs A} {F : A -> A -> A} (unit : A)
  `{!Is0Bifunctor F, !Is1Bifunctor F, lu : !LeftUnitor (A := wild_op A) F unit} (a : A)
  : cate_fun (left_unitor_op' unit a)
    $== cate_fun (left_unitor_op (A := wild_op A) (F := F) unit (LeftUnitor0 := lu) a)
  := cate_buildequiv_fun _.
