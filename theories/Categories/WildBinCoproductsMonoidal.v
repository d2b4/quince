(** The cocartesian monoidal structure: binary coproducts and an
    initial object make a wild 1-category with equivalences symmetric
    monoidal, as the cartesian structure of the opposite turned back by
    [ismonoidal_op'] and [issymmetricmonoidal_op']; the associator of
    binary coproducts and its law against copairing. Section 7's wild
    categories (e2b).

    Composition is diagrammatic, as in [WildCore]: Coq-HoTT's
    [cat_bincoprod_rec h k $o associator_cat_bincoprod w x y] is
    [cat_comp (cate_fun (wild_associator w x y)) (cat_bincoprod_rec h k)]
    here.

    Re-proved from Coq-HoTT WildCat.Coproducts
    ([associator_cat_bincoprod], [cat_bincoprod_rec_associator],
    [ismonoidal_cat_bincoprod], [issymmetricmonoidal_cat_bincoprod]; the
    module names no author). Coq-HoTT's [cate_coprod_assoc] is the
    component [wild_associator x y z] of [associator_cat_bincoprod] and
    is not restated.

    Contents:
    1. The associator
    2. The cocartesian monoidal structures
    3. Examples

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildStrong,
    WildInitialTerminal, WildOpposite, WildProd, WildEquiv,
    WildEquivMove, WildEquivInstances, WildBifunctor,
    WildBifunctorCompose, WildNatTrans, WildNatEquiv, WildMonoidal,
    WildBraiding, WildSymmetricMonoidal, WildProducts, WildBinProducts,
    WildBinProductsFunctor, WildBinProductsSym, WildBinCoproducts,
    WildBinProductsAssoc, WildBinProductsMonoidal, WildMonoidalOp,
    WildUniverse; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildStrong WildInitialTerminal
  WildOpposite WildProd WildEquiv WildEquivMove WildEquivInstances WildBifunctor
  WildBifunctorCompose WildNatTrans WildNatEquiv WildMonoidal WildBraiding WildSymmetricMonoidal
  WildProducts WildBinProducts WildBinProductsFunctor WildBinProductsSym WildBinCoproducts
  WildBinProductsAssoc WildBinProductsMonoidal WildMonoidalOp WildUniverse.

Local Open Scope wild_scope.

(** * 1. The associator *)

(** The associator of [wild_op A]'s binary products, turned back. *)
Global Instance associator_cat_bincoprod {A : Type} `{HasEquivs A} `{!HasBinaryCoproducts A}
  : Associator (fun x y : A => cat_bincoprod x y)
  := associator_op' (assoc := @associator_cat_binprod (wild_op A) _ _ _ _ _ _
                                hasbinaryproducts_op_hasbinarycoproducts).

Definition cat_bincoprod_rec_associator {A : Type} `{HasEquivs A} `{!HasBinaryCoproducts A}
  {w x y z : A} (f : w $-> z) (g : x $-> z) (h : y $-> z)
  : cat_comp (cate_fun (wild_associator (F := fun x y : A => cat_bincoprod x y) w x y))
      (cat_bincoprod_rec (cat_bincoprod_rec f g) h)
    $== cat_bincoprod_rec f (cat_bincoprod_rec g h).
Proof.
  pose (p := cat_binprod_associator_corec (A := wild_op A)
               (HasBinaryProducts0 := hasbinaryproducts_op_hasbinarycoproducts)
               (w := z) (x := w) (y := x) (z := y) f g h).
  pose (e := @wild_associator (wild_op A) _ _ _ _ _ _ (fun x y => cat_binprod x y) _ _
               (@associator_cat_binprod (wild_op A) _ _ _ _ _ _
                  hasbinaryproducts_op_hasbinarycoproducts) w x y).
  pose (e' := (e : @CatEquiv A _ _ _ _ _ H1 (cat_bincoprod (cat_bincoprod w x) y)
                     (cat_bincoprod w (cat_bincoprod x y)))).
  pose (p' := p : @hom (@hom A H (cat_bincoprod (cat_bincoprod w x) y) z)
                    (@is2graph_hom A H Is2Graph0 _ _)
                    (cat_comp (cate_fun e') (cat_bincoprod_rec f (cat_bincoprod_rec g h)))
                    (cat_bincoprod_rec (cat_bincoprod_rec f g) h)).
  (** The component, unfolded, is the inverse of the opposite's
      associator, against which [p] moves. *)
  refine ((cate_buildequiv_fun _ $@R _) $@ _).
  refine (_ $@ cate_moveR_eV e' _ _ p'^$).
  refine (_ $@R _).
  exact (cate_buildequiv_fun _ $@ cate_buildequiv_fun _).
Defined. (* data: a 2-cell, computed with *)

(** * 2. The cocartesian monoidal structures *)

Global Instance ismonoidal_cat_bincoprod {A : Type} `{HasEquivs A} `{!HasBinaryCoproducts A}
  (zero : A) `{!IsWildInitial zero}
  : IsMonoidal A (fun x y : A => cat_bincoprod x y) zero | 10
  := ismonoidal_op' _ zero
       (M := @ismonoidal_cat_binprod (wild_op A) _ _ _ _ _ _
               hasbinaryproducts_op_hasbinarycoproducts zero (isterminal_op_isinitial zero)).

Global Instance issymmetricmonoidal_cat_bincoprod {A : Type} `{HasEquivs A}
  `{!HasBinaryCoproducts A} (zero : A) `{!IsWildInitial zero}
  : IsSymmetricMonoidal A (fun x y : A => cat_bincoprod x y) zero | 10
  := issymmetricmonoidal_op' _ zero
       (S := @issymmetricmonoidal_cat_binprod (wild_op A) _ _ _ _ _ _
               hasbinaryproducts_op_hasbinarycoproducts zero (isterminal_op_isinitial zero)).

(** * 3. Examples *)

Example associator_cat_bincoprod_type (X Y Z : Type) (x : X)
  : (cate_fun (wild_associator (A := Type) (F := fun x y : Type => cat_bincoprod x y) X Y Z)
       : cat_bincoprod X (cat_bincoprod Y Z) -> cat_bincoprod (cat_bincoprod X Y) Z) (true; x)
    = (true; (true; x)).
Proof. reflexivity. Qed.

Example ismonoidal_cat_bincoprod_right_unitor_type (X : Type) (x : X)
  : (cate_fun (@cat_tensor_right_unitor Type _ _ _ _ _ _ _ Empty
                 (ismonoidal_cat_bincoprod (A := Type) Empty) X)
       : cat_bincoprod X Empty -> X) (true; x) = x.
Proof. reflexivity. Qed.
