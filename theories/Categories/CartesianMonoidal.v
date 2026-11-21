(** Cartesian monoidal precategories. Chosen binary products and a
    terminal object [t] make a monoidal structure: the tensor is the
    product, whiskering is the product of a morphism with an identity,
    the unitors are the projections [t × x -> x] and [x × t -> x] with
    inverses pairing the unique map to [t] with the identity, and the
    associator re-pairs the three projections. Every law is an equation
    of morphisms into a product, so it is checked after each projection,
    where both sides compose to the same projections, or into [t],
    where any two morphisms agree. Sets, with the cartesian product and
    the unit set, are an instance.

    Translated from UniMath CategoryTheory.Monoidal.Examples.CartesianMonoidal
    ([cartesian_monoidal], section 1; [SET_cartesian_monoidal], section
    4, the general construction at the sets; the module names no author)
    into the Coq-HoTT foundation; reproved with one tactic that splits
    into projections and normalises. The bundled [cartesian_monoidalcat]
    is not ported, nor the direct construction [SET_cart_monoidal] of
    Monoidal.Examples.SetCartesianMonoidal.

    Contents:
    1. Projections after pairs
    2. The cartesian monoidal structure
    3. Sets

    Layer: Categories.

    Provenance: UniMath; module
    UniMath.CategoryTheory.Monoidal.Examples.CartesianMonoidal; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 635 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Terminal BinProduct Exponential SkewMonoidal Monoidal.

(** * 1. Projections after pairs *)

Lemma bp_pair_pr1_assoc {C : PreCategory} {a b : C} (P : BinProduct a b) {c d : C}
  (f : hom c a) (g : hom c b) (k : hom a d)
  : cat_comp (bp_pair P f g) (cat_comp (bp_pr1 P) k) = cat_comp f k.
Proof. exact (assoc _ _ _ @ ap (fun w => cat_comp w k) (bp_pair_pr1 P f g)). Qed.

Lemma bp_pair_pr2_assoc {C : PreCategory} {a b : C} (P : BinProduct a b) {c d : C}
  (f : hom c a) (g : hom c b) (k : hom b d)
  : cat_comp (bp_pair P f g) (cat_comp (bp_pr2 P) k) = cat_comp g k.
Proof. exact (assoc _ _ _ @ ap (fun w => cat_comp w k) (bp_pair_pr2 P f g)). Qed.

Ltac bp_normalise :=
  repeat first
    [ rewrite assoc'
    | rewrite bp_pair_pr1 | rewrite bp_pair_pr2
    | rewrite bp_pair_pr1_assoc | rewrite bp_pair_pr2_assoc
    | rewrite id_left | rewrite id_right ].

(** * 2. The cartesian monoidal structure *)

Section Cartesian.

  Context {C : PreCategory} (P : BinProducts C) (t : C) (ht : IsTerminal t).

  Definition to_terminal (x : C) : hom x t := @center _ (ht x).

  Lemma terminal_unique {x : C} (f g : hom x t) : f = g.
  Proof. exact (@path_contr _ (ht x) f g). Qed.

  Ltac cart :=
    unfold bp_map;
    repeat (apply bp_unique); bp_normalise;
    first [ reflexivity | apply terminal_unique ].

  Definition cart_associator (x y z : C) : hom (prod_ob P (prod_ob P x y) z) (prod_ob P x (prod_ob P y z))
    := bp_pair (P x _) (cat_comp (bp_pr1 _) (bp_pr1 _))
         (bp_pair (P y z) (cat_comp (bp_pr1 _) (bp_pr2 _)) (bp_pr2 _)).

  Definition cart_associator_inv (x y z : C)
    : hom (prod_ob P x (prod_ob P y z)) (prod_ob P (prod_ob P x y) z)
    := bp_pair (P _ z) (bp_pair (P x y) (bp_pr1 _) (cat_comp (bp_pr2 _) (bp_pr1 _)))
         (cat_comp (bp_pr2 _) (bp_pr2 _)).

  Example cart_associator_pr2 (x y z : C)
    : cat_comp (cart_associator x y z) (bp_pr2 (P x _))
      = bp_pair (P y z) (cat_comp (bp_pr1 _) (bp_pr2 _)) (bp_pr2 _).
  Proof. exact (bp_pair_pr2 _ _ _). Qed.

  Definition cartesian_data : SkewMonoidalData C.
  Proof.
    snrefine (Build_SkewMonoidalData C (prod_ob P)
                (fun x y y' g => bp_map P (cat_id x) g) (fun x x' y f => bp_map P f (cat_id y))
                _ _ _ _ _ t (fun x => bp_pr2 (P t x))
                (fun x => bp_pair (P x t) (cat_id x) (to_terminal x)) cart_associator
                _ _ _ _ _).
    all: intros; unfold cart_associator; cart.
  Defined. (* data: its value is computed with *)

  Definition cartesian_monoidal : Monoidal C.
  Proof.
    snrefine (Build_Monoidal C cartesian_data
                (fun x => bp_pair (P t x) (to_terminal x) (cat_id x))
                (fun x => bp_pr1 (P x t)) cart_associator_inv
                _ _ _ _ _ _ _ _).
    all: intros; cbn; unfold cart_associator, cart_associator_inv; cart.
  Defined. (* data: its value is computed with *)

  Example cartesian_monoidal_tensor (x y : C)
    : tensor cartesian_monoidal x y = prod_ob P x y := idpath.

End Cartesian.

(** * 3. Sets *)

Definition set_cartesian_monoidal `{Funext} : Monoidal hset_precategory
  := cartesian_monoidal (C := hset_precategory) binproducts_hset unit_hset isterminal_unit.

Example set_cartesian_monoidal_lunitor `{Funext} (A : HSet)
  : lunitor set_cartesian_monoidal A = (snd : Unit * A -> A) := idpath.
