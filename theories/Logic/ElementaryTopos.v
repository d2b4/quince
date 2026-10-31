(** Elementary toposes: a precategory with a terminal object, chosen
    pullbacks and binary products, a subobject classifier [Ω] and power
    objects for it ([Topos]). UniMath takes the products from the
    pullbacks and the terminal object; [make_topos] does the same,
    through [pbprod_binproduct] of [Logic/ExtensionSquare], and a
    record that names its products lets a topos keep the ones it
    already has. A cartesian closed precategory with pullbacks and a
    subobject classifier is a topos, its power objects the exponentials
    [Ω^b] ([ccc_topos]); so, with univalence and propositional
    resizing, is the precategory of sets ([hset_topos]), where
    [P b = b -> HProp], [∈_b (S, x) = S x] and a relation's transpose
    is its curried form.

    Adapted from UniMath CategoryTheory.ElementaryTopos, lines 1-100
    ([Topos_Structure], [Topos], [make_Topos_Structure], the
    accessors; the file names no author), into the Coq-HoTT
    foundation, with UniMath's [PowerObject_from_exponentials] from
    CategoryTheory.PowerObject. The topos of sets is original here:
    UniMath builds no instance of [Topos].

    Contents:
    1. Toposes
    2. Cartesian closed precategories, and sets
    3. Examples

    Layer: Logic.
    Dependencies: PowerObject, SubobjectClassifier, HSetClassifier,
    ExtensionSquare, Subobject, SubobjectPullback; Categories Category,
    Functor, Terminal, BinProduct, Exponential, CartesianClosed; HoTT Basics,
    Types, Universes.TruncType, Universes.HProp.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Universes.TruncType Universes.HProp.
From Quince.Categories Require Import Category Functor Terminal BinProduct Exponential
  CartesianClosed.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectClassifier HSetClassifier
  ExtensionSquare PowerObject.

(** * 1. Toposes *)

Record Topos (C : PreCategory) := {
  topos_terminal : C ;
  topos_isterminal : IsTerminal topos_terminal ;
  topos_pullbacks : Pullbacks C ;
  topos_prods : BinProducts C ;
  topos_classifier : SubobjectClassifier topos_isterminal ;
  topos_powers : ClassifierPowers topos_prods topos_classifier }.

Arguments topos_terminal {C} _.
Arguments topos_isterminal {C} _.
Arguments topos_pullbacks {C} _.
Arguments topos_prods {C} _.
Arguments topos_classifier {C} _.
Arguments topos_powers {C} _.

(** UniMath's [make_Topos_Structure]: products from the pullbacks of
    the morphisms to the terminal object. *)
Definition make_topos {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  (O : SubobjectClassifier tz) (Pw : ClassifierPowers (pbprod_binproduct tz PB) O)
  : Topos C
  := Build_Topos C z tz PB (pbprod_binproduct tz PB) O Pw.

(** The power objects of a topos, its subobjects of [P b × b] and the
    names of its morphisms into [Ω], as in [Logic/PowerObject]. *)
Definition topos_mem_sub {C : PreCategory} (E : Topos C) (b : C)
  : Subobject (prod_ob (topos_prods E) (cp_ob (topos_powers E) b) b)
  := cp_mem_sub (topos_powers E) (topos_pullbacks E) b.

Definition topos_power_functor {C : PreCategory} (E : Topos C) : Functor (opposite C) C
  := cp_functor (topos_powers E).

(** * 2. Cartesian closed precategories, and sets *)

Definition ccc_topos {C : PreCategory} (X : CartesianClosed C) (PB : Pullbacks C)
  (O : SubobjectClassifier (ccc_isterminal C X))
  : Topos C
  := Build_Topos C _ _ PB _ O (exponential_powers (ccc_exps C X) O).

Definition hset_topos `{Univalence} `{PropResizing} : Topos hset_precategory
  := ccc_topos cartesian_closed_hset hset_pullbacks hset_subobject_classifier.

(** * 3. Examples *)

Example make_topos_prods {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  (O : SubobjectClassifier tz) (Pw : ClassifierPowers (pbprod_binproduct tz PB) O) (a b : C)
  : topos_prods (make_topos tz PB O Pw) a b = pbprod_binproduct tz PB a b := idpath.

Example topos_power_functor_ob {C : PreCategory} (E : Topos C) (b : C)
  : topos_power_functor E b = cp_ob (topos_powers E) b := idpath.

Example ccc_topos_powers {C : PreCategory} (X : CartesianClosed C) (PB : Pullbacks C)
  (O : SubobjectClassifier (ccc_isterminal C X)) (b : C)
  : cp_ob (topos_powers (ccc_topos X PB O)) b = exp_ob (ccc_exps C X b (sc_ob O)) := idpath.

(** Over sets, [∈_b] is application, a relation's transpose is its
    curried form, and the name of [φ] is [φ]. *)
Example hset_topos_mem `{Univalence} `{PropResizing} (b : HSet) (S : b -> HProp) (x : b)
  : cp_mem (topos_powers hset_topos) b (S, x) = S x := idpath.

Example hset_topos_lam `{Univalence} `{PropResizing} (a b : HSet) (f : a * b -> HProp)
  (x : a) (y : b)
  : cp_lam (topos_powers hset_topos) (a := a) (b := b) f x y = f (x, y) := idpath.

Example hset_topos_name `{Univalence} `{PropResizing} (b : HSet) (φ : b -> HProp)
  : cp_name (topos_powers hset_topos) (b := b) φ tt = φ := idpath.
