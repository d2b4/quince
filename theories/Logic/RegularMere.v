(** Regularity as a proposition. A precategory is regular, merely, if
    it merely has a terminal object, every cospan merely has a
    pullback, every morphism merely factors as a regular epi followed
    by a monic, and every pullback of a regular epi, along any pullback
    square, is one. [IsRegular] (Logic/RegularCategory.v) asks for a
    chosen terminal object, chosen pullbacks and chosen images; given
    the property, any such choice gives it, by
    [regular_of_factorisations] (Logic/RegularImage.v). The property
    suits a category whose limits are built from representatives of
    classes, as R(T)'s are (Logic/RegularSynRegular.v), where no choice
    is available without an axiom.

    Original. Stability is asked of every pullback square, not of a
    chosen one, so that it does not depend on the choice.

    Contents:
    1. Regularity as a proposition
    2. A choice gives a regular category
    3. Examples

    Layer: Logic.
    Dependencies: Subobject, RegularCategory, RegularEpi, RegularImage;
    Categories Category, Equalizer, MonicEpi, Terminal; HoTT Basics,
    Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Equalizer MonicEpi Terminal.
From Quince.Logic Require Import Subobject RegularCategory RegularEpi RegularImage.

(** * 1. Regularity as a proposition *)

Record IsRegularMere (C : PreCategory) := {
  rm_terminal : merely {z : C & IsTerminal z} ;
  rm_pullbacks : forall (a b c : C) (f : hom a c) (g : hom b c), merely (PullbackOf f g) ;
  rm_factorisations : forall (a c : C) (u : hom a c), merely (RegEpiMonoFactorisation u) ;
  rm_stable : forall (a b c P : C) (f : hom a c) (g : hom b c) (p1 : hom P a) (p2 : hom P b),
      IsPullback f g p1 p2 -> IsRegularEpi g -> IsRegularEpi p1 }.

Arguments Build_IsRegularMere {C} rm_terminal rm_pullbacks rm_factorisations rm_stable.
Arguments rm_terminal {C} _.
Arguments rm_pullbacks {C} _ {a b c} f g.
Arguments rm_factorisations {C} _ {a c} u.
Arguments rm_stable {C} _ {a b c P f g p1 p2} _ _.

Definition issig_isregularmere (C : PreCategory) : _ <~> IsRegularMere C := ltac:(issig).

Global Instance ishprop_isregularmere `{Funext} (C : PreCategory) : IsHProp (IsRegularMere C).
Proof. exact (istrunc_equiv_istrunc _ (issig_isregularmere C)). Qed.

(** * 2. A choice gives a regular category *)

(** Stability along every square gives it along the chosen ones. *)
Definition rm_stable_pb {C : PreCategory} (R : IsRegularMere C) (PB : Pullbacks C)
  : RegularEpiPullbackStable PB
  := fun l i j w e => rm_stable R (pb_ispullback (PB l i j w e)).

Definition regular_of_mere {C : PreCategory} (R : IsRegularMere C) {z : C} (tz : IsTerminal z)
  (PB : Pullbacks C) (F : forall (a c : C) (u : hom a c), RegEpiMonoFactorisation u)
  : IsRegular C
  := regular_of_factorisations tz PB F (rm_stable_pb R PB).

(** * 3. Examples *)

Example rm_stable_pb_unfold {C : PreCategory} (R : IsRegularMere C) (PB : Pullbacks C)
  {l i j : C} (w : hom l j) (e : hom i j) (E : IsRegularEpi e)
  : rm_stable_pb R PB l i j w e E = rm_stable R (pb_ispullback (PB l i j w e)) E := idpath.

Example regular_of_mere_terminal {C : PreCategory} (R : IsRegularMere C) {z : C}
  (tz : IsTerminal z) (PB : Pullbacks C) F
  : reg_terminal (regular_of_mere R tz PB F) = z := idpath.

Example regular_of_mere_images {C : PreCategory} (R : IsRegularMere C) {z : C}
  (tz : IsTerminal z) (PB : Pullbacks C) F
  : reg_images (regular_of_mere R tz PB F) = images_of_factorisations F := idpath.

Example issig_isregularmere_terminal (C : PreCategory) (R : IsRegularMere C)
  : ((issig_isregularmere C)^-1 R).1 = rm_terminal R := idpath.
