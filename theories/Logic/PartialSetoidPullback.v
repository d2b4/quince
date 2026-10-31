(** Pullbacks of partial setoids, in a first-order hyperdoctrine. For
    morphisms [φ : X -> Z] and [ψ : Y -> Z], the equalizer of
    [π₁ ; φ] and [π₂ ; ψ] on [X × Y] ([ps_pullback_ob]), with its
    inclusion followed by the two projections ([ps_pullback_pr1],
    [ps_pullback_pr2]), is a pullback of the classes of [φ] and [ψ]
    ([ispullback_ps], [ps_pullback]), by [ispullback_equalizer] of
    [Categories/PullbackEqualizer], the products [binproducts_ps] of
    [Logic/PartialSetoidProduct] and the equalizers [isequalizer_ps] of
    [Logic/PartialSetoidEqualizer]. The pullback is chosen for
    representatives: its object is built from [φ] and [ψ], and a class
    cannot be eliminated into the type of pullbacks, which is not a
    set, so these are not yet [Pullbacks] of [partial_setoid_precategory].

    Adapted from UniMath CategoryTheory.Hyperdoctrines.TriposToTopos
    ([tripos_to_topos], its first step,
    [Pullbacks_from_Equalizers_BinProducts] applied to
    [binproducts_partial_setoid] and [equalizers_partial_setoid]; the
    file names no author) into the Coq-HoTT foundation, over the
    first-order hyperdoctrines of [Logic/Hyperdoctrine]. UniMath's
    hyperdoctrines have posets as fibres, so a morphism of partial
    setoids is its relation and the construction applies to every
    cospan; here morphisms are classes, as in [Logic/PartialSetoidCategory].

    Contents:
    1. The pullback of two morphisms
    2. Examples

    Layer: Logic.
    Dependencies: PartialSetoidEqualizer, PartialSetoidProduct,
    PartialSetoidCategory, PartialSetoidCompose, PartialSetoidMorphism,
    PartialSetoid,
    Hyperdoctrine, ExtensionSquare, Subobject; Categories Category,
    Terminal, BinProduct, Equalizer, PullbackEqualizer, Exponential;
    Hierarchy Operations, Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Terminal BinProduct Equalizer PullbackEqualizer
  Exponential.
From Quince.Logic Require Import Subobject ExtensionSquare Hyperdoctrine PartialSetoid
  PartialSetoidMorphism PartialSetoidCompose PartialSetoidCategory PartialSetoidProduct
  PartialSetoidEqualizer.

Local Open Scope hierarchy_scope.

(** * 1. The pullback of two morphisms *)

Section Pullback.

  Context {C : PreCategory} {z0 : C} (tz : IsTerminal z0) (PB : Pullbacks C)
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b) -> P a}
    {eq0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b)
           -> P (hd_prod (pbprod_binproduct tz PB) (hd_prod (pbprod_binproduct tz PB) a b) b)}
    (D : IsFoHyperdoctrine (pbprod_binproduct tz PB) P rx0 imp0 ex0 all0 eq0).

  Local Notation PS := (PartialSetoid tz PB (rx0 := rx0)).
  Local Notation PsMor := (PsMorphism tz PB (ex0 := ex0)).
  Local Notation PSC := (partial_setoid_precategory tz PB D).
  Local Notation cls := (ps_class tz PB).

  Context {X Y Z : PS} (φ : PsMor X Z) (ψ : PsMor Y Z).

  Local Notation φ1 := (ps_comp tz PB D (ps_pr1 tz PB D X Y) φ).
  Local Notation ψ2 := (ps_comp tz PB D (ps_pr2 tz PB D X Y) ψ).
  Local Notation incl := (ps_eq_incl tz PB D φ1 ψ2).

  (** The equalizer of [π₁ ; φ] and [π₂ ; ψ] on [X × Y]. *)
  Definition ps_pullback_ob : PS := ps_equalizer tz PB D φ1 ψ2.

  Definition ps_pullback_pr1 : ps_hom tz PB ps_pullback_ob X
    := ps_hom_comp tz PB D (cls incl) (cls (ps_pr1 tz PB D X Y)).

  Definition ps_pullback_pr2 : ps_hom tz PB ps_pullback_ob Y
    := ps_hom_comp tz PB D (cls incl) (cls (ps_pr2 tz PB D X Y)).

  Theorem ispullback_ps `{Univalence}
    : IsPullback (C := PSC) (cls φ) (cls ψ) ps_pullback_pr1 ps_pullback_pr2.
  Proof.
    exact (ispullback_equalizer (C := PSC) (cls φ) (cls ψ) (binproducts_ps tz PB D X Y) (cls incl)
             (isequalizer_ps tz PB D φ1 ψ2)).
  Qed.

  (** A chosen pullback of the classes of [φ] and [ψ]. *)
  Definition ps_pullback `{Univalence} : PullbackOf (C := PSC) (cls φ) (cls ψ)
    := @Build_PullbackOf PSC X Y Z (cls φ) (cls ψ) ps_pullback_ob ps_pullback_pr1 ps_pullback_pr2
         ispullback_ps.

End Pullback.

(** * 2. Examples *)

Section Examples.

  Context {C : PreCategory} {z0 : C} (tz : IsTerminal z0) (PB : Pullbacks C)
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b) -> P a}
    {eq0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b)
           -> P (hd_prod (pbprod_binproduct tz PB) (hd_prod (pbprod_binproduct tz PB) a b) b)}
    (D : IsFoHyperdoctrine (pbprod_binproduct tz PB) P rx0 imp0 ex0 all0 eq0)
    {X Y Z : PartialSetoid tz PB (rx0 := rx0)}
    (φ : PsMorphism tz PB (ex0 := ex0) X Z) (ψ : PsMorphism tz PB (ex0 := ex0) Y Z).

  (** The carrier of the pullback is the product of the carriers. *)
  Example ps_pullback_carrier
    : ps_ob tz PB (ps_pullback_ob tz PB D φ ψ)
      = ps_ob tz PB (prod_partial_setoid tz PB D X Y)
    := idpath.

  (** The first projection is the class of a composite of representatives. *)
  Example ps_pullback_pr1_class
    : ps_pullback_pr1 tz PB D φ ψ
      = ps_class tz PB (ps_comp tz PB D
          (ps_eq_incl tz PB D (ps_comp tz PB D (ps_pr1 tz PB D X Y) φ)
             (ps_comp tz PB D (ps_pr2 tz PB D X Y) ψ))
          (ps_pr1 tz PB D X Y))
    := idpath.

  (** The object of the chosen pullback is [ps_pullback_ob]. *)
  Example ps_pullback_ob_eq `{Univalence}
    : pb_ob (ps_pullback tz PB D φ ψ) = ps_pullback_ob tz PB D φ ψ := idpath.

End Examples.
