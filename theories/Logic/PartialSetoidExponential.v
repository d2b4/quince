(** Partial setoids have exponentials, in a first-order hyperdoctrine
    with power objects. With the binary products [binproducts_ps] of
    [Logic/PartialSetoidProduct], the composite [ps_hom_exp_comm h] of
    [Logic/PartialSetoidLamEta] is [(1 × h) · ev] ([ps_hom_exp_comm_bp]),
    so the beta rule and the uniqueness of abstraction on classes give
    the evaluation [ps_eval : X × Y^X -> Y] the universal property on
    the left factor ([isexponentialleft_ps]). Composed with the swap of
    factors it is an exponential in the sense of [Categories/Exponential]
    ([isexponential_ps], [exponentials_ps]), and with the terminal
    partial setoid of [Logic/PartialSetoidTerminal] the partial setoids
    form a cartesian closed precategory ([cartesianclosed_ps]).

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.PERExponentials
    ([exponentials_partial_setoid]; the file names no author) into the
    Coq-HoTT foundation, over the first-order hyperdoctrines of
    [Logic/Hyperdoctrine] with the power objects of [Logic/Tripos], as
    [Logic/PartialSetoidLamEta] is. UniMath builds the exponentials as
    coreflections of the functor [X × -]; [Categories/Exponential] states
    the universal property directly on [- × X], so here it is checked on
    [X × -] and moved across the swap by [isexponential_swap] of
    [Categories/ExponentialSwap]. [cartesianclosed_ps] is original.

    Contents:
    1. The composite as a product of morphisms
    2. Exponentials and cartesian closure
    3. Examples

    Layer: Logic.
    Dependencies: PartialSetoidLamEta, PartialSetoidLamBeta,
    PartialSetoidExpComm, PartialSetoidLam, PartialSetoidExpEval,
    PartialSetoidExpPer, PartialSetoidTerminal, PartialSetoidCategory,
    PartialSetoidProduct, PartialSetoidMorphism, PartialSetoid, Tripos,
    Hyperdoctrine, ExtensionSquare, Subobject; Categories Category,
    Terminal, BinProduct, Exponential, ExponentialSwap, CartesianClosed;
    Hierarchy Operations, Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Terminal BinProduct Exponential ExponentialSwap
  CartesianClosed.
From Quince.Logic Require Import Subobject ExtensionSquare Hyperdoctrine Tripos PartialSetoid
  PartialSetoidMorphism PartialSetoidProduct PartialSetoidCategory PartialSetoidTerminal
  PartialSetoidExpPer PartialSetoidExpEval PartialSetoidLamEta.

Local Open Scope hierarchy_scope.

Section Exponentials.

  Context {C : PreCategory} {z0 : C} (tz : IsTerminal z0) (PB : Pullbacks C)
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b) -> P a}
    {eq0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b)
           -> P (hd_prod (pbprod_binproduct tz PB) (hd_prod (pbprod_binproduct tz PB) a b) b)}
    (D : IsFoHyperdoctrine (pbprod_binproduct tz PB) P rx0 imp0 ex0 all0 eq0)
    (T : PowerObjects (pbprod_binproduct tz PB) rx0).

  Local Notation PS := (PartialSetoid tz PB (rx0 := rx0)).
  Local Notation PSC := (partial_setoid_precategory tz PB D).
  Local Notation BP := (binproducts_ps tz PB D).
  Local Notation cls := (ps_class tz PB).
  Local Notation E X Y := (ps_exp tz PB D T X Y).

  (** * 1. The composite as a product of morphisms *)

  (** The pairing of [binproducts_ps] is [ps_hom_pair]. *)
  Lemma bp_pair_ps {W X Y : PS} (f : ps_hom tz PB W X) (g : ps_hom tz PB W Y)
    : bp_pair (BP X Y) f g = ps_hom_pair tz PB D f g.
  Proof.
    apply (bp_unique (BP X Y)).
    - exact (bp_pair_pr1 _ _ _ @ (ps_hom_pair_pr1 tz PB D f g)^).
    - exact (bp_pair_pr2 _ _ _ @ (ps_hom_pair_pr2 tz PB D f g)^).
  Qed.

  (** [⟨π₁ ; 1, π₂ ; h⟩ ; ev] is [(1 × h) · ev]. *)
  Lemma ps_hom_exp_comm_bp (X Y Z : PS) (h : ps_hom tz PB Z (E X Y))
    : ps_hom_exp_comm tz PB D T X Y Z h
      = @cat_comp PSC _ _ _ _ _ (bp_map BP (ps_hom_id tz PB D X) h) (cls (ps_eval tz PB D T X Y)).
  Proof.
    unfold ps_hom_exp_comm, bp_map.
    exact (ap (fun w => ps_hom_comp tz PB D w (cls (ps_eval tz PB D T X Y))) (bp_pair_ps _ _)^).
  Qed.

  (** * 2. Exponentials and cartesian closure *)

  (** UniMath's coreflection arrow: abstraction of classes, with the beta
      rule [ps_hom_lam_comm] and uniqueness [ps_hom_lam_unique]. *)
  Theorem isexponentialleft_ps (X Y : PS)
    : IsExponentialLeft BP (cls (ps_eval tz PB D T X Y)).
  Proof.
    intros Z g.
    snapply Build_Contr.
    - exact (ps_hom_lam tz PB D T X Y Z g;
             (ps_hom_exp_comm_bp X Y Z _)^ @ ps_hom_lam_comm tz PB D T X Y Z g).
    - intros [h e].
      apply path_sigma_hprop.
      exact (ps_hom_lam_unique tz PB D T X Y Z g h (ps_hom_exp_comm_bp X Y Z h @ e))^.
  Qed.

  (** The evaluation on [Y^X × X]: the swap of factors, then [ps_eval]. *)
  Definition ps_hom_eval (X Y : PS) : @hom PSC _ (prod_ob BP (E X Y) X) Y
    := cat_comp (bp_swap BP (E X Y) X) (cls (ps_eval tz PB D T X Y)).

  Theorem isexponential_ps (X Y : PS) : IsExponential BP (ps_hom_eval X Y).
  Proof. exact (isexponential_swap BP _ (isexponentialleft_ps X Y)). Qed.

  (** UniMath's [exponentials_partial_setoid]. *)
  Definition exponentials_ps : Exponentials BP
    := fun X Y => Build_Exponential BP X Y (E X Y) (ps_hom_eval X Y) (isexponential_ps X Y).

  (** Partial setoids form a cartesian closed precategory. *)
  Definition cartesianclosed_ps : CartesianClosed PSC
    := Build_CartesianClosed PSC (eq_partial_setoid tz PB D z0) (isterminal_ps_terminal tz PB D)
         BP exponentials_ps.

End Exponentials.

(** * 3. Examples *)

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
    (T : PowerObjects (pbprod_binproduct tz PB) rx0) (X Y : PartialSetoid tz PB (rx0 := rx0)).

  (** The exponential object is [ps_exp X Y]. *)
  Example exponentials_ps_ob : exp_ob (exponentials_ps tz PB D T X Y) = ps_exp tz PB D T X Y
    := idpath.

  (** Its evaluation is [ps_hom_eval]. *)
  Example exponentials_ps_eval
    : exp_eval (exponentials_ps tz PB D T X Y) = ps_hom_eval tz PB D T X Y := idpath.

  (** The evaluation swaps the factors and then evaluates. *)
  Example ps_hom_eval_unfold
    : ps_hom_eval tz PB D T X Y
      = @cat_comp (partial_setoid_precategory tz PB D) _ _ _ _ _
          (bp_swap (binproducts_ps tz PB D) (ps_exp tz PB D T X Y) X)
          (ps_class tz PB (ps_eval tz PB D T X Y))
    := idpath.

  (** The terminal object of the cartesian closed precategory. *)
  Example cartesianclosed_ps_terminal
    : ccc_terminal _ (cartesianclosed_ps tz PB D T) = eq_partial_setoid tz PB D z0 := idpath.

End Examples.
