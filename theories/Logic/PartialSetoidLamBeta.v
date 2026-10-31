(** The beta rule of partial setoids, in a first-order hyperdoctrine
    with power objects. For a morphism [φ : X × Z -> Y], abstraction
    [ps_lam φ : Z -> ps_exp X Y] of [Logic/PartialSetoidLam] followed by
    evaluation gives back [φ]: the composite
    [ps_exp_comm (ps_lam φ) = ⟨π₁ ; 1, π₂ ; λφ⟩ ; ev] of
    [Logic/PartialSetoidExpComm] is included in [φ] at every context
    ([ps_lam_beta_at], [ps_lam_beta]), so the two are equal as morphisms
    of [partial_setoid_precategory] ([ps_hom_lam_beta]).

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.ExponentialEqs, section
    2 ([lam_partial_setoid_comm_form],
    [is_function_lam_partial_setoid_comm_form],
    [lam_partial_setoid_eq_lam_partial_setoid_comm_form],
    [lam_partial_setoid_comm]; the file names no author), into the
    Coq-HoTT foundation, over the first-order hyperdoctrines of
    [Logic/Hyperdoctrine] with the power objects of [Logic/Tripos], as
    [Logic/PartialSetoidLam] is. UniMath proves the inclusion of [φ] in
    the composite, through the image of [z] under abstraction; here the
    converse inclusion is proved, which needs only the elimination rule
    [ps_exp_comm_elim] and the agreement [ps_lam_eq_elim_r], and one
    inclusion is enough for an equation of classes ([ps_class_path]).

    Contents:
    1. The beta rule
    2. Examples

    Layer: Logic.
    Dependencies: PartialSetoidExpComm, PartialSetoidLam,
    PartialSetoidExpEval, PartialSetoidExpPer, PartialSetoidFunRel,
    PartialSetoidCategory, PartialSetoidProduct, PartialSetoidCompose,
    PartialSetoidMorphism, PartialSetoid, Tripos, HyperdoctrineLaws,
    Hyperdoctrine, HeytingPreorder, FinitePowers, ExtensionSquare,
    Subobject; Categories Category, Terminal, BinProduct; Hierarchy
    Operations, Notations, Orders; HoTT Basics.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category Terminal BinProduct.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine HyperdoctrineLaws Tripos
  PartialSetoid PartialSetoidMorphism PartialSetoidCompose PartialSetoidProduct PartialSetoidCategory
  PartialSetoidFunRel PartialSetoidExpPer PartialSetoidExpEval PartialSetoidLam PartialSetoidExpComm.

Local Open Scope hierarchy_scope.

Section LamBeta.

  Context {C : PreCategory} {z0 : C} (tz : IsTerminal z0) (PB : Pullbacks C)
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b) -> P a}
    {eq0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b)
           -> P (hd_prod (pbprod_binproduct tz PB) (hd_prod (pbprod_binproduct tz PB) a b) b)}
    (D : IsFoHyperdoctrine (pbprod_binproduct tz PB) P rx0 imp0 ex0 all0 eq0).

  Local Notation pr1 := (pbpr1 tz PB).
  Local Notation pr2 := (pbpr2 tz PB).
  Local Notation pair := (pbpair tz PB).
  Local Notation prod := (pbprod_ob tz PB).
  Local Notation per_at := (per_at tz PB (rx0 := rx0)).
  Local Notation PS := (PartialSetoid tz PB (rx0 := rx0)).
  Local Notation PsMor := (PsMorphism tz PB (ex0 := ex0)).
  Local Notation ob := (ps_ob tz PB).
  Local Notation mrel := (psm_rel tz PB).

  Local Instance hd_heyting_fibre_pslb (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  Context (T : PowerObjects (pbprod_binproduct tz PB) rx0) (X Y Z : PS)
    (φ : PsMor (prod_partial_setoid tz PB D X Z) Y).

  Local Notation lam := (ps_lam tz PB D T X Y Z φ).
  Local Notation ζ := (ps_exp_comm tz PB D T X Y Z lam).

  (** * 1. The beta rule *)

  (** [(x, z) ~> y] through [λφ] and evaluation gives [φ((x, z), y)]:
      some [f] has [λφ(z, f)] and [(x, y) ∈ f], and [f] agrees with
      [φ] at [z]. *)
  Lemma ps_lam_beta_at {A : C} (u : hom A (prod (ob X) (ob Z))) (y : hom A (ob Y))
    : per_at (mrel ζ) u y ≤ per_at (mrel φ) u y.
  Proof.
    refine (le_trans (hpo_meet_intro _ _ _ (hpo_top _) (le_refl _)) _).
    apply (ps_exp_comm_elim tz PB D T X Y Z lam); intros A' k f.
    refine (le_trans meet_r (le_trans _ (snd (per_at_rx tz PB D _ k _ _)))).
    pose (e := ap011 pair (assoc _ _ _) (assoc _ _ _) @ pbpair_eta tz PB (cat_comp k u)).
    refine (le_trans _ (per_at_path tz PB D _ e idpath)).
    refine (le_trans _ (ps_lam_eq_elim_r tz PB D T X Y Z φ _ f _ _)).
    exact (hpo_meet_mono (le_trans (fst (ps_lam_at tz PB D T X Y Z φ _ _)) meet_r) (le_refl _)).
  Qed.

  (** UniMath's [lam_partial_setoid_comm], one way. *)
  Theorem ps_lam_beta : mrel ζ ≤ mrel φ.
  Proof. exact (rel_le_of_at tz PB D _ _ (ps_lam_beta_at pr1 pr2)). Qed.

  Local Notation cls := (ps_class tz PB).
  Local Notation pcomp := (ps_hom_comp tz PB D).

  (** UniMath's [lam_partial_setoid_comm], as an equation of classes:
      [⟨π₁ ; 1, π₂ ; λφ⟩ ; ev = φ]. *)
  Theorem ps_hom_lam_beta
    : pcomp (ps_hom_pair tz PB D (pcomp (cls (ps_pr1 tz PB D X Z)) (ps_hom_id tz PB D X))
               (pcomp (cls (ps_pr2 tz PB D X Z)) (cls lam)))
        (cls (ps_eval tz PB D T X Y))
      = cls φ.
  Proof. exact (ps_class_path tz PB (φ := ζ) (ψ := φ) ps_lam_beta). Qed.

End LamBeta.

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
    (T : PowerObjects (pbprod_binproduct tz PB) rx0) (X Y Z : PartialSetoid tz PB (rx0 := rx0))
    (φ : PsMorphism tz PB (ex0 := ex0) (prod_partial_setoid tz PB D X Z) Y).

  (** The class of the composite through [λφ] is the class of [φ]. *)
  Example ps_hom_lam_beta_class
    : ps_class tz PB (ps_exp_comm tz PB D T X Y Z (ps_lam tz PB D T X Y Z φ)) = ps_class tz PB φ
    := ps_hom_lam_beta tz PB D T X Y Z φ.

End Examples.
