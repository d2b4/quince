(** The terminal partial setoid in a first-order hyperdoctrine. It is
    equality on the terminal object [z] of the base
    ([eq_partial_setoid z]). Every partial setoid [X] has the morphism
    [τ(x, t) = (x ~ x)] to it ([ps_to_terminal]), and every morphism
    [φ : X -> z] is included in [τ], since [φ(x, t)] entails that [x]
    is defined ([ps_to_terminal_le]). Up to inclusion, then, [τ] is the
    only morphism, and [eq_partial_setoid z] is terminal in
    [partial_setoid_precategory] ([isterminal_ps_terminal]).

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.PERTerminal, sections 1
    to 3 ([partial_setoid_morphism_to_terminal_form],
    [partial_setoid_morphism_to_terminal_laws],
    [partial_setoid_morphism_to_terminal],
    [parital_setoid_morphism_to_terminal_eq],
    [terminal_partial_setoid]; the file names no author), into the
    Coq-HoTT foundation, over the first-order hyperdoctrines of
    [Logic/Hyperdoctrine], as [Logic/PartialSetoidCategory] is. UniMath
    proves the laws in the internal language and the uniqueness as an
    equality of formulas in both directions; here the laws hold at
    every context and the uniqueness is the one inclusion
    [ps_to_terminal_le], a generating path of the quotient of
    morphisms. [ps_to_terminal_at] is original.

    Contents:
    1. The morphism to the terminal object
    2. Uniqueness up to inclusion
    3. The terminal object
    4. Examples

    Layer: Logic.

    Provenance: UniMath; module
    UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERTerminal (sections
    1 to 3: `partial_setoid_morphism_to_terminal_form`,
    `partial_setoid_morphism_to_terminal_laws`,
    `partial_setoid_morphism_to_terminal`,
    `parital_setoid_morphism_to_terminal_eq`, `terminal_partial_setoid`);
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 189 upstream lines;
    adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Terminal.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine
  HyperdoctrineLaws HyperdoctrineSoundness PartialSetoid PartialSetoidMorphism PartialSetoidCompose
  PartialSetoidCategory.

Local Open Scope hierarchy_scope.

Section Terminal.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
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
  Local Notation ob := (ps_ob tz PB).
  Local Notation rel := (ps_rel tz PB).
  Local Notation PsMor := (PsMorphism tz PB (ex0 := ex0)).
  Local Notation along := (per_at_along tz PB D).
  Local Notation one := (eq_partial_setoid tz PB D z).

  Local Instance hd_heyting_fibre_pst (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).

  (** * 1. The morphism to the terminal object *)

  (** UniMath's [partial_setoid_morphism_to_terminal_form]:
      [τ(x, t) = (x ~ x)]. *)
  Definition ps_to_terminal_rel (X : PS) : P (prod (ob X) z) := per_at (rel X) pr1 pr1.

  (** [τ(u, v)] is [u ~ u], whatever [v]. *)
  Lemma ps_to_terminal_at (X : PS) {A : C} (u : hom A (ob X)) (v : hom A z)
    : (per_at (ps_to_terminal_rel X) u v ≤ per_at (rel X) u u)
      * (per_at (rel X) u u ≤ per_at (ps_to_terminal_rel X) u v).
  Proof.
    exact (along (rel X) (pair u v) (pbpair_pr1 tz PB u v) (pbpair_pr1 tz PB u v)).
  Qed.

  (** Every term of the terminal object is equal to itself. *)
  Lemma eq_terminal {A : C} (v1 v2 : hom A z) (x : P A) : x ≤ per_at (rel one) v1 v2.
  Proof.
    refine (le_trans (hpo_top _) (le_trans (hd_eqm_refl tz PB D v1) _)).
    refine (le_trans (snd (per_at_eq_per tz PB D v1 v1)) _).
    exact (per_at_path tz PB D _ idpath (@path_contr _ (tz A) v1 v2)).
  Qed.

  Section ToTerminal.

    Context (X : PS).

    Local Notation τ := (ps_to_terminal_rel X).

    (** UniMath's [partial_setoid_morphism_to_terminal_laws], at every
        context. *)
    Theorem ispsm_to_terminal : IsPsMorphism tz PB (ex0 := ex0) X one τ.
    Proof.
      apply (ispsm_of_at tz PB D).
      - intros A u v. exact (fst (ps_to_terminal_at X u v)).
      - intros A u v. exact (eq_terminal v v _).
      - intros A u1 u2 v1 v2.
        refine (le_trans meet_l (le_trans meet_l _)).
        refine (le_trans (per_refl_r tz PB D (ps_isper tz PB X) u1 u2) _).
        exact (snd (ps_to_terminal_at X u2 v2)).
      - intros A u v1 v2. exact (eq_terminal v1 v2 _).
      - intros A u.
        refine (le_trans _ (ex_intro tz PB D _ (term_mor tz A))).
        refine (le_trans (snd (ps_to_terminal_at X u (term_mor tz A))) _).
        exact (snd (along τ (pair (cat_id A) (term_mor tz A))
                      (pbpair_pr1_comp tz PB _ _ u
                       @ id_left u)
                      (pbpair_pr2 tz PB _ _))).
    Qed.

    (** UniMath's [partial_setoid_morphism_to_terminal]. *)
    Definition ps_to_terminal : PsMor X one
      := Build_PsMorphism tz PB (ex0 := ex0) X one τ ispsm_to_terminal.

    (** * 2. Uniqueness up to inclusion *)

    (** UniMath's [parital_setoid_morphism_to_terminal_eq], one way:
        [φ(x, t)] entails [x ~ x]. *)
    Theorem ps_to_terminal_le (φ : PsMor X one) : psm_rel tz PB φ ≤ τ.
    Proof.
      apply (rel_le_of_at tz PB D).
      refine (le_trans (psm_dom_defined tz PB D φ pr1 pr2) _).
      exact (snd (ps_to_terminal_at X pr1 pr2)).
    Qed.

  End ToTerminal.

  (** * 3. The terminal object *)

  (** UniMath's [terminal_partial_setoid]: the only class of morphisms
      to [one] is that of [ps_to_terminal]. *)
  Theorem isterminal_ps_terminal : IsTerminal (C := partial_setoid_precategory tz PB D) one.
  Proof.
    intro X.
    snapply Build_Contr.
    - exact (ps_class tz PB (ps_to_terminal X)).
    - srapply Quotient_ind_hprop. intro φ.
      exact (ps_class_path tz PB (φ := φ) (ψ := ps_to_terminal X) (ps_to_terminal_le X φ))^.
  Qed.

End Terminal.

(** * 4. Examples *)

(** In the constant hyperdoctrine of the booleans, every partial setoid
    reads [x ~ x] as [true], so the morphism to the terminal object is
    [true]. *)
Example const_ps_to_terminal_rel {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  (X : C)
  : psm_rel tz PB (ex0 := @const_quant C Bool)
      (ps_to_terminal tz PB (const_hyperdoctrine_bool (pbprod_binproduct tz PB))
         (eq_partial_setoid tz PB (const_hyperdoctrine_bool (pbprod_binproduct tz PB)) X))
    = true := idpath.
