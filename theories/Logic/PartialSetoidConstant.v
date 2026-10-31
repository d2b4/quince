(** The constant object functor of a first-order hyperdoctrine, from
    its base to partial setoids. An object [X] of the base goes to its
    constant partial setoid, equality on [X] ([eq_partial_setoid X]),
    and a morphism [t : X -> Y] to the morphism of partial setoids
    [t(x) = y] ([ps_term]). Composition and identities are preserved up
    to inclusion, so on the classes of morphisms exactly
    ([constant_functor]). The functor preserves the terminal object,
    which is constant already ([isterminal_constant]), and binary
    products ([isbinproduct_constant]): equality on [X × Y] and the
    componentwise equality of [prod_partial_setoid] entail each other,
    and partial setoids on one object whose relations entail each other
    are isomorphic ([ps_iso_of_le]).

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.PERConstantObjects
    ([term_partial_setoid_morphism_form],
    [term_partial_setoid_morphism_laws], [term_partial_setoid_morphism],
    [functor_to_partial_setoids_data], [functor_to_partial_setoids_laws],
    [functor_to_partial_setoids]), with PERTerminal, section 4
    ([preserves_terminal_functor_to_partial_setoids]) and
    PERBinProducts, section 6 (the preservation of binary products);
    the files name no author. Into the Coq-HoTT foundation, over the
    first-order hyperdoctrines of [Logic/Hyperdoctrine], as
    [Logic/PartialSetoidCategory] is. UniMath proves the laws in the
    internal language and each functor law as an equality of formulas
    in both directions; here the laws hold at every context and each
    functor law is one inclusion, a generating path of the quotient of
    morphisms. UniMath proves the preservation of binary products by an
    explicit inverse of the comparison morphism; here the comparison is
    the isomorphism [ps_iso_of_le] between two relations on [X × Y], and
    [isbinproduct_iso] carries the product along it. [ps_term_at],
    [ps_rel_mor] and [ps_iso_of_le] are original.

    Contents:
    1. Every morphism of the base a morphism of partial setoids
    2. The constant object functor
    3. Partial setoids with entailing relations are isomorphic
    4. Preservation of the terminal object and of binary products
    5. Examples

    Layer: Logic.
    Dependencies: PartialSetoidProduct, PartialSetoidTerminal,
    PartialSetoidCategory, PartialSetoidCompose, PartialSetoidMorphism,
    PartialSetoid, HyperdoctrineSoundness, HyperdoctrineLaws,
    Hyperdoctrine, HeytingPreorder, ExtensionSquare, FinitePowers,
    Subobject; Categories Category, Functor, Iso, Terminal, BinProduct;
    Hierarchy Operations, Notations, Orders; HoTT Basics, Types,
    Colimits.Quotient.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category Functor Iso Terminal BinProduct.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine
  HyperdoctrineLaws HyperdoctrineSoundness PartialSetoid PartialSetoidMorphism PartialSetoidCompose
  PartialSetoidCategory PartialSetoidTerminal PartialSetoidProduct.

Local Open Scope hierarchy_scope.

Section Constant.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b) -> P a}
    {eq0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b)
           -> P (hd_prod (pbprod_binproduct tz PB) (hd_prod (pbprod_binproduct tz PB) a b) b)}
    (D : IsFoHyperdoctrine (pbprod_binproduct tz PB) P rx0 imp0 ex0 all0 eq0).

  Local Notation rx := (rx0 _ _).
  Local Notation ex := (ex0 _ _).
  Local Notation pr1 := (pbpr1 tz PB).
  Local Notation pr2 := (pbpr2 tz PB).
  Local Notation pair := (pbpair tz PB).
  Local Notation prod := (pbprod_ob tz PB).
  Local Notation eqm := (hd_eqm tz PB (rx0 := rx0) (eq0 := eq0)).
  Local Notation per_at := (per_at tz PB (rx0 := rx0)).
  Local Notation PS := (PartialSetoid tz PB (rx0 := rx0)).
  Local Notation ob := (ps_ob tz PB).
  Local Notation rel := (ps_rel tz PB).
  Local Notation PsMor := (PsMorphism tz PB (ex0 := ex0)).
  Local Notation comp_rel := (ps_comp_rel tz PB (rx0 := rx0) (ex0 := ex0)).
  Local Notation PSC := (partial_setoid_precategory tz PB D).
  Local Notation cls := (ps_class tz PB).
  Local Notation E := (eq_partial_setoid tz PB D).
  Local Notation prodps := (prod_partial_setoid tz PB D).
  Local Notation eqp := (eq_per tz PB (rx0 := rx0) (eq0 := eq0)).
  Local Notation prodp := (prod_per tz PB (rx0 := rx0)).

  Local Instance hd_heyting_fibre_psc (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  Local Lemma eqm_path {A B : C} {u u' v v' : hom A B} (eu : u = u') (ev : v = v')
    : eqm u v ≤ eqm u' v'.
  Proof. destruct eu, ev. exact (le_refl _). Qed.

  (** Every term is equal to itself, under any formula. *)
  Local Lemma eqm_top {A B : C} (u : hom A B) (x : P A) : x ≤ eqm u u.
  Proof. exact (le_trans (hpo_top _) (hd_eqm_refl tz PB D u)). Qed.

  (** * 1. Every morphism of the base a morphism of partial setoids *)

  (** UniMath's [term_partial_setoid_morphism_form]: [t(x) = y]. *)
  Definition ps_term_rel {X Y : C} (t : hom X Y) : P (prod X Y) := eqm (cat_comp pr1 t) pr2.

  (** [t(u) = v] at the generalized elements [u] and [v]. *)
  Lemma ps_term_at {X Y A : C} (t : hom X Y) (u : hom A X) (v : hom A Y)
    : (per_at (ps_term_rel t) u v ≤ eqm (cat_comp u t) v)
      * (eqm (cat_comp u t) v ≤ per_at (ps_term_rel t) u v).
  Proof.
    exact (hd_eqm_rx tz PB D (pair u v)
             (assoc _ _ _ @ ap (fun h => cat_comp h t) (pbpair_pr1 tz PB u v))
             (pbpair_pr2 tz PB u v)).
  Qed.

  Section Term.

    Context {X Y : C} (t : hom X Y).

    Local Notation EQ := (per_at_eq_per tz PB D).

    (** UniMath's [term_partial_setoid_morphism_laws], at every
        context. *)
    Theorem ispsm_term : IsPsMorphism tz PB (ex0 := ex0) (E X) (E Y) (ps_term_rel t).
    Proof.
      apply (ispsm_of_at tz PB D).
      - intros A u v. exact (le_trans (eqm_top u _) (snd (EQ u u))).
      - intros A u v. exact (le_trans (eqm_top v _) (snd (EQ v v))).
      - intros A u1 u2 v1 v2.
        refine (le_trans _ (snd (ps_term_at t u2 v2))).
        refine (le_trans _ (hd_eqm_trans tz PB D _ (cat_comp u1 t) _)).
        apply hpo_meet_intro.
        + refine (le_trans meet_l (le_trans meet_l _)).
          refine (le_trans (fst (EQ u1 u2)) (le_trans (hd_eqm_sym tz PB D _ _) _)).
          exact (hd_eqm_comp tz PB D t _ _).
        + refine (le_trans _ (hd_eqm_trans tz PB D _ v1 _)).
          apply hpo_meet_intro.
          * exact (le_trans meet_r (fst (ps_term_at t u1 v1))).
          * exact (le_trans meet_l (le_trans meet_r (fst (EQ v1 v2)))).
      - intros A u v1 v2.
        refine (le_trans _ (snd (EQ v1 v2))).
        refine (le_trans _ (hd_eqm_trans tz PB D _ (cat_comp u t) _)).
        apply hpo_meet_intro.
        + refine (le_trans meet_l (le_trans (fst (ps_term_at t u v1)) _)).
          exact (hd_eqm_sym tz PB D _ _).
        + exact (le_trans meet_r (fst (ps_term_at t u v2))).
      - intros A u.
        refine (le_trans _ (ex_intro_at tz PB D _ u (cat_comp u t))).
        exact (le_trans (eqm_top _ _) (snd (ps_term_at t u _))).
    Qed.

    (** UniMath's [term_partial_setoid_morphism]. *)
    Definition ps_term : PsMor (E X) (E Y)
      := Build_PsMorphism tz PB (ex0 := ex0) (E X) (E Y) (ps_term_rel t) ispsm_term.

  End Term.

  (** * 2. The constant object functor *)

  (** UniMath's [functor_to_partial_setoids_laws], the identity: [x = y]
      is equality on [X]. *)
  Theorem ps_term_id (X : C) : cls (ps_term (cat_id X)) = ps_hom_id tz PB D (E X).
  Proof.
    exact (ps_class_path tz PB (φ := ps_term (cat_id X)) (ψ := ps_id tz PB D (E X))
             (eqm_path (id_right pr1) idpath)).
  Qed.

  (** UniMath's [functor_to_partial_setoids_laws], composition:
      [g(f(x)) = z] is the composite, through the middle term [f(x)]. *)
  Theorem ps_term_comp {X Y Z : C} (f : hom X Y) (g : hom Y Z)
    : cls (ps_term (cat_comp f g))
      = ps_hom_comp tz PB D (cls (ps_term f)) (cls (ps_term g)).
  Proof.
    apply (ps_class_path tz PB (φ := ps_term (cat_comp f g))
             (ψ := ps_comp tz PB D (ps_term f) (ps_term g))).
    apply (rel_le_of_at tz PB D).
    refine (le_trans _ (ps_comp_intro tz PB D _ _ pr1 (cat_comp pr1 f) pr2)).
    apply hpo_meet_intro.
    - exact (le_trans (eqm_top _ _) (snd (ps_term_at f pr1 _))).
    - refine (le_trans (fst (ps_term_at (cat_comp f g) pr1 pr2)) _).
      exact (le_trans (eqm_path (assoc _ _ _) idpath) (snd (ps_term_at g _ pr2))).
  Qed.

  (** UniMath's [functor_to_partial_setoids]. *)
  Definition constant_functor : Functor C PSC
    := Build_Functor C PSC E (fun X Y t => cls (ps_term t)) ps_term_id
         (fun X Y Z f g => ps_term_comp f g).

  (** * 3. Partial setoids with entailing relations are isomorphic *)

  Section SameObject.

    Context {A : C} {ρ σ : P (prod A A)} (hρ : IsPer tz PB (rx0 := rx0) ρ) (hσ : IsPer tz PB (rx0 := rx0) σ)
      (e : ρ ≤ σ) (e' : σ ≤ ρ).

    Local Notation Xρ := (Build_PartialSetoid tz PB (rx0 := rx0) A ρ hρ).
    Local Notation Xσ := (Build_PartialSetoid tz PB (rx0 := rx0) A σ hσ).

    Local Lemma per_at_le {B : C} (u v : hom B A) : per_at ρ u v ≤ per_at σ u v.
    Proof. exact (hd_rx_mono D _ e). Qed.

    Local Lemma per_at_ge {B : C} (u v : hom B A) : per_at σ u v ≤ per_at ρ u v.
    Proof. exact (hd_rx_mono D _ e'). Qed.

    (** [ρ] itself is a morphism from [(A, ρ)] to [(A, σ)] when [ρ]
        entails [σ]. *)
    Theorem ispsm_rel : IsPsMorphism tz PB (ex0 := ex0) Xρ Xσ ρ.
    Proof.
      apply (ispsm_of_at tz PB D).
      - intros B u v. exact (per_refl_l tz PB D hρ u v).
      - intros B u v. exact (le_trans (per_refl_r tz PB D hρ u v) (per_at_le v v)).
      - intros B u1 u2 v1 v2.
        refine (le_trans _ (per_trans tz PB D hρ _ v1 _)).
        apply hpo_meet_intro.
        + refine (le_trans _ (per_trans tz PB D hρ _ u1 _)).
          apply hpo_meet_intro.
          * exact (le_trans meet_l (le_trans meet_l (per_sym tz PB D hρ _ _))).
          * exact meet_r.
        + exact (le_trans meet_l (le_trans meet_r (per_at_ge v1 v2))).
      - intros B u v1 v2.
        refine (le_trans _ (per_at_le v1 v2)).
        refine (le_trans _ (per_trans tz PB D hρ _ u _)).
        exact (hpo_meet_mono (per_sym tz PB D hρ _ _) (le_refl _)).
      - intros B u.
        exact (ex_intro_at tz PB D ρ u u).
    Qed.

    Definition ps_rel_mor : PsMor Xρ Xσ := Build_PsMorphism tz PB (ex0 := ex0) Xρ Xσ ρ ispsm_rel.

  End SameObject.

  (** Two partial setoids on one object whose relations entail each
      other are isomorphic, through the classes of the relations. *)
  Definition ps_iso_of_le {A : C} {ρ σ : P (prod A A)} (hρ : IsPer tz PB (rx0 := rx0) ρ)
    (hσ : IsPer tz PB (rx0 := rx0) σ) (e : ρ ≤ σ) (e' : σ ≤ ρ)
    : Iso (C := PSC) (Build_PartialSetoid tz PB (rx0 := rx0) A ρ hρ)
        (Build_PartialSetoid tz PB (rx0 := rx0) A σ hσ).
  Proof.
    pose (Xρ := Build_PartialSetoid tz PB (rx0 := rx0) A ρ hρ).
    pose (Xσ := Build_PartialSetoid tz PB (rx0 := rx0) A σ hσ).
    pose (f := ps_rel_mor hρ hσ e e').
    pose (g := ps_rel_mor hσ hρ e' e).
    snapply (Build_Iso PSC _ _ (cls f)).
    snapply (Build_IsIso PSC _ _ _ (cls g)).
    - exact (ps_class_path tz PB (φ := ps_comp tz PB D f g) (ψ := ps_id tz PB D Xρ)
               (le_trans (ps_comp_mono tz PB D (le_refl _) e')
                  (ps_comp_id_r tz PB D (ps_id tz PB D Xρ)))).
    - exact (ps_class_path tz PB (φ := ps_comp tz PB D g f) (ψ := ps_id tz PB D Xσ)
               (le_trans (ps_comp_mono tz PB D (le_refl _) e)
                  (ps_comp_id_r tz PB D (ps_id tz PB D Xσ)))).
  Defined. (* data: its value is computed with *)

  (** * 4. Preservation of the terminal object and of binary products *)

  (** UniMath's [preserves_terminal_functor_to_partial_setoids]: the
      constant partial setoid on the terminal object is the terminal
      partial setoid. *)
  Theorem isterminal_constant : IsTerminal (C := PSC) (constant_functor z).
  Proof. exact (isterminal_ps_terminal tz PB D). Qed.

  Section Products.

    Context (X Y : C).

    Local Notation EQ := (per_at_eq_per tz PB D).

    (** Equality on [X × Y] entails equality of both components. *)
    Lemma eq_per_le_prod_per
      : eqp (prod X Y) ≤ prodp (eqp X) (eqp Y).
    Proof.
      apply hpo_meet_intro.
      - exact (le_trans (hd_eqm_comp tz PB D pr1 pr1 pr2) (snd (EQ _ _))).
      - exact (le_trans (hd_eqm_comp tz PB D pr2 pr1 pr2) (snd (EQ _ _))).
    Qed.

    (** Equality of both components entails equality on [X × Y]. *)
    Lemma prod_per_le_eq_per
      : prodp (eqp X) (eqp Y) ≤ eqp (prod X Y).
    Proof.
      refine (le_trans (hpo_meet_mono (fst (EQ _ _)) (fst (EQ _ _))) _).
      refine (le_trans (hd_eqm_pair tz PB D _ _ _ _) _).
      exact (eqm_path (pbpair_eta tz PB pr1) (pbpair_eta tz PB pr2)).
    Qed.

    (** The comparison of [F (X × Y)] with [F X × F Y]. *)
    Definition constant_prod_iso : Iso (C := PSC) (E (prod X Y)) (prodps (E X) (E Y))
      := ps_iso_of_le _ _ eq_per_le_prod_per prod_per_le_eq_per.

    Local Notation m := (ps_rel_mor (isper_eq_per tz PB D (prod X Y))
                           (isper_prod_per tz PB D (isper_eq_per tz PB D X)
                              (isper_eq_per tz PB D Y))
                           eq_per_le_prod_per prod_per_le_eq_per).

    (** The comparison followed by the first projection is [F π₁]:
        [π₁(p) = x] entails [p = p] and [π₁((x, y), x')]. *)
    Lemma constant_prod_pr1
      : ps_hom_comp tz PB D (iso_mor constant_prod_iso) (cls (ps_pr1 tz PB D (E X) (E Y)))
        = fmor constant_functor pr1.
    Proof.
      refine (ps_class_path tz PB (φ := ps_term pr1)
                (ψ := ps_comp tz PB D m (ps_pr1 tz PB D (E X) (E Y))) _)^.
      apply (rel_le_of_at tz PB D).
      refine (le_trans _ (ps_comp_intro tz PB D _ _ pr1 pr1 pr2)).
      apply hpo_meet_intro.
      - exact (le_trans (eqm_top _ _) (snd (per_at_eq_per tz PB D pr1 pr1))).
      - refine (le_trans _ (snd (ps_pr1_at tz PB D (E X) (E Y) pr1 pr2))).
        apply hpo_meet_intro.
        + exact (le_trans (fst (ps_term_at pr1 pr1 pr2)) (snd (per_at_eq_per tz PB D _ _))).
        + exact (le_trans (eqm_top _ _) (snd (per_at_eq_per tz PB D _ _))).
    Qed.

    (** The comparison followed by the second projection is [F π₂]. *)
    Lemma constant_prod_pr2
      : ps_hom_comp tz PB D (iso_mor constant_prod_iso) (cls (ps_pr2 tz PB D (E X) (E Y)))
        = fmor constant_functor pr2.
    Proof.
      refine (ps_class_path tz PB (φ := ps_term pr2)
                (ψ := ps_comp tz PB D m (ps_pr2 tz PB D (E X) (E Y))) _)^.
      apply (rel_le_of_at tz PB D).
      refine (le_trans _ (ps_comp_intro tz PB D _ _ pr1 pr1 pr2)).
      apply hpo_meet_intro.
      - exact (le_trans (eqm_top _ _) (snd (per_at_eq_per tz PB D pr1 pr1))).
      - refine (le_trans _ (snd (ps_pr2_at tz PB D (E X) (E Y) pr1 pr2))).
        apply hpo_meet_intro.
        + exact (le_trans (eqm_top _ _) (snd (per_at_eq_per tz PB D _ _))).
        + exact (le_trans (fst (ps_term_at pr2 pr1 pr2)) (snd (per_at_eq_per tz PB D _ _))).
    Qed.

    (** UniMath's preservation of binary products: [F (X × Y)], with
        [F π₁] and [F π₂], is a product of [F X] and [F Y]. *)
    Theorem isbinproduct_constant
      : IsBinProduct (C := PSC) (fmor constant_functor (pr1 : hom (prod X Y) X))
          (fmor constant_functor pr2).
    Proof.
      rewrite <- constant_prod_pr1, <- constant_prod_pr2.
      exact (isbinproduct_iso (isbinproduct_ps tz PB D (E X) (E Y)) _
               (iso_is_iso constant_prod_iso)).
    Qed.

  End Products.

End Constant.

(** * 5. Examples *)

Section Examples.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C).

  Local Notation D := (const_hyperdoctrine_bool (pbprod_binproduct tz PB)).

  (** The constant functor sends [X] to equality on [X]. *)
  Example constant_functor_ob (X : C)
    : constant_functor tz PB D X = eq_partial_setoid tz PB D X := idpath.

  (** In the constant hyperdoctrine of the booleans, equality is
      [true], so the graph of every morphism is [true]. *)
  Example const_ps_term_rel {X Y : C} (t : hom X Y)
    : psm_rel tz PB (ex0 := @const_quant C Bool) (ps_term tz PB D t) = true := idpath.

  (** The constant functor sends [t] to the class of its graph. *)
  Example constant_functor_mor {X Y : C} (t : hom X Y)
    : fmor (constant_functor tz PB D) t = ps_class tz PB (ps_term tz PB D t) := idpath.

  (** The comparison of [F (X × Y)] with [F X × F Y] is the class of
      equality on [X × Y]. *)
  Example constant_prod_iso_mor (X Y : C)
    : iso_mor (constant_prod_iso tz PB D X Y)
      = ps_class tz PB (ps_rel_mor tz PB D _ _ (eq_per_le_prod_per tz PB D X Y)
                          (prod_per_le_eq_per tz PB D X Y)) := idpath.

End Examples.
