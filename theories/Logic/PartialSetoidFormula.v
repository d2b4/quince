(** Formulas as monomorphisms of partial setoids, in a first-order
    hyperdoctrine. A formula [φ] on an object [A] of the base gives the
    partial setoid [x = x' ⊓ φ(x)] on [A] ([ps_formula]), and the same
    relation is a morphism from it to the constant partial setoid on [A]
    ([ps_formula_incl]), a monomorphism ([ismonic_ps_formula_incl]). An
    entailment [Δ ≤ s^* φ] along a term [s] gives a morphism
    [Δ(x) ⊓ s(x) = y] between the two partial setoids
    ([ps_entail_mor]), which makes the triangle with the inclusions and
    the constant morphism [s] commute ([ps_entail_comm]).

    Both come from a construction on any partial setoid [X]: a predicate
    [δ] on [X] that respects its relation restricts it to
    [x ~ x' ⊓ δ(x)] ([ps_restrict]), whose inclusion into [X] is monic,
    and a morphism of partial setoids that carries one such predicate
    into another restricts to them ([ps_restrict_mor]).

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.PERMonomorphisms,
    sections 1 and 2 ([formula_to_per_form], [formula_to_per_axioms],
    [formula_to_partial_setoid], [eq_in_formula_to_partial_setoid],
    [eq_from_formula_to_partial_setoid],
    [prop_from_formula_to_partial_setoid],
    [formula_to_partial_setoid_incl_form],
    [formula_to_partial_setoid_incl_laws],
    [formula_to_partial_setoid_incl],
    [isMonic_formula_to_partial_setoid_incl_eq],
    [isMonic_formula_to_partial_setoid_incl],
    [proof_to_partial_setoid_morphism_form],
    [proof_to_partial_setoid_morphism_laws],
    [proof_to_partial_setoid_morphism],
    [proof_to_partial_setoid_morphism_eq]; the file names no author),
    into the Coq-HoTT foundation, over the first-order hyperdoctrines of
    [Logic/Hyperdoctrine], as [Logic/PartialSetoidCategory] is. UniMath
    works with formulas on constant partial setoids directly; here they
    are the restrictions of [eq_partial_setoid A], and the restriction,
    its inclusion and restricted morphisms are proved for any partial
    setoid. UniMath's morphism from an entailment is
    [Δ(x) ⊓ φ(y) ⊓ y = s(x)]; here it is [Δ(x) ⊓ s(x) = y], whose
    [φ(y)] follows from the entailment. Reading an inclusion off the
    equation of classes in the monomorphism property needs [Univalence],
    as in [Logic/PartialSetoidEqualizer]. [ps_restrict], its laws,
    and [ps_restrict_mor] are original.

    Contents:
    1. Restriction to a predicate
    2. The inclusion, a monomorphism
    3. Restricted morphisms
    4. Formulas as partial setoids
    5. Examples

    Layer: Logic.

    Provenance: UniMath; module
    UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERMonomorphisms
    (sections 1 and 2: `formula_to_per_form`, `formula_to_per_axioms`,
    `formula_to_partial_setoid`, `eq_in_formula_to_partial_setoid`,
    `formula_to_partial_setoid_incl_laws`, `formula_to_partial_setoid_incl`,
    `isMonic_formula_to_partial_setoid_incl`,
    `proof_to_partial_setoid_morphism_form`,
    `proof_to_partial_setoid_morphism_laws`,
    `proof_to_partial_setoid_morphism`,
    `proof_to_partial_setoid_morphism_eq`); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1484 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category MonicEpi Terminal.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine
  HyperdoctrineLaws HyperdoctrineSoundness PartialSetoid PartialSetoidMorphism PartialSetoidCompose
  PartialSetoidCategory PartialSetoidProduct PartialSetoidEqualizer PartialSetoidConstant.

Local Open Scope hierarchy_scope.

Section Formula.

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
  Local Notation along := (per_at_along tz PB D).
  Local Notation comp_rel := (ps_comp_rel tz PB (rx0 := rx0) (ex0 := ex0)).
  Local Notation PSC := (partial_setoid_precategory tz PB D).
  Local Notation cls := (ps_class tz PB).
  Local Notation E := (eq_partial_setoid tz PB D).

  Local Instance hd_heyting_fibre_psf (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  (** A predicate respects a partial setoid's relation when it passes
      along it, at every context. *)
  Definition PsRespects (X : PS) (δ : P (ob X)) : Type
    := forall (A : C) (u v : hom A (ob X)), per_at (rel X) u v ⊓ rx u δ ≤ rx v δ.

  (** * 1. Restriction to a predicate *)

  Section Restrict.

    Context (X : PS) (δ : P (ob X)) (hδ : PsRespects X δ).

    Local Notation ρ := (rel X).
    Local Notation hρ := (ps_isper tz PB X).

    (** UniMath's [formula_to_per_form], for any partial setoid:
        [(x ~ x') ⊓ δ(x)]. *)
    Definition ps_restrict_per : P (prod (ob X) (ob X)) := per_at ρ pr1 pr2 ⊓ rx pr1 δ.

    (** UniMath's [eq_in_formula_to_partial_setoid],
        [eq_from_formula_to_partial_setoid] and
        [prop_from_formula_to_partial_setoid]. *)
    Lemma ps_restrict_at {A : C} (u v : hom A (ob X))
      : (per_at ps_restrict_per u v ≤ per_at ρ u v ⊓ rx u δ)
        * (per_at ρ u v ⊓ rx u δ ≤ per_at ps_restrict_per u v).
    Proof.
      pose (t := pair u v).
      pose (e1 := pbpair_pr1 tz PB u v).
      pose (e2 := pbpair_pr2 tz PB u v).
      split.
      - refine (le_trans (hd_rx_meet_le D t _ _) _).
        exact (hpo_meet_mono (fst (along ρ t e1 e2)) (snd (hd_rx_path_comp D e1^ _))).
      - refine (le_trans _ (hd_rx_meet D t _ _)).
        exact (hpo_meet_mono (snd (along ρ t e1 e2)) (fst (hd_rx_path_comp D e1^ _))).
    Qed.

    (** UniMath's [formula_to_per_axioms]. *)
    Theorem isper_ps_restrict_per : IsPer tz PB (rx0 := rx0) ps_restrict_per.
    Proof.
      split.
      - refine (le_trans (fst (ps_restrict_at _ _)) (le_trans _ (snd (ps_restrict_at _ _)))).
        exact (hpo_meet_intro _ _ _ (le_trans meet_l (per_sym tz PB D hρ _ _)) (hδ _ _ _)).
      - refine (le_trans (hpo_meet_mono (fst (ps_restrict_at _ _)) (fst (ps_restrict_at _ _)))
                  (le_trans _ (snd (ps_restrict_at _ _)))).
        exact (hpo_meet_intro _ _ _
                 (le_trans (hpo_meet_mono meet_l meet_l) (per_trans tz PB D hρ _ _ _))
                 (le_trans meet_l meet_r)).
    Qed.

    (** UniMath's [formula_to_partial_setoid], for any partial setoid. *)
    Definition ps_restrict : PS
      := Build_PartialSetoid tz PB (ob X) ps_restrict_per isper_ps_restrict_per.

    (** * 2. The inclusion, a monomorphism *)

    (** UniMath's [formula_to_partial_setoid_incl_laws], at every
        context: the graph of the inclusion is the relation of
        [ps_restrict]. *)
    Theorem ispsm_restrict_incl : IsPsMorphism tz PB (ex0 := ex0) ps_restrict X ps_restrict_per.
    Proof.
      apply (ispsm_of_at tz PB D).
      - intros A u v. exact (per_refl_l tz PB D isper_ps_restrict_per u v).
      - intros A u v.
        exact (le_trans (fst (ps_restrict_at u v)) (le_trans meet_l (per_refl_r tz PB D hρ _ _))).
      - intros A u1 u2 v1 v2.
        refine (le_trans _ (snd (ps_restrict_at _ _))).
        refine (le_trans (hpo_meet_mono (hpo_meet_mono (fst (ps_restrict_at _ _)) (le_refl _))
                            (fst (ps_restrict_at _ _))) _).
        apply hpo_meet_intro.
        + refine (le_trans _ (per_trans tz PB D hρ _ v1 _)).
          apply hpo_meet_intro; [| exact (le_trans meet_l meet_r)].
          refine (le_trans _ (per_trans tz PB D hρ _ u1 _)).
          exact (hpo_meet_intro _ _ _
                   (le_trans meet_l (le_trans meet_l (le_trans meet_l (per_sym tz PB D hρ _ _))))
                   (le_trans meet_r meet_l)).
        + exact (le_trans (le_trans meet_l meet_l) (hδ _ _ _)).
      - intros A u v1 v2.
        refine (le_trans (hpo_meet_mono (fst (ps_restrict_at _ _)) (fst (ps_restrict_at _ _))) _).
        refine (le_trans _ (per_trans tz PB D hρ _ u _)).
        exact (hpo_meet_intro _ _ _ (le_trans meet_l (le_trans meet_l (per_sym tz PB D hρ _ _)))
                 (le_trans meet_r meet_l)).
      - intros A u. exact (ex_intro_at tz PB D ps_restrict_per u u).
    Qed.

    (** UniMath's [formula_to_partial_setoid_incl], for any partial
        setoid. *)
    Definition ps_restrict_incl : PsMor ps_restrict X
      := Build_PsMorphism tz PB (ex0 := ex0) ps_restrict X ps_restrict_per ispsm_restrict_incl.

  End Restrict.

  (** The inclusion is monic: [ψ ; ι] is [ψ] up to inclusion, since
      the graph of [ι] is the relation of its domain. UniMath's
      [isMonic_formula_to_partial_setoid_incl_eq] and
      [isMonic_formula_to_partial_setoid_incl], for any restriction. *)
  Theorem ismonic_ps_restrict_incl `{Univalence} (X : PS) (δ : P (ob X)) (hδ : PsRespects X δ)
    : IsMonic (C := PSC) (cls (ps_restrict_incl X δ hδ)).
  Proof.
    pose (ι := ps_restrict_incl X δ hδ).
    intros W g h.
    revert h. srapply Quotient_ind_hprop. intro ψ2.
    revert g. srapply Quotient_ind_hprop. intros ψ1 p.
    pose proof (ps_class_path_le tz PB D (φ := ps_comp tz PB D ψ1 ι)
                  (ψ := ps_comp tz PB D ψ2 ι) p) as q.
    strip_truncations.
    apply (ps_class_path tz PB (φ := ψ1) (ψ := ψ2)).
    refine (le_trans _ (le_trans q (ps_comp_id_r tz PB D ψ2))).
    apply (rel_le_of_at tz PB D).
    refine (le_trans _ (ps_comp_intro tz PB D _ _ pr1 pr2 pr2)).
    exact (hpo_meet_intro _ _ _ (le_refl _) (psm_cod_defined tz PB D ψ1 pr1 pr2)).
  Qed.

  (** * 3. Restricted morphisms *)

  Section RestrictMor.

    Context {X Y : PS} (δ : P (ob X)) (hδ : PsRespects X δ) (ε : P (ob Y)) (hε : PsRespects Y ε)
      (f : PsMor X Y)
      (hf : forall (A : C) (u : hom A (ob X)) (v : hom A (ob Y)),
          rx u δ ⊓ per_at (psm_rel tz PB f) u v ≤ rx v ε).

    Local Notation φ := (psm_rel tz PB f).
    Local Notation RX := (ps_restrict_at X δ).
    Local Notation RY := (ps_restrict_at Y ε).

    (** UniMath's [proof_to_partial_setoid_morphism_form], for any
        morphism: [δ(x) ⊓ f(x, y)]. *)
    Definition ps_restrict_mor_rel : P (prod (ob X) (ob Y)) := rx pr1 δ ⊓ φ.

    Lemma ps_restrict_mor_at {A : C} (u : hom A (ob X)) (v : hom A (ob Y))
      : (per_at ps_restrict_mor_rel u v ≤ rx u δ ⊓ per_at φ u v)
        * (rx u δ ⊓ per_at φ u v ≤ per_at ps_restrict_mor_rel u v).
    Proof.
      pose (e1 := pbpair_pr1 tz PB u v).
      split.
      - refine (le_trans (hd_rx_meet_le D _ _ _) _).
        exact (hpo_meet_mono (snd (hd_rx_path_comp D e1^ _)) (le_refl _)).
      - refine (le_trans _ (hd_rx_meet D _ _ _)).
        exact (hpo_meet_mono (fst (hd_rx_path_comp D e1^ _)) (le_refl _)).
    Qed.

    (** UniMath's [proof_to_partial_setoid_morphism_laws], at every
        context. *)
    Theorem ispsm_restrict_mor
      : IsPsMorphism tz PB (ex0 := ex0) (ps_restrict X δ hδ) (ps_restrict Y ε hε)
          ps_restrict_mor_rel.
    Proof.
      apply (ispsm_of_at tz PB D).
      - intros A u v.
        refine (le_trans (fst (ps_restrict_mor_at u v)) (le_trans _ (snd (RX u u)))).
        exact (hpo_meet_intro _ _ _ (le_trans meet_r (psm_dom_defined tz PB D f u v)) meet_l).
      - intros A u v.
        refine (le_trans (fst (ps_restrict_mor_at u v)) (le_trans _ (snd (RY v v)))).
        exact (hpo_meet_intro _ _ _ (le_trans meet_r (psm_cod_defined tz PB D f u v)) (hf _ _ _)).
      - intros A u1 u2 v1 v2.
        refine (le_trans (hpo_meet_mono (hpo_meet_mono (fst (RX _ _)) (fst (RY _ _)))
                            (fst (ps_restrict_mor_at _ _))) _).
        refine (le_trans _ (snd (ps_restrict_mor_at _ _))).
        apply hpo_meet_intro.
        + exact (le_trans (le_trans meet_l meet_l) (hδ _ _ _)).
        + refine (le_trans _ (psm_eq_defined tz PB D f u1 u2 v1 v2)).
          apply hpo_meet_intro; [apply hpo_meet_intro |].
          * exact (le_trans meet_l (le_trans meet_l meet_l)).
          * exact (le_trans meet_l (le_trans meet_r meet_l)).
          * exact (le_trans meet_r meet_r).
      - intros A u v1 v2.
        refine (le_trans _ (snd (RY _ _))).
        apply hpo_meet_intro.
        + refine (le_trans _ (psm_unique_im tz PB D f u v1 v2)).
          exact (hpo_meet_mono (le_trans (fst (ps_restrict_mor_at _ _)) meet_r)
                   (le_trans (fst (ps_restrict_mor_at _ _)) meet_r)).
        + exact (le_trans meet_l (le_trans (fst (ps_restrict_mor_at _ _)) (hf _ _ _))).
      - intros A u.
        refine (le_trans (fst (RX u u)) _).
        refine (le_trans (hpo_meet_intro _ _ _ meet_r
                            (le_trans meet_l (psm_hom_exists tz PB D f u))) _).
        refine (le_trans (hd_ex_frobenius D _ _) (hd_ex_mono D _)).
        refine (le_trans _ (snd (ps_restrict_mor_at _ _))).
        exact (hpo_meet_mono (snd (hd_rx_path_comp D idpath _)) (le_refl _)).
    Qed.

    (** UniMath's [proof_to_partial_setoid_morphism], for any
        morphism. *)
    Definition ps_restrict_mor : PsMor (ps_restrict X δ hδ) (ps_restrict Y ε hε)
      := Build_PsMorphism tz PB (ex0 := ex0) (ps_restrict X δ hδ) (ps_restrict Y ε hε)
           ps_restrict_mor_rel ispsm_restrict_mor.

    (** UniMath's [proof_to_partial_setoid_morphism_eq], for any
        morphism: the square of the restricted morphism, the inclusions
        and [f] commutes. One inclusion: the restricted morphism
        followed by an inclusion is included in itself, and [δ(x) ⊓
        f(x, y)] passes through [x] itself. *)
    Theorem ps_restrict_mor_comm
      : cls (ps_comp tz PB D ps_restrict_mor (ps_restrict_incl Y ε hε))
        = cls (ps_comp tz PB D (ps_restrict_incl X δ hδ) f).
    Proof.
      apply (ps_class_path tz PB (φ := ps_comp tz PB D ps_restrict_mor (ps_restrict_incl Y ε hε))
               (ψ := ps_comp tz PB D (ps_restrict_incl X δ hδ) f)).
      refine (le_trans (ps_comp_id_r tz PB D ps_restrict_mor) _).
      apply (rel_le_of_at tz PB D).
      refine (le_trans (fst (ps_restrict_mor_at pr1 pr2)) _).
      refine (le_trans _ (ps_comp_intro tz PB D _ _ pr1 pr1 pr2)).
      refine (hpo_meet_intro _ _ _ (le_trans _ (snd (RX pr1 pr1))) meet_r).
      exact (hpo_meet_intro _ _ _ (le_trans meet_r (psm_dom_defined tz PB D f pr1 pr2)) meet_l).
    Qed.

  End RestrictMor.

  (** * 4. Formulas as partial setoids *)

  (** A formula respects equality. *)
  Lemma ps_formula_respects {A : C} (φ : P A) : PsRespects (E A) φ.
  Proof.
    intros B u v.
    refine (le_trans (hpo_meet_mono (fst (per_at_eq_per tz PB D u v)) (le_refl _)) _).
    exact (hd_eqm_subst tz PB D φ u v).
  Qed.

  (** UniMath's [formula_to_partial_setoid]: [x = x' ⊓ φ(x)]. *)
  Definition ps_formula {A : C} (φ : P A) : PS := ps_restrict (E A) φ (ps_formula_respects φ).

  (** UniMath's [formula_to_partial_setoid_incl]. *)
  Definition ps_formula_incl {A : C} (φ : P A) : PsMor (ps_formula φ) (E A)
    := ps_restrict_incl (E A) φ (ps_formula_respects φ).

  (** UniMath's [isMonic_formula_to_partial_setoid_incl]. *)
  Theorem ismonic_ps_formula_incl `{Univalence} {A : C} (φ : P A)
    : IsMonic (C := PSC) (cls (ps_formula_incl φ)).
  Proof. exact (ismonic_ps_restrict_incl (E A) φ (ps_formula_respects φ)). Qed.

  Section Entailment.

    Context {Γ1 Γ2 : C} {Δ : P Γ1} {φ : P Γ2} {s : hom Γ1 Γ2} (q : Δ ≤ rx s φ).

    (** [Δ(u) ⊓ s(u) = v] entails [φ(v)]. *)
    Lemma ps_entail_transfer {A : C} (u : hom A Γ1) (v : hom A Γ2)
      : rx u Δ ⊓ per_at (ps_term_rel tz PB (rx0 := rx0) (eq0 := eq0) s) u v ≤ rx v φ.
    Proof.
      refine (le_trans _ (hd_eqm_subst tz PB D φ (cat_comp u s) v)).
      refine (le_trans (hpo_meet_mono (le_trans (hd_rx_mono D u q)
                                          (snd (hd_rx_path_comp D idpath φ)))
                          (fst (ps_term_at tz PB D s u v))) _).
      exact (hpo_meet_intro _ _ _ meet_r meet_l).
    Qed.

    (** UniMath's [proof_to_partial_setoid_morphism]:
        [Δ(x) ⊓ s(x) = y]. *)
    Definition ps_entail_mor : PsMor (ps_formula Δ) (ps_formula φ)
      := ps_restrict_mor (X := E Γ1) (Y := E Γ2) Δ _ φ _ (ps_term tz PB D s) (@ps_entail_transfer).

    (** UniMath's [proof_to_partial_setoid_morphism_eq]: the triangle
        over the constant morphism [s] commutes. *)
    Theorem ps_entail_comm
      : cls (ps_comp tz PB D ps_entail_mor (ps_formula_incl φ))
        = cls (ps_comp tz PB D (ps_formula_incl Δ) (ps_term tz PB D s)).
    Proof. exact (ps_restrict_mor_comm (X := E Γ1) (Y := E Γ2) Δ _ φ _ (ps_term tz PB D s)
                   (@ps_entail_transfer)). Qed.

  End Entailment.

End Formula.

(** * 5. Examples *)

Section Examples.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (A B : C).

  Local Notation D := (const_hyperdoctrine_bool (pbprod_binproduct tz PB)).

  (** In the constant hyperdoctrine of the booleans, equality is
      [true], so the partial setoid of a formula [b] relates by [b]. *)
  Example const_ps_formula_rel (b : Bool)
    : ps_rel tz PB (ps_formula tz PB D (A := A) b) = b := idpath.

  (** Its inclusion has the same graph. *)
  Example const_ps_formula_incl_rel (b : Bool)
    : psm_rel tz PB (ex0 := @const_quant C Bool) (ps_formula_incl tz PB D (A := A) b) = b
    := idpath.

  (** The morphism from [true ≤ s^* true] along any term [s] is
      [true]. *)
  Example const_ps_entail_mor_rel (s : hom A B) (q : true ≤ const_rx s true)
    : psm_rel tz PB (ex0 := @const_quant C Bool) (ps_entail_mor tz PB D (Δ := true) q) = true
    := idpath.

End Examples.
