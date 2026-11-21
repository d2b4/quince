(** Equalizers of partial setoids in a first-order hyperdoctrine. For
    morphisms [φ, ψ : X -> Y], [φ] and [ψ] agree at [x] when
    [δ(x) = ∃y. φ(x, y) ⊓ ψ(x, y)] ([ps_agree]). The equalizer is [X]
    with [x ~ x'] narrowed to [(x ~ x') ⊓ δ(x)] ([ps_equalizer]), and
    the inclusion into [X] has that relation as its graph
    ([ps_eq_incl]), with [e ; φ ≤ e ; ψ] ([ps_eq_incl_eq]). A morphism
    [χ : W -> X] with [χ ; φ ≤ χ ; ψ] keeps its graph as a morphism
    into the equalizer ([ps_to_eq]), with [m ; e ≤ χ]
    ([ps_to_eq_incl]), and any [ζ] with [ζ ; e ≤ χ] is included in it
    ([ps_to_eq_unique]). So the class of the inclusion is an equalizer
    in [partial_setoid_precategory] ([isequalizer_ps]).

    The universal property starts from an equation of classes of
    morphisms, and reads an inclusion off it: equal classes are merely
    included ([ps_class_path_le]). The quotient is by inclusion, a
    relation that need not be a proposition, so the proof goes through
    the proposition [ps_below], defined by recursion into [HProp];
    this needs [Univalence], as Coq-HoTT's [related_quotient_paths]
    does.

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.PEREqualizers, sections
    1 to 5 ([equalizer_per_form], [equalizer_per_axioms],
    [equalizer_per], [equalizer_partial_setoid],
    [equalizer_partial_setoid_morphism_form],
    [equalizer_partial_setoid_morphism_laws],
    [equalizer_partial_setoid_morphism],
    [equalizer_partial_setoid_morphism_eq],
    [morphism_to_equalizer_partial_setoid_form],
    [morphism_to_equalizer_partial_setoid_laws],
    [morphism_to_equalizer_partial_setoid],
    [morphism_to_equalizer_partial_setoid_eq],
    [morphism_to_equalizer_partial_setoid_unique],
    [equalizers_partial_setoid]; the file names no author), into the
    Coq-HoTT foundation, over the first-order hyperdoctrines of
    [Logic/Hyperdoctrine], as [Logic/PartialSetoidProduct] is. UniMath
    writes the narrowed relation as [x ~ x' ∧ ∃y. φ(x, y) ∧ ψ(x, y)]
    over [(X × X) × Y]; here the existential is the predicate [δ] on
    [X], reindexed along the first projection, which Beck-Chevalley
    makes the same. UniMath proves the laws in the internal language
    and each equation of morphisms as an equality of formulas in both
    directions; here the laws hold at every context and each equation
    is one inclusion. UniMath's accessors of section 2 are
    [ps_eq_per_at]. [ps_below], [ps_class_path_le], [ps_agree],
    [ps_agree_intro], [ps_agree_elim], [ps_agree_resp],
    [ps_agree_transfer], [ps_to_eq_transfer] and [ps_to_eq_agree] are
    original.

    Contents:
    1. Equal classes are merely included
    2. The equalizer partial setoid
    3. The inclusion of the equalizer
    4. The morphism to the equalizer
    5. Equalizers
    6. Examples

    Layer: Logic.

    Provenance: UniMath; module
    UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PEREqualizers
    (sections 1 to 5: `equalizer_per_form`, `equalizer_per_axioms`,
    `equalizer_per`, `equalizer_partial_setoid`,
    `eq_in_equalizer_partial_setoid`, `from_eq_in_equalizer_partial_setoid`,
    `equalizer_partial_setoid_morphism_form`,
    `equalizer_partial_setoid_morphism_laws`,
    `equalizer_partial_setoid_morphism`,
    `equalizer_partial_setoid_morphism_eq`,
    `morphism_to_equalizer_partial_setoid_form`,
    `morphism_to_equalizer_partial_setoid_laws`,
    `morphism_to_equalizer_partial_setoid`,
    `morphism_to_equalizer_partial_setoid_eq`,
    `morphism_to_equalizer_partial_setoid_unique`,
    `equalizers_partial_setoid`); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 840 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Terminal Equalizer.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine
  HyperdoctrineLaws PartialSetoid PartialSetoidMorphism PartialSetoidCompose
  PartialSetoidCategory PartialSetoidProduct.

Local Open Scope hierarchy_scope.

Section Equalizer.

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
  Local Notation per_at := (per_at tz PB (rx0 := rx0)).
  Local Notation PS := (PartialSetoid tz PB (rx0 := rx0)).
  Local Notation ob := (ps_ob tz PB).
  Local Notation rel := (ps_rel tz PB).
  Local Notation PsMor := (PsMorphism tz PB (ex0 := ex0)).
  Local Notation along := (per_at_along tz PB D).
  Local Notation comp_rel := (ps_comp_rel tz PB (rx0 := rx0) (ex0 := ex0)).
  Local Notation dom := (psm_dom_defined tz PB D).
  Local Notation cod := (psm_cod_defined tz PB D).
  Local Notation eqd := (psm_eq_defined tz PB D).
  Local Notation uni := (psm_unique_im tz PB D).
  Local Notation tot := (psm_hom_exists tz PB D).

  Local Instance hd_heyting_fibre_pse (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  (** * 1. Equal classes are merely included *)

  Section Effective.

    Context `{Univalence}.

    (** The classes of morphisms merely included in [ψ]. Inclusion of
        [φ] in [φ'] gives the converse inclusion ([psm_le_ge]), so the
        two classes give the same proposition. *)
    Definition ps_below {X Y : PS} (ψ : PsMor X Y) : ps_hom tz PB (ex0 := ex0) X Y -> HProp.
    Proof.
      snapply Quotient_rec.
      - exact _.
      - intro φ. exact (Build_HProp (merely (psm_rel tz PB φ ≤ psm_rel tz PB ψ))).
      - intros φ φ' p. apply path_hprop. srapply equiv_iff_hprop; cbn.
        + intro q. strip_truncations. exact (tr (le_trans (psm_le_ge tz PB D φ φ' p) q)).
        + intro q. strip_truncations. exact (tr (le_trans p q)).
    Defined. (* computes: [ps_class_path_le] transports along it at a class *)

    Lemma ps_class_path_le {X Y : PS} {φ ψ : PsMor X Y}
      : ps_class tz PB φ = ps_class tz PB ψ -> merely (psm_rel tz PB φ ≤ psm_rel tz PB ψ).
    Proof.
      intro e. exact (transport (fun c => ps_below ψ c : Type) e^ (tr (le_refl _))).
    Qed.

  End Effective.

  Section Narrowed.

    Context {X Y : PS} (φ ψ : PsMor X Y).

    Local Notation ρ := (rel X).
    Local Notation hρ := (ps_isper tz PB X).
    Local Notation f := (psm_rel tz PB φ).
    Local Notation g := (psm_rel tz PB ψ).

    (** * 2. The equalizer partial setoid *)

    (** [δ(x) = ∃y. φ(x, y) ⊓ ψ(x, y)]: [φ] and [ψ] agree at [x]. *)
    Definition ps_agree : P (ob X) := ex (per_at f pr1 pr2 ⊓ per_at g pr1 pr2).

    Lemma ps_agree_intro {A : C} (u : hom A (ob X)) (y : hom A (ob Y))
      : per_at f u y ⊓ per_at g u y ≤ rx u ps_agree.
    Proof.
      refine (le_trans _ (ex_intro_along tz PB D _ u y)).
      refine (le_trans _ (hd_rx_meet D _ _ _)).
      exact (hpo_meet_mono (snd (along f _ (pbpair_pr1 tz PB u y) (pbpair_pr2 tz PB u y)))
               (snd (along g _ (pbpair_pr1 tz PB u y) (pbpair_pr2 tz PB u y)))).
    Qed.

    (** To bound [γ ⊓ δ(u)], bound [γ ⊓ φ(u, y) ⊓ ψ(u, y)] at the
        generic [y]. *)
    Lemma ps_agree_elim {A : C} (u : hom A (ob X)) (γ θ : P A)
      (h : rx pr1 γ ⊓ (per_at f (cat_comp pr1 u) pr2 ⊓ per_at g (cat_comp pr1 u) pr2)
           ≤ rx pr1 θ)
      : γ ⊓ rx u ps_agree ≤ θ.
    Proof.
      pose (e1 := hd_times_pr1 (pbprod_binproduct tz PB) (ob Y) u).
      pose (e2 := hd_times_pr2 (pbprod_binproduct tz PB) (ob Y) u).
      refine (le_trans (hpo_meet_mono (le_refl _) (hd_ex_bc D u _)) _).
      refine (le_trans (hd_ex_frobenius D _ _) (snd (hd_ex_adj D _ _) _)).
      refine (le_trans _ h).
      refine (hpo_meet_mono (le_refl _) _).
      refine (le_trans (hd_rx_meet_le D _ _ _) _).
      exact (hpo_meet_mono (fst (along f _ e1 e2)) (fst (along g _ e1 e2))).
    Qed.

    (** Agreement is carried along [~]. *)
    Lemma ps_agree_resp {A : C} (u v : hom A (ob X))
      : per_at ρ u v ⊓ rx u ps_agree ≤ rx v ps_agree.
    Proof.
      apply ps_agree_elim.
      refine (le_trans _ (fst (hd_rx_path_comp D idpath _))).
      refine (le_trans _ (ps_agree_intro _ pr2)).
      refine (le_trans (hpo_meet_mono (fst (along ρ pr1 idpath idpath)) (le_refl _)) _).
      apply hpo_meet_intro.
      - refine (le_trans _ (eqd φ _ _ pr2 pr2)).
        apply hpo_meet_intro; [apply hpo_meet_intro |].
        + exact meet_l.
        + exact (le_trans meet_r (le_trans meet_l (cod φ _ _))).
        + exact (le_trans meet_r meet_l).
      - refine (le_trans _ (eqd ψ _ _ pr2 pr2)).
        apply hpo_meet_intro; [apply hpo_meet_intro |].
        + exact meet_l.
        + exact (le_trans meet_r (le_trans meet_r (cod ψ _ _))).
        + exact (le_trans meet_r meet_r).
    Qed.

    (** Where [φ] and [ψ] agree, [φ(u, y)] gives [ψ(u, y)]. *)
    Lemma ps_agree_transfer {A : C} (u : hom A (ob X)) (y : hom A (ob Y))
      : per_at f u y ⊓ rx u ps_agree ≤ per_at g u y.
    Proof.
      apply ps_agree_elim.
      refine (le_trans _ (snd (along g pr1 idpath idpath))).
      refine (le_trans (hpo_meet_mono (fst (along f pr1 idpath idpath)) (le_refl _)) _).
      refine (le_trans _ (eqd ψ _ _ pr2 (cat_comp pr1 y))).
      apply hpo_meet_intro; [apply hpo_meet_intro |].
      - exact (le_trans meet_l (dom φ _ _)).
      - refine (le_trans _ (uni φ _ _ _)).
        exact (hpo_meet_intro _ _ _ (le_trans meet_r meet_l) meet_l).
      - exact (le_trans meet_r meet_r).
    Qed.

    (** UniMath's [equalizer_per_form]: [(x ~ x') ⊓ δ(x)]. *)
    Definition ps_eq_per : P (prod (ob X) (ob X)) := per_at ρ pr1 pr2 ⊓ rx pr1 ps_agree.

    (** UniMath's [eq_in_equalizer_partial_setoid] and
        [from_eq_in_equalizer_partial_setoid]. *)
    Lemma ps_eq_per_at {A : C} (u v : hom A (ob X))
      : (per_at ps_eq_per u v ≤ per_at ρ u v ⊓ rx u ps_agree)
        * (per_at ρ u v ⊓ rx u ps_agree ≤ per_at ps_eq_per u v).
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

    (** UniMath's [equalizer_per_axioms]. *)
    Theorem isper_ps_eq_per : IsPer tz PB (rx0 := rx0) ps_eq_per.
    Proof.
      split.
      - refine (le_trans (fst (ps_eq_per_at _ _)) (le_trans _ (snd (ps_eq_per_at _ _)))).
        exact (hpo_meet_intro _ _ _ (le_trans meet_l (per_sym tz PB D hρ _ _)) (ps_agree_resp _ _)).
      - refine (le_trans (hpo_meet_mono (fst (ps_eq_per_at _ _)) (fst (ps_eq_per_at _ _)))
                  (le_trans _ (snd (ps_eq_per_at _ _)))).
        exact (hpo_meet_intro _ _ _ (le_trans (hpo_meet_mono meet_l meet_l) (per_trans tz PB D hρ _ _ _))
                 (le_trans meet_l meet_r)).
    Qed.

    (** UniMath's [equalizer_partial_setoid]. *)
    Definition ps_equalizer : PS := Build_PartialSetoid tz PB (ob X) ps_eq_per isper_ps_eq_per.

    (** * 3. The inclusion of the equalizer *)

    (** UniMath's [equalizer_partial_setoid_morphism_laws], at every
        context: the graph of the inclusion is [ps_eq_per]. *)
    Theorem ispsm_eq_incl : IsPsMorphism tz PB (ex0 := ex0) ps_equalizer X ps_eq_per.
    Proof.
      apply (ispsm_of_at tz PB D).
      - intros A u v. exact (per_refl_l tz PB D isper_ps_eq_per u v).
      - intros A u v.
        exact (le_trans (fst (ps_eq_per_at u v)) (le_trans meet_l (per_refl_r tz PB D hρ _ _))).
      - intros A u1 u2 v1 v2.
        refine (le_trans _ (snd (ps_eq_per_at _ _))).
        refine (le_trans (hpo_meet_mono (hpo_meet_mono (fst (ps_eq_per_at _ _)) (le_refl _))
                            (fst (ps_eq_per_at _ _))) _).
        apply hpo_meet_intro.
        + refine (le_trans _ (per_trans tz PB D hρ _ v1 _)).
          apply hpo_meet_intro; [| exact (le_trans meet_l meet_r)].
          refine (le_trans _ (per_trans tz PB D hρ _ u1 _)).
          exact (hpo_meet_intro _ _ _
                   (le_trans meet_l (le_trans meet_l (le_trans meet_l (per_sym tz PB D hρ _ _))))
                   (le_trans meet_r meet_l)).
        + exact (le_trans (le_trans meet_l meet_l) (ps_agree_resp _ _)).
      - intros A u v1 v2.
        refine (le_trans (hpo_meet_mono (fst (ps_eq_per_at _ _)) (fst (ps_eq_per_at _ _))) _).
        refine (le_trans _ (per_trans tz PB D hρ _ u _)).
        exact (hpo_meet_intro _ _ _ (le_trans meet_l (le_trans meet_l (per_sym tz PB D hρ _ _)))
                 (le_trans meet_r meet_l)).
      - intros A u. exact (ex_intro_at tz PB D ps_eq_per u u).
    Qed.

    (** UniMath's [equalizer_partial_setoid_morphism]. *)
    Definition ps_eq_incl : PsMor ps_equalizer X
      := Build_PsMorphism tz PB (ex0 := ex0) ps_equalizer X ps_eq_per ispsm_eq_incl.

    (** UniMath's [equalizer_partial_setoid_morphism_eq], one way. *)
    Theorem ps_eq_incl_eq : comp_rel ps_eq_per f ≤ comp_rel ps_eq_per g.
    Proof.
      apply (rel_le_of_at tz PB D).
      apply (ps_comp_elim' tz PB D).
      refine (le_trans _ (snd (along (comp_rel ps_eq_per g) pr1 idpath idpath))).
      refine (le_trans _ (ps_comp_intro tz PB D _ _ _ pr2 _)).
      apply hpo_meet_intro; [exact meet_l |].
      refine (le_trans _ (ps_agree_transfer _ _)).
      refine (hpo_meet_intro _ _ _ meet_r _).
      refine (le_trans meet_l (le_trans (per_refl_r tz PB D isper_ps_eq_per _ _) _)).
      exact (le_trans (fst (ps_eq_per_at _ _)) meet_r).
    Qed.

    (** * 4. The morphism to the equalizer *)

    Section ToEqualizer.

      Context {W : PS} (χ : PsMor W X)
        (hχ : comp_rel (psm_rel tz PB χ) f ≤ comp_rel (psm_rel tz PB χ) g).

      Local Notation c := (psm_rel tz PB χ).

      (** [χ(w, x) ⊓ φ(x, y) ≤ ψ(x, y)]: [(χ ; φ)(w, y)] gives
          [ψ(x', y)] for some [x'] with [χ(w, x')], and [x' ~ x]. *)
      Lemma ps_to_eq_transfer {A : C} (w : hom A (ob W)) (x : hom A (ob X)) (y : hom A (ob Y))
        : per_at c w x ⊓ per_at f x y ≤ per_at g x y.
      Proof.
        refine (le_trans (hpo_meet_intro _ _ _ (le_refl _)
                  (le_trans (ps_comp_intro tz PB D _ _ w x y) (hd_rx_mono D _ hχ))) _).
        apply (ps_comp_elim tz PB D).
        refine (le_trans _ (snd (along g pr1 idpath idpath))).
        refine (le_trans (hpo_meet_mono (le_trans (hd_rx_meet_le D _ _ _)
                   (hpo_meet_mono (fst (along c pr1 idpath idpath))
                      (fst (along f pr1 idpath idpath)))) (le_refl _)) _).
        refine (le_trans _ (eqd ψ pr2 _ _ _)).
        apply hpo_meet_intro; [apply hpo_meet_intro |].
        - refine (le_trans _ (uni χ _ _ _)).
          exact (hpo_meet_intro _ _ _ (le_trans meet_r meet_l) (le_trans meet_l meet_l)).
        - exact (le_trans meet_l (le_trans meet_r (cod φ _ _))).
        - exact (le_trans meet_r meet_r).
      Qed.

      (** [φ] and [ψ] agree on the image of [χ]. *)
      Lemma ps_to_eq_agree {A : C} (w : hom A (ob W)) (x : hom A (ob X))
        : per_at c w x ≤ rx x ps_agree.
      Proof.
        refine (le_trans (hpo_meet_intro _ _ _ (le_refl _) (le_trans (cod χ w x) (tot φ x))) _).
        refine (le_trans (hd_ex_frobenius D _ _) (snd (hd_ex_adj D _ _) _)).
        refine (le_trans _ (fst (hd_rx_path_comp D idpath _))).
        refine (le_trans _ (ps_agree_intro _ pr2)).
        refine (le_trans (hpo_meet_mono (fst (along c pr1 idpath idpath)) (le_refl _)) _).
        exact (hpo_meet_intro _ _ _ meet_r (ps_to_eq_transfer _ _ _)).
      Qed.

      (** UniMath's [morphism_to_equalizer_partial_setoid_laws], at
          every context: the graph is [χ]'s own. *)
      Theorem ispsm_to_eq : IsPsMorphism tz PB (ex0 := ex0) W ps_equalizer c.
      Proof.
        apply (ispsm_of_at tz PB D).
        - intros A w x. exact (dom χ _ _).
        - intros A w x.
          exact (le_trans (hpo_meet_intro _ _ _ (cod χ _ _) (ps_to_eq_agree _ _))
                   (snd (ps_eq_per_at x x))).
        - intros A w1 w2 x1 x2.
          refine (le_trans _ (eqd χ _ _ _ _)).
          exact (hpo_meet_mono (hpo_meet_mono (le_refl _) (le_trans (fst (ps_eq_per_at _ _)) meet_l))
                   (le_refl _)).
        - intros A w x1 x2.
          refine (le_trans _ (snd (ps_eq_per_at _ _))).
          exact (hpo_meet_intro _ _ _ (uni χ _ _ _) (le_trans meet_l (ps_to_eq_agree _ _))).
        - intros A w. exact (tot χ w).
      Qed.

      (** UniMath's [morphism_to_equalizer_partial_setoid]. *)
      Definition ps_to_eq : PsMor W ps_equalizer
        := Build_PsMorphism tz PB (ex0 := ex0) W ps_equalizer c ispsm_to_eq.

      (** UniMath's [morphism_to_equalizer_partial_setoid_eq], one
          way. *)
      Theorem ps_to_eq_incl : comp_rel c ps_eq_per ≤ c.
      Proof.
        apply (rel_le_of_at tz PB D).
        apply (ps_comp_elim' tz PB D).
        refine (le_trans _ (snd (along c pr1 idpath idpath))).
        refine (le_trans _ (eqd χ _ _ pr2 _)).
        apply hpo_meet_intro; [apply hpo_meet_intro |].
        - exact (le_trans meet_l (dom χ _ _)).
        - exact (le_trans meet_r (le_trans (fst (ps_eq_per_at _ _)) meet_l)).
        - exact meet_l.
      Qed.

      (** UniMath's [morphism_to_equalizer_partial_setoid_unique], one
          way: [ζ] is included in [ζ ; e]. *)
      Theorem ps_to_eq_unique (ζ : PsMor W ps_equalizer)
        (hζ : comp_rel (psm_rel tz PB ζ) ps_eq_per ≤ c)
        : psm_rel tz PB ζ ≤ c.
      Proof.
        refine (le_trans _ hζ).
        apply (rel_le_of_at tz PB D).
        refine (le_trans _ (ps_comp_intro tz PB D _ _ pr1 pr2 pr2)).
        exact (hpo_meet_intro _ _ _ (le_refl _) (cod ζ _ _)).
      Qed.

    End ToEqualizer.

  End Narrowed.

  (** * 5. Equalizers *)

  Section Equalizers.

    Context `{Univalence}.

    Local Notation cls := (ps_class tz PB).

    (** UniMath's [equalizers_partial_setoid]. An equation of classes
        gives an inclusion merely, which is enough, as being
        contractible is a proposition. *)
    Theorem isequalizer_ps {X Y : PS} (φ ψ : PsMor X Y)
      : IsEqualizer (C := partial_setoid_precategory tz PB D) (cls φ) (cls ψ)
          (cls (ps_eq_incl φ ψ)).
    Proof.
      split.
      - exact (ps_class_path tz PB (φ := ps_comp tz PB D (ps_eq_incl φ ψ) φ)
                 (ψ := ps_comp tz PB D (ps_eq_incl φ ψ) ψ) (ps_eq_incl_eq φ ψ)).
      - intros W h. revert h. srapply Quotient_ind_hprop. intros χ p.
        pose proof (ps_class_path_le (φ := ps_comp tz PB D χ φ) (ψ := ps_comp tz PB D χ ψ) p) as q.
        strip_truncations.
        snapply Build_Contr.
        + exact (cls (ps_to_eq φ ψ χ q);
                 ps_class_path tz PB (φ := ps_comp tz PB D (ps_to_eq φ ψ χ q) (ps_eq_incl φ ψ))
                   (ψ := χ) (ps_to_eq_incl φ ψ χ)).
        + intros [k r]. apply path_sigma_hprop; cbn.
          revert k r. srapply Quotient_ind_hprop. intros ζ r.
          pose proof (ps_class_path_le (φ := ps_comp tz PB D ζ (ps_eq_incl φ ψ)) (ψ := χ) r) as r'.
          strip_truncations.
          exact (ps_class_path tz PB (φ := ζ) (ψ := ps_to_eq φ ψ χ q)
                   (ps_to_eq_unique φ ψ χ ζ r'))^.
    Qed.

  End Equalizers.

End Equalizer.

(** * 6. Examples *)

Section Examples.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (X Y : C).

  Local Notation D := (const_hyperdoctrine_bool (pbprod_binproduct tz PB)).
  Local Notation E := (eq_partial_setoid tz PB D).
  Local Notation t := (const_true_psmorphism tz PB).

  (** In the constant hyperdoctrine of the booleans, the two [true]
      morphisms agree everywhere, and the equalizer of [true] with
      itself relates by [true ⊓ true], which computes to [true]. *)
  Example const_ps_agree : ps_agree tz PB (t X Y) (t X Y) = true := idpath.

  Example const_ps_eq_per
    : ps_rel tz PB (ps_equalizer tz PB D (t X Y) (t X Y)) = true := idpath.

  (** The graph of the inclusion is the narrowed relation. *)
  Example ps_eq_incl_rel
    : psm_rel tz PB (ps_eq_incl tz PB D (t X Y) (t X Y)) = ps_eq_per tz PB (t X Y) (t X Y)
    := idpath.

End Examples.
