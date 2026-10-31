(** Binary products of partial setoids in a first-order hyperdoctrine.
    The product of [X] and [Y] is [prod_partial_setoid X Y], related
    componentwise. The first projection is
    [π₁((x, y), x') = (x ~ x') ⊓ (y ~ y)] ([ps_pr1]), the second
    [π₂((x, y), y') = (x ~ x) ⊓ (y ~ y')] ([ps_pr2]); each keeps the
    other component defined, as a morphism must be strict. Two
    morphisms [φ : W -> X] and [ψ : W -> Y] pair to
    [⟨φ, ψ⟩(w, (x, y)) = φ(w, x) ⊓ ψ(w, y)] ([ps_pair]), with
    [⟨φ, ψ⟩ ; π₁ ≤ φ] ([ps_pair_pr1]) and [⟨φ, ψ⟩ ; π₂ ≤ ψ]
    ([ps_pair_pr2]); every [χ : W -> X × Y] is included in
    [⟨χ ; π₁, χ ; π₂⟩] ([ps_pair_eta]). So the classes of [π₁] and
    [π₂] make [prod_partial_setoid X Y] a binary product in
    [partial_setoid_precategory] ([isbinproduct_ps],
    [binproducts_ps]).

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.PERBinProducts,
    sections 1 to 5 ([partial_setoid_pr1_form],
    [partial_setoid_pr1_laws], [partial_setoid_pr1], the same for
    [pr2], [pair_partial_setoid_morphism_form],
    [pair_partial_setoid_morphism_laws],
    [pair_partial_setoid_morphism],
    [pair_partial_setoid_morphism_pr1],
    [pair_partial_setoid_morphism_pr2],
    [pair_partial_setoid_morphism_unique],
    [binproducts_partial_setoid]; the file names no author), into the
    Coq-HoTT foundation, over the first-order hyperdoctrines of
    [Logic/Hyperdoctrine], as [Logic/PartialSetoidTerminal] is. UniMath
    proves the laws in the internal language and each equation of
    morphisms as an equality of formulas in both directions; here the
    laws hold at every context, and each equation is one inclusion, a
    generating path of the quotient of morphisms. UniMath's uniqueness
    assumes [χ ; π₁ = φ] and [χ ; π₂ = ψ]; here it is the eta law
    [ps_pair_eta], from which the uniqueness follows by rewriting.
    Section 6 of the source, on the constant object functor, is not
    ported. [ex_intro_at], [ex_intro_along], [ps_pr1_at], [ps_pr2_at],
    [ps_pair_at], [ps_pair_mono] and [ps_hom_pair] are original.

    Contents:
    1. Existentials introduced at terms
    2. The first projection
    3. The second projection
    4. Pairing
    5. The pairing laws up to inclusion
    6. Binary products
    7. Examples

    Layer: Logic.
    Dependencies: PartialSetoidCategory, PartialSetoidCompose,
    PartialSetoidMorphism, PartialSetoid, HyperdoctrineSoundness,
    HyperdoctrineLaws, Hyperdoctrine, HeytingPreorder, ExtensionSquare,
    FinitePowers, Subobject; Categories Category, Terminal, BinProduct,
    Exponential; Hierarchy Operations, Notations, Orders; HoTT Basics,
    Types, Colimits.Quotient.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category Terminal BinProduct Exponential.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine
  HyperdoctrineLaws HyperdoctrineSoundness PartialSetoid PartialSetoidMorphism PartialSetoidCompose
  PartialSetoidCategory.

Local Open Scope hierarchy_scope.

Section Product.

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
  Local Notation prodps := (prod_partial_setoid tz PB D).

  Local Instance hd_heyting_fibre_psp (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  Local Definition pair_pr1_comp {A B B' E : C} (u : hom A B) (v : hom A B') (f : hom B E)
    : cat_comp (pair u v) (cat_comp pr1 f) = cat_comp u f
    := assoc _ _ _ @ ap (fun h => cat_comp h f) (pbpair_pr1 tz PB u v).

  Local Definition pair_pr2_comp {A B B' E : C} (u : hom A B) (v : hom A B') (f : hom B' E)
    : cat_comp (pair u v) (cat_comp pr2 f) = cat_comp v f
    := assoc _ _ _ @ ap (fun h => cat_comp h f) (pbpair_pr2 tz PB u v).

  (** * 1. Existentials introduced at terms *)

  (** [θ(s, t) ≤ s^*(∃y. θ(-, y))]. *)
  Lemma ex_intro_along {A' A B : C} (θ : P (prod A B)) (s : hom A' A) (t : hom A' B)
    : per_at θ s t ≤ rx s (ex θ).
  Proof.
    refine (le_trans (hd_rx_mono D _ (hd_ex_unit D θ)) _).
    exact (snd (hd_rx_path_comp D (pbpair_pr1 tz PB s t)^ _)).
  Qed.

  (** [f(u, t) ≤ ∃y. f(u, y)], over [A]. *)
  Lemma ex_intro_at {X Y A : C} (f : P (prod X Y)) (u : hom A X) (t : hom A Y)
    : per_at f u t ≤ ex (per_at f (cat_comp pr1 u) pr2).
  Proof.
    refine (le_trans _ (ex_intro tz PB D _ t)).
    exact (snd (along f (pair (cat_id A) t) (pair_pr1_comp _ _ _ @ id_left u)
                  (pbpair_pr2 tz PB _ _))).
  Qed.

  Section Projections.

    Context (X Y : PS).

    Local Notation ρ := (rel X).
    Local Notation σ := (rel Y).
    Local Notation hρ := (ps_isper tz PB X).
    Local Notation hσ := (ps_isper tz PB Y).
    Local Notation XY := (prodps X Y).
    Local Notation PP := (per_at_prod_per tz PB D ρ σ).

    (** * 2. The first projection *)

    (** UniMath's [partial_setoid_pr1_form]:
        [π₁((x, y), x') = (x ~ x') ⊓ (y ~ y)]. *)
    Definition ps_pr1_rel : P (prod (prod (ob X) (ob Y)) (ob X))
      := per_at ρ (cat_comp pr1 pr1) pr2 ⊓ per_at σ (cat_comp pr1 pr2) (cat_comp pr1 pr2).

    Lemma ps_pr1_at {A : C} (u : hom A (prod (ob X) (ob Y))) (x : hom A (ob X))
      : (per_at ps_pr1_rel u x
         ≤ per_at ρ (cat_comp u pr1) x ⊓ per_at σ (cat_comp u pr2) (cat_comp u pr2))
        * (per_at ρ (cat_comp u pr1) x ⊓ per_at σ (cat_comp u pr2) (cat_comp u pr2)
           ≤ per_at ps_pr1_rel u x).
    Proof.
      pose (t := pair u x).
      pose (e1 := pair_pr1_comp u x pr1).
      pose (e2 := pair_pr1_comp u x pr2).
      pose (e3 := pbpair_pr2 tz PB u x).
      split.
      - refine (le_trans (hd_rx_meet_le D t _ _) _).
        exact (hpo_meet_mono (fst (along ρ t e1 e3)) (fst (along σ t e2 e2))).
      - refine (le_trans _ (hd_rx_meet D t _ _)).
        exact (hpo_meet_mono (snd (along ρ t e1 e3)) (snd (along σ t e2 e2))).
    Qed.

    (** UniMath's [partial_setoid_pr1_laws], at every context. *)
    Theorem ispsm_pr1 : IsPsMorphism tz PB (ex0 := ex0) XY X ps_pr1_rel.
    Proof.
      apply (ispsm_of_at tz PB D).
      - intros A u x.
        refine (le_trans (fst (ps_pr1_at u x)) (le_trans _ (snd (PP u u)))).
        exact (hpo_meet_mono (per_refl_l tz PB D hρ _ _) (le_refl _)).
      - intros A u x.
        exact (le_trans (fst (ps_pr1_at u x)) (le_trans meet_l (per_refl_r tz PB D hρ _ _))).
      - intros A u1 u2 x1 x2.
        refine (le_trans _ (snd (ps_pr1_at u2 x2))).
        refine (le_trans (hpo_meet_mono (hpo_meet_mono (fst (PP u1 u2)) (le_refl _))
                            (fst (ps_pr1_at u1 x1))) _).
        apply hpo_meet_intro.
        + refine (le_trans _ (per_trans tz PB D hρ _ (cat_comp u1 pr1) _)).
          apply hpo_meet_intro.
          * exact (le_trans meet_l (le_trans meet_l (le_trans meet_l (per_sym tz PB D hρ _ _)))).
          * refine (le_trans _ (per_trans tz PB D hρ _ x1 _)).
            exact (hpo_meet_intro _ _ _ (le_trans meet_r meet_l) (le_trans meet_l meet_r)).
        + exact (le_trans meet_l (le_trans meet_l (le_trans meet_r (per_refl_r tz PB D hσ _ _)))).
      - intros A u x1 x2.
        refine (le_trans (hpo_meet_mono (fst (ps_pr1_at u x1)) (fst (ps_pr1_at u x2))) _).
        refine (le_trans _ (per_trans tz PB D hρ _ (cat_comp u pr1) _)).
        exact (hpo_meet_intro _ _ _ (le_trans meet_l (le_trans meet_l (per_sym tz PB D hρ _ _)))
                 (le_trans meet_r meet_l)).
      - intros A u.
        refine (le_trans (fst (PP u u)) (le_trans _ (ex_intro_at ps_pr1_rel u (cat_comp u pr1)))).
        exact (snd (ps_pr1_at u (cat_comp u pr1))).
    Qed.

    (** UniMath's [partial_setoid_pr1]. *)
    Definition ps_pr1 : PsMor XY X := Build_PsMorphism tz PB (ex0 := ex0) XY X ps_pr1_rel ispsm_pr1.

    (** * 3. The second projection *)

    (** UniMath's [partial_setoid_pr2_form]:
        [π₂((x, y), y') = (x ~ x) ⊓ (y ~ y')]. *)
    Definition ps_pr2_rel : P (prod (prod (ob X) (ob Y)) (ob Y))
      := per_at ρ (cat_comp pr1 pr1) (cat_comp pr1 pr1) ⊓ per_at σ (cat_comp pr1 pr2) pr2.

    Lemma ps_pr2_at {A : C} (u : hom A (prod (ob X) (ob Y))) (y : hom A (ob Y))
      : (per_at ps_pr2_rel u y
         ≤ per_at ρ (cat_comp u pr1) (cat_comp u pr1) ⊓ per_at σ (cat_comp u pr2) y)
        * (per_at ρ (cat_comp u pr1) (cat_comp u pr1) ⊓ per_at σ (cat_comp u pr2) y
           ≤ per_at ps_pr2_rel u y).
    Proof.
      pose (t := pair u y).
      pose (e1 := pair_pr1_comp u y pr1).
      pose (e2 := pair_pr1_comp u y pr2).
      pose (e3 := pbpair_pr2 tz PB u y).
      split.
      - refine (le_trans (hd_rx_meet_le D t _ _) _).
        exact (hpo_meet_mono (fst (along ρ t e1 e1)) (fst (along σ t e2 e3))).
      - refine (le_trans _ (hd_rx_meet D t _ _)).
        exact (hpo_meet_mono (snd (along ρ t e1 e1)) (snd (along σ t e2 e3))).
    Qed.

    (** UniMath's [partial_setoid_pr2_laws], at every context. *)
    Theorem ispsm_pr2 : IsPsMorphism tz PB (ex0 := ex0) XY Y ps_pr2_rel.
    Proof.
      apply (ispsm_of_at tz PB D).
      - intros A u y.
        refine (le_trans (fst (ps_pr2_at u y)) (le_trans _ (snd (PP u u)))).
        exact (hpo_meet_mono (le_refl _) (per_refl_l tz PB D hσ _ _)).
      - intros A u y.
        exact (le_trans (fst (ps_pr2_at u y)) (le_trans meet_r (per_refl_r tz PB D hσ _ _))).
      - intros A u1 u2 y1 y2.
        refine (le_trans _ (snd (ps_pr2_at u2 y2))).
        refine (le_trans (hpo_meet_mono (hpo_meet_mono (fst (PP u1 u2)) (le_refl _))
                            (fst (ps_pr2_at u1 y1))) _).
        apply hpo_meet_intro.
        + exact (le_trans meet_l (le_trans meet_l (le_trans meet_l (per_refl_r tz PB D hρ _ _)))).
        + refine (le_trans _ (per_trans tz PB D hσ _ (cat_comp u1 pr2) _)).
          apply hpo_meet_intro.
          * exact (le_trans meet_l (le_trans meet_l (le_trans meet_r (per_sym tz PB D hσ _ _)))).
          * refine (le_trans _ (per_trans tz PB D hσ _ y1 _)).
            exact (hpo_meet_intro _ _ _ (le_trans meet_r meet_r) (le_trans meet_l meet_r)).
      - intros A u y1 y2.
        refine (le_trans (hpo_meet_mono (fst (ps_pr2_at u y1)) (fst (ps_pr2_at u y2))) _).
        refine (le_trans _ (per_trans tz PB D hσ _ (cat_comp u pr2) _)).
        exact (hpo_meet_intro _ _ _ (le_trans meet_l (le_trans meet_r (per_sym tz PB D hσ _ _)))
                 (le_trans meet_r meet_r)).
      - intros A u.
        refine (le_trans (fst (PP u u)) (le_trans _ (ex_intro_at ps_pr2_rel u (cat_comp u pr2)))).
        exact (snd (ps_pr2_at u (cat_comp u pr2))).
    Qed.

    (** UniMath's [partial_setoid_pr2]. *)
    Definition ps_pr2 : PsMor XY Y := Build_PsMorphism tz PB (ex0 := ex0) XY Y ps_pr2_rel ispsm_pr2.

  End Projections.

  Section Pairing.

    Context {W X Y : PS} (φ : PsMor W X) (ψ : PsMor W Y).

    Local Notation ρ := (rel X).
    Local Notation σ := (rel Y).
    Local Notation f := (psm_rel tz PB φ).
    Local Notation g := (psm_rel tz PB ψ).
    Local Notation XY := (prodps X Y).
    Local Notation PP := (per_at_prod_per tz PB D ρ σ).
    Local Notation dom := (psm_dom_defined tz PB D).
    Local Notation cod := (psm_cod_defined tz PB D).
    Local Notation eqd := (psm_eq_defined tz PB D).
    Local Notation uni := (psm_unique_im tz PB D).
    Local Notation tot := (psm_hom_exists tz PB D).

    (** * 4. Pairing *)

    (** UniMath's [pair_partial_setoid_morphism_form]:
        [⟨φ, ψ⟩(w, (x, y)) = φ(w, x) ⊓ ψ(w, y)]. *)
    Definition ps_pair_rel : P (prod (ob W) (prod (ob X) (ob Y)))
      := per_at f pr1 (cat_comp pr2 pr1) ⊓ per_at g pr1 (cat_comp pr2 pr2).

    Lemma ps_pair_at {A : C} (w : hom A (ob W)) (u : hom A (prod (ob X) (ob Y)))
      : (per_at ps_pair_rel w u ≤ per_at f w (cat_comp u pr1) ⊓ per_at g w (cat_comp u pr2))
        * (per_at f w (cat_comp u pr1) ⊓ per_at g w (cat_comp u pr2) ≤ per_at ps_pair_rel w u).
    Proof.
      pose (t := pair w u).
      pose (e1 := pbpair_pr1 tz PB w u).
      pose (e2 := pair_pr2_comp w u pr1).
      pose (e3 := pair_pr2_comp w u pr2).
      split.
      - refine (le_trans (hd_rx_meet_le D t _ _) _).
        exact (hpo_meet_mono (fst (along f t e1 e2)) (fst (along g t e1 e3))).
      - refine (le_trans _ (hd_rx_meet D t _ _)).
        exact (hpo_meet_mono (snd (along f t e1 e2)) (snd (along g t e1 e3))).
    Qed.

    (** UniMath's [pair_partial_setoid_morphism_laws], at every
        context. *)
    Theorem ispsm_pair : IsPsMorphism tz PB (ex0 := ex0) W XY ps_pair_rel.
    Proof.
      apply (ispsm_of_at tz PB D).
      - intros A w u.
        exact (le_trans (fst (ps_pair_at w u)) (le_trans meet_l (dom φ _ _))).
      - intros A w u.
        refine (le_trans (fst (ps_pair_at w u)) (le_trans _ (snd (PP u u)))).
        exact (hpo_meet_mono (cod φ _ _) (cod ψ _ _)).
      - intros A w1 w2 u1 u2.
        refine (le_trans _ (snd (ps_pair_at w2 u2))).
        refine (le_trans (hpo_meet_mono (hpo_meet_mono (le_refl _) (fst (PP u1 u2)))
                            (fst (ps_pair_at w1 u1))) _).
        apply hpo_meet_intro.
        + refine (le_trans _ (eqd φ w1 w2 _ _)).
          apply hpo_meet_intro; [apply hpo_meet_intro |].
          * exact (le_trans meet_l meet_l).
          * exact (le_trans meet_l (le_trans meet_r meet_l)).
          * exact (le_trans meet_r meet_l).
        + refine (le_trans _ (eqd ψ w1 w2 _ _)).
          apply hpo_meet_intro; [apply hpo_meet_intro |].
          * exact (le_trans meet_l meet_l).
          * exact (le_trans meet_l (le_trans meet_r meet_r)).
          * exact (le_trans meet_r meet_r).
      - intros A w u1 u2.
        refine (le_trans (hpo_meet_mono (fst (ps_pair_at w u1)) (fst (ps_pair_at w u2))) _).
        refine (le_trans _ (snd (PP u1 u2))).
        exact (hpo_meet_intro _ _ _
                 (le_trans (hpo_meet_mono meet_l meet_l) (uni φ _ _ _))
                 (le_trans (hpo_meet_mono meet_r meet_r) (uni ψ _ _ _))).
      - intros A w.
        refine (le_trans (tot φ w) (snd (hd_ex_adj D _ _) _)).
        refine (le_trans (hpo_meet_intro _ _ _ (le_refl _) (dom φ _ pr2)) _).
        refine (le_trans (hpo_meet_mono (le_refl _) (tot ψ _)) _).
        refine (le_trans (hd_ex_frobenius D _ _) (snd (hd_ex_adj D _ _) _)).
        refine (le_trans _ (fst (hd_rx_path_comp D idpath _))).
        refine (le_trans _ (ex_intro_along _ (cat_comp pr1 pr1) (pair (cat_comp pr1 pr2) pr2))).
        refine (le_trans _ (snd (along ps_pair_rel _ (pair_pr1_comp _ _ _) (pbpair_pr2 tz PB _ _)))).
        refine (le_trans _ (snd (ps_pair_at _ _))).
        apply hpo_meet_mono.
        + refine (le_trans (fst (along f pr1 idpath idpath)) _).
          exact (per_at_path tz PB D f (assoc _ _ _) (pbpair_pr1 tz PB _ _)^).
        + exact (per_at_path tz PB D g (assoc _ _ _) (pbpair_pr2 tz PB _ _)^).
    Qed.

    (** UniMath's [pair_partial_setoid_morphism]. *)
    Definition ps_pair : PsMor W XY := Build_PsMorphism tz PB (ex0 := ex0) W XY ps_pair_rel ispsm_pair.

    (** * 5. The pairing laws up to inclusion *)

    (** UniMath's [pair_partial_setoid_morphism_pr1], one way: from
        [φ(w, x) ⊓ ψ(w, y)] and [x ~ x'] follows [φ(w, x')]. *)
    Theorem ps_pair_pr1 : comp_rel ps_pair_rel (ps_pr1_rel X Y) ≤ f.
    Proof.
      apply (rel_le_of_at tz PB D).
      apply (ps_comp_elim' tz PB D).
      refine (le_trans _ (snd (along f pr1 idpath idpath))).
      refine (le_trans (hpo_meet_mono (fst (ps_pair_at _ _)) (fst (ps_pr1_at X Y _ _))) _).
      refine (le_trans _ (eqd φ _ _ _ _)).
      apply hpo_meet_intro; [apply hpo_meet_intro |].
      - exact (le_trans meet_l (le_trans meet_l (dom φ _ _))).
      - exact (le_trans meet_r meet_l).
      - exact (le_trans meet_l meet_l).
    Qed.

    (** UniMath's [pair_partial_setoid_morphism_pr2], one way. *)
    Theorem ps_pair_pr2 : comp_rel ps_pair_rel (ps_pr2_rel X Y) ≤ g.
    Proof.
      apply (rel_le_of_at tz PB D).
      apply (ps_comp_elim' tz PB D).
      refine (le_trans _ (snd (along g pr1 idpath idpath))).
      refine (le_trans (hpo_meet_mono (fst (ps_pair_at _ _)) (fst (ps_pr2_at X Y _ _))) _).
      refine (le_trans _ (eqd ψ _ _ _ _)).
      apply hpo_meet_intro; [apply hpo_meet_intro |].
      - exact (le_trans meet_l (le_trans meet_r (dom ψ _ _))).
      - exact (le_trans meet_r meet_r).
      - exact (le_trans meet_l meet_r).
    Qed.

  End Pairing.

  (** UniMath's [pair_partial_setoid_morphism_unique], as an eta law:
      [χ(w, p)] gives [(χ ; π₁)(w, p₁)] and [(χ ; π₂)(w, p₂)], through
      [p] itself, which is defined. *)
  Theorem ps_pair_eta {W X Y : PS} (χ : PsMor W (prodps X Y))
    : psm_rel tz PB χ
      ≤ ps_pair_rel (ps_comp tz PB D χ (ps_pr1 X Y)) (ps_comp tz PB D χ (ps_pr2 X Y)).
  Proof.
    apply (rel_le_of_at tz PB D).
    refine (le_trans _ (snd (ps_pair_at _ _ _ _))).
    pose (h := le_trans (psm_cod_defined tz PB D χ pr1 pr2)
                 (fst (per_at_prod_per tz PB D (rel X) (rel Y) pr2 pr2))).
    apply hpo_meet_intro.
    - refine (le_trans _ (ps_comp_intro tz PB D _ _ pr1 pr2 _)).
      exact (hpo_meet_intro _ _ _ (le_refl _) (le_trans h (snd (ps_pr1_at X Y _ _)))).
    - refine (le_trans _ (ps_comp_intro tz PB D _ _ pr1 pr2 _)).
      exact (hpo_meet_intro _ _ _ (le_refl _) (le_trans h (snd (ps_pr2_at X Y _ _)))).
  Qed.

  (** * 6. Binary products *)

  Lemma ps_pair_mono {W X Y : PS} {φ φ' : PsMor W X} {ψ ψ' : PsMor W Y}
    : psm_rel tz PB φ ≤ psm_rel tz PB φ' -> psm_rel tz PB ψ ≤ psm_rel tz PB ψ'
      -> ps_pair_rel φ ψ ≤ ps_pair_rel φ' ψ'.
  Proof.
    intros p q. exact (hpo_meet_mono (hd_rx_mono D _ p) (hd_rx_mono D _ q)).
  Qed.

  Local Notation PSC := (partial_setoid_precategory tz PB D).
  Local Notation cls := (ps_class tz PB).
  Local Notation pcomp f g := (@cat_comp PSC _ _ _ _ _ f g).

  (** Pairing of classes, well defined by [ps_pair_mono]. *)
  Definition ps_hom_pair {W X Y : PS}
    : ps_hom tz PB W X -> ps_hom tz PB W Y -> ps_hom tz PB W (prodps X Y)
    := quotient_rec2 (psm_incl tz PB W X) (psm_incl tz PB W Y) _
         (fun φ ψ => cls (ps_pair φ ψ))
         (fun φ φ' ψ p => ps_class_path tz PB (φ := ps_pair φ ψ) (ψ := ps_pair φ' ψ)
                            (ps_pair_mono p (le_refl _)))
         (fun φ ψ ψ' q => ps_class_path tz PB (φ := ps_pair φ ψ) (ψ := ps_pair φ ψ')
                            (ps_pair_mono (le_refl _) q)).

  Section Classes.

    Context {W X Y : PS}.

    Local Notation p1 := (cls (ps_pr1 X Y)).
    Local Notation p2 := (cls (ps_pr2 X Y)).

    Lemma ps_hom_pair_pr1 (f : ps_hom tz PB W X) (g : ps_hom tz PB W Y)
      : pcomp (ps_hom_pair f g) p1 = f.
    Proof.
      revert f. srapply Quotient_ind_hprop. intro φ.
      revert g. srapply Quotient_ind_hprop. intro ψ.
      exact (ps_class_path tz PB (φ := ps_comp tz PB D (ps_pair φ ψ) (ps_pr1 X Y)) (ψ := φ)
               (ps_pair_pr1 φ ψ)).
    Qed.

    Lemma ps_hom_pair_pr2 (f : ps_hom tz PB W X) (g : ps_hom tz PB W Y)
      : pcomp (ps_hom_pair f g) p2 = g.
    Proof.
      revert f. srapply Quotient_ind_hprop. intro φ.
      revert g. srapply Quotient_ind_hprop. intro ψ.
      exact (ps_class_path tz PB (φ := ps_comp tz PB D (ps_pair φ ψ) (ps_pr2 X Y)) (ψ := ψ)
               (ps_pair_pr2 φ ψ)).
    Qed.

    Lemma ps_hom_pair_eta (h : ps_hom tz PB W (prodps X Y))
      : h = ps_hom_pair (pcomp h p1) (pcomp h p2).
    Proof.
      revert h. srapply Quotient_ind_hprop. intro χ.
      exact (ps_class_path tz PB (φ := χ)
               (ψ := ps_pair (ps_comp tz PB D χ (ps_pr1 X Y)) (ps_comp tz PB D χ (ps_pr2 X Y)))
               (ps_pair_eta χ)).
    Qed.

  End Classes.

  (** UniMath's [binproducts_partial_setoid]: the classes of the
      projections make [prod_partial_setoid X Y] a binary product. *)
  Theorem isbinproduct_ps (X Y : PS)
    : IsBinProduct (C := PSC) (p := prodps X Y) (cls (ps_pr1 X Y)) (cls (ps_pr2 X Y)).
  Proof.
    intros W f g.
    snapply Build_Contr.
    - exact (ps_hom_pair f g; (ps_hom_pair_pr1 f g, ps_hom_pair_pr2 f g)).
    - intros [h [p q]].
      apply path_sigma_hprop.
      exact ((ap011 ps_hom_pair p q)^ @ (ps_hom_pair_eta h)^).
  Qed.

  Definition binproducts_ps : BinProducts PSC
    := fun X Y => Build_BinProduct PSC X Y (prodps X Y) (cls (ps_pr1 X Y)) (cls (ps_pr2 X Y))
                    (isbinproduct_ps X Y).

End Product.

(** * 7. Examples *)

Section Examples.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (W X Y : C).

  Local Notation D := (const_hyperdoctrine_bool (pbprod_binproduct tz PB)).
  Local Notation E := (eq_partial_setoid tz PB D).
  Local Notation t := (const_true_psmorphism tz PB).

  (** In the constant hyperdoctrine of the booleans, equality is
      [true], so each projection out of a product of equalities is
      [true ⊓ true], which computes to [true]. *)
  Example const_ps_pr1_rel : psm_rel tz PB (ps_pr1 tz PB D (E X) (E Y)) = true := idpath.

  Example const_ps_pr2_rel : psm_rel tz PB (ps_pr2 tz PB D (E X) (E Y)) = true := idpath.

  (** The pairing of two [true] morphisms is [true ⊓ true]. *)
  Example const_ps_pair_rel : psm_rel tz PB (ps_pair tz PB D (t W X) (t W Y)) = true := idpath.

  (** Pairing of classes is the class of the pairing. *)
  Example ps_hom_pair_class
    : ps_hom_pair tz PB D (ps_class tz PB (t W X)) (ps_class tz PB (t W Y))
      = ps_class tz PB (ps_pair tz PB D (t W X) (t W Y))
    := idpath.

End Examples.
