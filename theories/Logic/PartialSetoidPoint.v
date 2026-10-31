(** Points of partial setoids, and what monomorphisms into a constant
    partial setoid identify, in a first-order hyperdoctrine. A term
    [t : Γ -> X] into a partial setoid [X], defined under a formula
    [Δ] on [Γ], is the morphism [Δ(γ) ⊓ x ~ t(γ)] from the partial
    setoid of [Δ] to [X] ([ps_point]). Two points [x1], [x2] that a
    monomorphism [f] sends to one [y] agree under [Δ]
    ([ps_mono_eq]): their composites with [f] are included in each
    other ([ps_point_comp_le]), so the points are equal. The functor
    from formulas to monomorphisms into constant partial setoids is
    full and faithful ([ps_formula_ff]): a commuting triangle over the
    constant morphism [s] from the partial setoid of [Δ] to that of
    [φ] exists, and is then unique ([ps_formula_mor_unique]), exactly
    when [Δ ≤ s^* φ] does. The inclusion read off such a triangle
    ([ps_formula_entail_of_le]) needs no [Univalence].

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.PERMonomorphisms,
    sections 3, 4 and 6 and the section [MonicLemma] of section 5
    ([partial_setoids_disp_functor_data],
    [partial_setoids_disp_functor_ff],
    [point_partial_setoid_morphism_laws],
    [point_partial_setoid_morphism], [partial_setoid_mono_eq_lem],
    [partial_setoid_mono_eq]; the file names no author), into the
    Coq-HoTT foundation, over the first-order hyperdoctrines of
    [Logic/Hyperdoctrine], as [Logic/PartialSetoidFormula] is. Quince
    has no displayed functors: UniMath's displayed functor into the
    monomorphisms over [constant_functor] is the pair of
    [Logic/PartialSetoidFormula]'s [ps_formula] and [ps_entail_mor],
    and its full faithfulness is stated on hom-sets of
    [partial_setoid_precategory], as an equivalence between the
    entailment, truncated, and the type of commuting triangles. The
    fibres' order is not assumed propositional, so an entailment read
    off an equation of classes is [merely] one; reading it needs
    [Univalence], as in [Logic/PartialSetoidEqualizer]. UniMath's
    [partial_setoid_mono_eq] is for any monomorphism of partial setoids,
    and so is [ps_mono_eq].

    Contents:
    1. Points
    2. Terms identified by a monomorphism
    3. The functor from formulas is full and faithful
    4. Examples

    Layer: Logic.
    Dependencies: PartialSetoidFormula, PartialSetoidConstant,
    PartialSetoidEqualizer, PartialSetoidProduct, PartialSetoidCategory,
    PartialSetoidCompose, PartialSetoidMorphism, PartialSetoid,
    HyperdoctrineSoundness, HyperdoctrineLaws, Hyperdoctrine,
    HeytingPreorder, ExtensionSquare, FinitePowers, Subobject;
    Categories Category, MonicEpi, Terminal, BinProduct; Hierarchy
    Operations, Notations, Orders; HoTT Basics, Types, Truncations.Core,
    Colimits.Quotient.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category MonicEpi Terminal BinProduct.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine
  HyperdoctrineLaws HyperdoctrineSoundness PartialSetoid PartialSetoidMorphism PartialSetoidCompose
  PartialSetoidCategory PartialSetoidProduct PartialSetoidEqualizer PartialSetoidConstant
  PartialSetoidFormula.

Local Open Scope hierarchy_scope.

Section Point.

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
  Local Notation F := (ps_formula tz PB D).
  Local Notation incl := (ps_formula_incl tz PB D).

  Local Instance hd_heyting_fibre_psp (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  (** The relation of the partial setoid of a formula, at generalized
      elements: [u = v ⊓ Δ(u)]. *)
  Lemma ps_formula_at {Γ A : C} (Δ : P Γ) (u v : hom A Γ)
    : (per_at (rel (F Δ)) u v ≤ eqm u v ⊓ rx u Δ) * (eqm u v ⊓ rx u Δ ≤ per_at (rel (F Δ)) u v).
  Proof.
    pose (R := ps_restrict_at tz PB D (E Γ) Δ u v).
    pose (Q := per_at_eq_per tz PB D u v).
    split.
    - exact (le_trans (fst R) (hpo_meet_mono (fst Q) (le_refl _))).
    - exact (le_trans (hpo_meet_mono (snd Q) (le_refl _)) (snd R)).
  Qed.

  (** A relation passes along an equality in its second place. *)
  Local Lemma per_at_eqm_r {X Y A : C} (ρ : P (prod X Y)) (a : hom A X) (b b' : hom A Y)
    : eqm b b' ⊓ per_at ρ a b ≤ per_at ρ a b'.
  Proof.
    refine (le_trans (hpo_meet_mono (le_trans (hpo_meet_intro _ _ _
                                                 (le_trans (hpo_top _) (hd_eqm_refl tz PB D a))
                                                 (le_refl _))
                                       (hd_eqm_pair tz PB D a a b b')) (le_refl _)) _).
    exact (hd_eqm_subst tz PB D ρ _ _).
  Qed.

  (** * 1. Points *)

  Section Points.

    Context {Γ : C} (Δ : P Γ) (X : PS) (t : hom Γ (ob X)) (p : Δ ≤ per_at (rel X) t t).

    Local Notation ρ := (rel X).
    Local Notation hρ := (ps_isper tz PB X).

    (** UniMath's [ζ] in the section [MonicLemma]:
        [Δ(γ) ⊓ x ~ t(γ)]. *)
    Definition ps_point_rel : P (prod Γ (ob X)) := rx pr1 Δ ⊓ per_at ρ pr2 (cat_comp pr1 t).

    Lemma ps_point_at {A : C} (u : hom A Γ) (v : hom A (ob X))
      : (per_at ps_point_rel u v ≤ rx u Δ ⊓ per_at ρ v (cat_comp u t))
        * (rx u Δ ⊓ per_at ρ v (cat_comp u t) ≤ per_at ps_point_rel u v).
    Proof.
      pose (e1 := pbpair_pr1 tz PB u v).
      pose (e2 := pbpair_pr2 tz PB u v).
      pose (e3 := assoc _ _ _ @ ap (fun h => cat_comp h t) e1).
      split.
      - refine (le_trans (hd_rx_meet_le D _ _ _) _).
        exact (hpo_meet_mono (snd (hd_rx_path_comp D e1^ _)) (fst (along ρ _ e2 e3))).
      - refine (le_trans _ (hd_rx_meet D _ _ _)).
        exact (hpo_meet_mono (fst (hd_rx_path_comp D e1^ _)) (snd (along ρ _ e2 e3))).
    Qed.

    (** [Δ(u) ≤ t(u) ~ t(u)]. *)
    Local Lemma point_defined {A : C} (u : hom A Γ) : rx u Δ ≤ per_at ρ (cat_comp u t) (cat_comp u t).
    Proof. exact (le_trans (hd_rx_mono D u p) (fst (per_at_rx tz PB D ρ u t t))). Qed.

    (** UniMath's [point_partial_setoid_morphism_laws], at every
        context. *)
    Theorem ispsm_point : IsPsMorphism tz PB (ex0 := ex0) (F Δ) X ps_point_rel.
    Proof.
      apply (ispsm_of_at tz PB D).
      - intros A u v.
        refine (le_trans (fst (ps_point_at u v)) (le_trans _ (snd (ps_formula_at Δ u u)))).
        exact (hpo_meet_intro _ _ _ (le_trans (hpo_top _) (hd_eqm_refl tz PB D u)) meet_l).
      - intros A u v.
        exact (le_trans (fst (ps_point_at u v)) (le_trans meet_r (per_refl_l tz PB D hρ _ _))).
      - intros A u1 u2 v1 v2.
        refine (le_trans (hpo_meet_mono (hpo_meet_mono (fst (ps_formula_at Δ u1 u2)) (le_refl _))
                            (fst (ps_point_at u1 v1))) _).
        refine (le_trans _ (snd (ps_point_at u2 v2))).
        apply hpo_meet_intro.
        + refine (le_trans _ (ps_formula_respects tz PB D Δ _ u1 u2)).
          refine (hpo_meet_intro _ _ _ (le_trans meet_l (le_trans meet_l (le_trans meet_l
                                          (snd (per_at_eq_per tz PB D u1 u2))))) _).
          exact (le_trans meet_r meet_l).
        + refine (le_trans _ (per_trans tz PB D hρ _ v1 _)).
          apply hpo_meet_intro.
          * exact (le_trans meet_l (le_trans meet_r (per_sym tz PB D hρ _ _))).
          * refine (le_trans _ (per_at_eqm_r ρ v1 (cat_comp u1 t) (cat_comp u2 t))).
            apply hpo_meet_intro.
            -- exact (le_trans meet_l (le_trans meet_l (le_trans meet_l (hd_eqm_comp tz PB D t _ _)))).
            -- exact (le_trans meet_r meet_r).
      - intros A u v1 v2.
        refine (le_trans (hpo_meet_mono (fst (ps_point_at u v1)) (fst (ps_point_at u v2))) _).
        refine (le_trans _ (per_trans tz PB D hρ _ (cat_comp u t) _)).
        exact (hpo_meet_intro _ _ _ (le_trans meet_l meet_r)
                 (le_trans meet_r (le_trans meet_r (per_sym tz PB D hρ _ _)))).
      - intros A u.
        refine (le_trans _ (ex_intro_at tz PB D _ u (cat_comp u t))).
        refine (le_trans (fst (ps_formula_at Δ u u)) (le_trans _ (snd (ps_point_at u _)))).
        exact (hpo_meet_intro _ _ _ meet_r (le_trans meet_r (point_defined u))).
    Qed.

    (** UniMath's [point_partial_setoid_morphism]. *)
    Definition ps_point : PsMor (F Δ) X
      := Build_PsMorphism tz PB (ex0 := ex0) (F Δ) X ps_point_rel ispsm_point.

  End Points.

  (** * 2. Terms identified by a monomorphism *)

  Section MonoEq.

    Context {Γ : C} (Δ : P Γ) {X Y : PS} (f : PsMor X Y) (x1 x2 : hom Γ (ob X))
      (y : hom Γ (ob Y)) (p1 : Δ ≤ per_at (psm_rel tz PB f) x1 y)
      (p2 : Δ ≤ per_at (psm_rel tz PB f) x2 y).

    Local Notation ρ := (rel X).
    Local Notation φ := (psm_rel tz PB f).

    (** A point sent by [f] somewhere is defined. *)
    Local Lemma mono_defined {x : hom Γ (ob X)} (p : Δ ≤ per_at φ x y) : Δ ≤ per_at ρ x x.
    Proof. exact (le_trans p (psm_dom_defined tz PB D f x y)). Qed.

    (** UniMath's [partial_setoid_mono_eq_lem]: the point [x1]
        followed by [f] is included in the point [x2] followed by [f].
        If [x ~ x1(γ)] and [f(x, w)], then [f(x1(γ), w)], so [w ~ y(γ)]
        and [f(x2(γ), w)]. *)
    Lemma ps_point_comp_le
      : comp_rel (ps_point_rel Δ X x1) φ ≤ comp_rel (ps_point_rel Δ X x2) φ.
    Proof.
      apply (rel_le_of_at tz PB D).
      apply (ps_comp_elim' tz PB D).
      pose (g := cat_comp pr1 pr1 : hom (prod (prod Γ (ob Y)) (ob X)) Γ).
      pose (w := cat_comp pr1 pr2 : hom (prod (prod Γ (ob Y)) (ob X)) (ob Y)).
      refine (le_trans _ (snd (per_at_rx tz PB D _ pr1 pr1 pr2))).
      refine (le_trans _ (ps_comp_intro tz PB D _ _ g (cat_comp g x2) w)).
      set (h := per_at (ps_point_rel Δ X x1) g pr2 ⊓ per_at φ pr2 w).
      assert (hΔ : h ≤ rx g Δ)
        by exact (le_trans meet_l (le_trans (fst (ps_point_at Δ X x1 g pr2)) meet_l)).
      assert (hx : h ≤ per_at ρ pr2 (cat_comp g x1))
        by exact (le_trans meet_l (le_trans (fst (ps_point_at Δ X x1 g pr2)) meet_r)).
      assert (hp1 : h ≤ per_at φ (cat_comp g x1) (cat_comp g y))
        by exact (le_trans hΔ (le_trans (hd_rx_mono D g p1) (fst (per_at_rx tz PB D φ g x1 y)))).
      assert (hp2 : h ≤ per_at φ (cat_comp g x2) (cat_comp g y))
        by exact (le_trans hΔ (le_trans (hd_rx_mono D g p2) (fst (per_at_rx tz PB D φ g x2 y)))).
      assert (hw : h ≤ per_at (rel Y) w w)
        by exact (le_trans meet_r (psm_cod_defined tz PB D f _ w)).
      assert (hφ1 : h ≤ per_at φ (cat_comp g x1) w)
        by exact (le_trans (hpo_meet_intro _ _ _ (hpo_meet_intro _ _ _ hx hw) meet_r)
                    (psm_eq_defined tz PB D f _ _ _ _)).
      assert (hyw : h ≤ per_at (rel Y) (cat_comp g y) w)
        by exact (le_trans (hpo_meet_intro _ _ _ hp1 hφ1) (psm_unique_im tz PB D f _ _ _)).
      assert (hx2 : h ≤ per_at ρ (cat_comp g x2) (cat_comp g x2))
        by exact (le_trans hp2 (psm_dom_defined tz PB D f _ _)).
      apply hpo_meet_intro.
      - exact (le_trans (hpo_meet_intro _ _ _ hΔ hx2) (snd (ps_point_at Δ X x2 g _))).
      - exact (le_trans (hpo_meet_intro _ _ _ (hpo_meet_intro _ _ _ hx2 hyw) hp2)
                 (psm_eq_defined tz PB D f _ _ _ _)).
    Qed.

    (** UniMath's [partial_setoid_mono_eq]: two terms a monomorphism
        sends to one term agree. The points are equal as classes, and
        reading an inclusion off that equation needs [Univalence]. *)
    Theorem ps_mono_eq `{Univalence} (hf : IsMonic (C := PSC) (cls f))
      : merely (Δ ≤ per_at ρ x1 x2).
    Proof.
      pose (q1 := ps_point Δ X x1 (mono_defined p1)).
      pose (q2 := ps_point Δ X x2 (mono_defined p2)).
      assert (e : cls q1 = cls q2).
      { apply hf.
        exact (ps_class_path tz PB (φ := ps_comp tz PB D q1 f) (ψ := ps_comp tz PB D q2 f)
                 ps_point_comp_le). }
      pose proof (ps_class_path_le tz PB D e) as r.
      strip_truncations. apply tr.
      refine (le_trans _ (le_trans (hd_rx_mono D (pair (cat_id Γ) x1) r) _)).
      - refine (le_trans _ (snd (ps_point_at Δ X x1 (cat_id Γ) x1))).
        refine (hpo_meet_intro _ _ _ (ipo_le_id (hd_indexed D) Δ) _).
        exact (le_trans (mono_defined p1) (per_at_path tz PB D ρ idpath (id_left x1)^)).
      - refine (le_trans (fst (ps_point_at Δ X x2 (cat_id Γ) x1)) _).
        exact (le_trans meet_r (per_at_path tz PB D ρ idpath (id_left x2))).
    Qed.

  End MonoEq.

  (** * 3. The functor from formulas is full and faithful *)

  Section FullyFaithful.

    Context {Γ1 Γ2 : C} (Δ : P Γ1) (φ : P Γ2) (s : hom Γ1 Γ2).

    Local Notation T := (ps_comp tz PB D (incl Δ) (ps_term tz PB D s)).

    (** The inclusion of the partial setoid of [Δ] followed by the
        constant morphism [s] is included in [m] followed by the
        inclusion of the partial setoid of [φ]: then [Δ ≤ s^* φ]. At
        [γ] the first is [Δ(γ)] at [s(γ)], so the second gives an [a]
        with [a = s(γ) ⊓ φ(a)]. The faithful half of UniMath's
        [partial_setoids_disp_functor_ff], up to inclusion. *)
    Theorem ps_formula_entail_of_le (m : PsMor (F Δ) (F φ))
      (h : psm_rel tz PB T ≤ psm_rel tz PB (ps_comp tz PB D m (incl φ)))
      : Δ ≤ rx s φ.
    Proof.
      refine (le_trans _ (le_trans (hd_rx_mono D (pair (cat_id Γ1) s) h) _)).
      - refine (le_trans _ (ps_comp_intro tz PB D _ _ (cat_id Γ1) (cat_id Γ1) s)).
        apply hpo_meet_intro.
        + refine (le_trans _ (snd (ps_formula_at Δ _ _))).
          exact (hpo_meet_intro _ _ _ (le_trans (hpo_top _) (hd_eqm_refl tz PB D _))
                   (ipo_le_id (hd_indexed D) Δ)).
        + refine (le_trans (le_trans (hpo_top _) (hd_eqm_refl tz PB D s)) _).
          refine (le_trans _ (snd (ps_term_at tz PB D s (cat_id Γ1) s))).
          exact (transport (fun k => eqm s s ≤ eqm k s) (id_left s)^ (le_refl _)).
      - apply (ps_comp_elim' tz PB D).
        refine (le_trans meet_r (le_trans (fst (ps_formula_at φ _ _)) _)).
        refine (le_trans (hd_eqm_subst tz PB D φ _ _) _).
        exact (fst (hd_rx_path_comp D idpath φ)).
    Qed.

    (** Morphisms from the partial setoid of [Δ] to that of [φ] over
        the constant morphism [s]. *)
    Definition PsFormulaOver : Type
      := {m : ps_hom tz PB (ex0 := ex0) (F Δ) (F φ) & ps_hom_comp tz PB D m (cls (incl φ)) = cls T}.

    (** There is at most one, as the inclusion is monic. *)
    Theorem ps_formula_mor_unique `{Univalence} (m m' : PsFormulaOver) : m = m'.
    Proof.
      apply path_sigma_hprop.
      apply (ismonic_ps_formula_incl tz PB D φ).
      exact (m.2 @ m'.2^).
    Qed.

    Local Instance ishprop_psformulaover `{Univalence} : IsHProp PsFormulaOver
      := hprop_allpath _ ps_formula_mor_unique.

    (** UniMath's [partial_setoids_disp_functor_ff]: the entailment,
        truncated, is equivalent to the morphisms over [s]. The
        forward map is [Logic/PartialSetoidFormula]'s
        [ps_entail_mor]. *)
    Theorem ps_formula_ff `{Univalence} : merely (Δ ≤ rx s φ) <~> PsFormulaOver.
    Proof.
      apply equiv_iff_hprop.
      - intro q. strip_truncations.
        exact (cls (ps_entail_mor tz PB D q); ps_entail_comm tz PB D q).
      - intros [m e]. revert m e. srapply Quotient_ind_hprop. intros m e.
        pose proof (ps_class_path_le tz PB D e^) as h.
        strip_truncations.
        exact (tr (ps_formula_entail_of_le m h)).
    Qed.

  End FullyFaithful.

End Point.

(** * 4. Examples *)

Section Examples.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (A B : C).

  Local Notation D := (const_hyperdoctrine_bool (pbprod_binproduct tz PB)).
  Local Notation E := (eq_partial_setoid tz PB D).

  (** In the constant hyperdoctrine of the booleans, equality is
      [true], so the point of any [t] under [true] into the constant
      partial setoid on [B] relates everything, and under [false]
      nothing. *)
  Example const_ps_point_rel_true (t : hom A B) : ps_point_rel tz PB true (E B) t = true
    := idpath.

  Example const_ps_point_rel_false (t : hom A B) : ps_point_rel tz PB false (E B) t = false
    := idpath.

  (** The point itself has that graph. *)
  Example const_ps_point_mor_rel (t : hom A B) (p : true ≤ const_rx (pbpair tz PB t t) true)
    : psm_rel tz PB (ex0 := @const_quant C Bool) (ps_point tz PB D true (E B) t p) = true
    := idpath.

End Examples.
