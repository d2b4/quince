(** The subobject classifier of partial setoids, in a first-order
    hyperdoctrine with a generic predicate [σ]. A morphism [χ' : Y → Ω]
    whose square with a monomorphism [m : X → Y] and truth is a
    pullback is the characteristic map of [m] ([ps_char_unique]), so
    [Ω] with truth is a subobject classifier of the category of partial
    setoids ([ps_classifier], [ps_subobject_classifier]). The key step
    ([ps_char_unique_im]) tests the pullback with the partial setoid of
    the formula [χ'(y, ω) ⊓ σ(ω)] and its point [y] into [Y]: the gap
    map gives an [x] with [m(x, y)].

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.PERSubobjectClassifier,
    sections 4.3 and 5
    ([subobject_classifier_partial_setoid_map_unique_lem],
    [subobject_classifier_partial_setoid_map_unique],
    [subobject_classifier_partial_setoid]; the file names no author),
    into the Coq-HoTT foundation, over the first-order hyperdoctrines
    of [Logic/Hyperdoctrine], as [Logic/PartialSetoidCharPullback] is.
    UniMath proves the equation of morphisms both ways; here one
    inclusion, [χ' ≤ χ], gives the equation of classes
    ([ps_class_path]). The point is UniMath's
    [point_partial_setoid_morphism] ([ps_point] of
    [Logic/PartialSetoidPoint]); reading inclusions off equations of
    classes ([ps_class_path_le]) takes [Univalence] and propositional
    entailment, as [Logic/PartialSetoidCharPullback] does. The
    classifier is [IsSubobjectClassifier] of [Logic/SubobjectClassifier].

    Contents:
    1. The characteristic map is unique
    2. The subobject classifier
    3. Examples

    Layer: Logic.
    Dependencies: PartialSetoidCharPullback, PartialSetoidCharacteristic,
    PartialSetoidOmega, PartialSetoidFormula, PartialSetoidPoint,
    PartialSetoidEqualizer, PartialSetoidCategory, PartialSetoidTerminal,
    PartialSetoidCompose, PartialSetoidMorphism, PartialSetoidProduct,
    PartialSetoid, SubobjectClassifier, GenericPredicate,
    HyperdoctrineIff, Tripos, HyperdoctrineLaws, Hyperdoctrine,
    HeytingPreorder, ExtensionSquare, FinitePowers, Subobject;
    Categories Category, MonicEpi, Terminal, BinProduct, Equalizer; Hierarchy
    Operations, Heyting, Notations, Orders; HoTT Basics, Types,
    Truncations.Core, Colimits.Quotient.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders Heyting.
From Quince.Categories Require Import Category MonicEpi Terminal BinProduct Equalizer.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine
  HyperdoctrineLaws Tripos HyperdoctrineIff GenericPredicate PartialSetoid PartialSetoidMorphism PartialSetoidCompose
  PartialSetoidProduct PartialSetoidTerminal PartialSetoidCategory PartialSetoidPoint PartialSetoidEqualizer
  PartialSetoidOmega PartialSetoidCharacteristic
  PartialSetoidFormula PartialSetoidCharPullback SubobjectClassifier.

Local Open Scope hierarchy_scope.

Section Classifier.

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
  Local Notation RX := (per_at_rx tz PB D).
  Local Notation PSC := (partial_setoid_precategory tz PB D).
  Local Notation cls := (ps_class tz PB).
  Local Notation one := (eq_partial_setoid tz PB D z).

  Local Instance hd_heyting_fibre_psclf (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  Local Notation F := (ps_formula tz PB D).

  Context `{Univalence} (hle : forall (c : C) (x y : P c), IsHProp (x ≤ y))
    {S : C} (σ : P S) (G : GenericPredicate rx0 σ).

  Local Notation Ω := (omega_partial_setoid tz PB D σ).
  Local Notation tru := (ps_true tz PB D σ G).
  Local Notation τ := (ps_to_terminal tz PB D).

  (** * 1. The characteristic map is unique *)

  Section Unique.

    Context {X Y : PS} (m : PsMor X Y) (χ' : PsMor Y Ω)
      (p : cls (ps_comp tz PB D m χ') = cls (ps_comp tz PB D (τ X) tru))
      (Hχ : IsPullback (C := PSC) (cls χ') (cls tru) (cls m) (cls (τ X))).

    Local Notation f := (psm_rel tz PB m).
    Local Notation c := (psm_rel tz PB χ').
    Local Notation im := (ps_im tz PB m).

    (** UniMath's [subobject_classifier_partial_setoid_map_unique_lem],
        at every context: [χ'(y, ω) ⊓ σ(ω)] gives [∃x. m(x, y)]. Over
        the partial setoid [F Δ] of [Δ = χ'(y, ω) ⊓ σ(ω)], the point
        [y] followed by [χ'] is [! ; true], so it factors through [m];
        the factor at the generic point gives the [x]. *)
    Lemma ps_char_unique_im {A : C} (y : hom A (ob Y)) (w : hom A S)
      : per_at c y w ⊓ rx w σ ≤ rx y im.
    Proof.
      set (Δ := per_at c y w ⊓ rx w σ).
      assert (pΔ : Δ ≤ per_at (rel Y) y y) by exact (le_trans meet_l (psm_dom_defined tz PB D χ' y w)).
      pose (fy := ps_point tz PB D Δ Y y pΔ).
      assert (feq : cls (ps_comp tz PB D (τ (F Δ)) tru) = cls (ps_comp tz PB D fy χ')).
      { apply (ps_class_path tz PB (φ := ps_comp tz PB D (τ (F Δ)) tru) (ψ := ps_comp tz PB D fy χ')).
        apply (rel_le_of_at tz PB D).
        apply (ps_comp_elim' tz PB D).
        refine (le_trans _ (snd (per_at_rx tz PB D _ pr1 pr1 pr2))).
        set (γ := cat_comp pr1 pr1 : hom (prod (prod A S) z) A).
        set (ω := cat_comp pr1 pr2 : hom (prod (prod A S) z) S).
        set (h := per_at (psm_rel tz PB (τ (F Δ))) γ pr2 ⊓ per_at (psm_rel tz PB tru) pr2 ω).
        assert (hΔ : h ≤ rx γ Δ).
        { refine (le_trans meet_l (le_trans (fst (ps_to_terminal_at tz PB D (F Δ) γ pr2)) _)).
          exact (le_trans (fst (ps_formula_at tz PB D Δ γ γ)) meet_r). }
        assert (hσ : h ≤ rx ω σ) by exact (le_trans meet_r (fst (ps_true_at tz PB D σ pr2 ω))).
        assert (hy : h ≤ per_at (rel Y) (cat_comp γ y) (cat_comp γ y))
          by exact (le_trans hΔ (le_trans (hd_rx_mono D γ pΔ) (fst (per_at_rx tz PB D _ γ y y)))).
        refine (le_trans _ (ps_comp_intro tz PB D _ _ γ (cat_comp γ y) ω)).
        apply hpo_meet_intro.
        - exact (le_trans (hpo_meet_intro _ _ _ hΔ hy) (snd (ps_point_at tz PB D Δ Y y γ _))).
        - refine (le_trans _ (psm_eq_defined tz PB D χ' _ _ (cat_comp γ w) ω)).
          apply hpo_meet_intro; [apply hpo_meet_intro |]; [exact hy | |].
          + refine (le_trans _ (snd (omega_at tz PB D σ _ _))).
            refine (le_trans (hpo_meet_intro _ _ _ _ hσ) (hd_iff_of_both D _ _)).
            refine (le_trans hΔ (le_trans (hd_rx_mono D γ meet_r) _)).
            exact (snd (hd_rx_path_comp D idpath σ)).
          + exact (le_trans hΔ (le_trans (hd_rx_mono D γ meet_l) (fst (per_at_rx tz PB D _ γ y w)))). }
      pose (u := @center _ (snd Hχ (F Δ) (cls fy) (cls (τ (F Δ))) feq^)).
      apply (Trunc_rec (IsTrunc0 := hle _ _ _) idmap).
      destruct u as [u [r1 _]]. revert u r1. srapply Quotient_ind_hprop. intros g r1.
      pose proof (ps_class_path_le tz PB D (φ := fy) (ψ := ps_comp tz PB D g m) r1^) as r.
      strip_truncations. apply tr.
      refine (le_trans _ (le_trans (hd_rx_mono D (pair (cat_id A) y) r) _)).
      - refine (le_trans _ (snd (ps_point_at tz PB D Δ Y y (cat_id A) y))).
        refine (hpo_meet_intro _ _ _ (ipo_le_id (hd_indexed D) Δ) _).
        exact (le_trans pΔ (per_at_path tz PB D _ idpath (id_left y)^)).
      - apply (ps_comp_elim' tz PB D).
        refine (le_trans meet_r (le_trans (ps_im_intro tz PB D m pr2 _) _)).
        exact (fst (hd_rx_path_comp D idpath _)).
    Qed.

    (** UniMath's [subobject_classifier_partial_setoid_map_unique]:
        [χ'(y, ω)] gives [y ~ y]; with [m(x, y)] it gives
        [(m ; χ')(x, ω)], so [(! ; true)(x, ω)], so [σ(ω)]; and with
        [σ(ω)] it gives [∃x. m(x, y)] by [ps_char_unique_im]. *)
    Theorem ps_char_unique : cls χ' = cls (ps_char tz PB D m σ G).
    Proof.
      pose proof (ps_class_path_le tz PB D p) as q. strip_truncations.
      apply (ps_class_path tz PB (φ := χ') (ψ := ps_char tz PB D m σ G)).
      apply (rel_le_of_at tz PB D).
      refine (le_trans _ (snd (ps_char_at tz PB D m σ pr1 pr2))).
      apply hpo_meet_intro; [exact (psm_dom_defined tz PB D χ' _ _) |].
      apply hpo_meet_intro; apply hpo_imp_adj.
      - apply (ps_im_elim tz PB D m).
        refine (le_trans _ (fst (hd_rx_path_comp D (f := pr1) (g := pr2) idpath σ))).
        refine (le_trans _ (le_trans (ps_comp_intro tz PB D _ _ pr2 (cat_comp pr1 pr1) (cat_comp pr1 pr2))
                                  (le_trans (hd_rx_mono D _ q) _))).
        + exact (hpo_meet_intro _ _ _ meet_r (le_trans meet_l (fst (per_at_rx tz PB D _ pr1 pr1 pr2)))).
        + apply (ps_comp_elim' tz PB D).
          refine (le_trans meet_r (le_trans (fst (ps_true_at tz PB D σ _ _)) _)).
          exact (fst (hd_rx_path_comp D idpath σ)).
      - exact (ps_char_unique_im pr1 pr2).
    Qed.

  End Unique.

  (** * 2. The subobject classifier *)

  (** UniMath's [subobject_classifier_partial_setoid]: every
      monomorphism is the pullback of truth along exactly one map. *)
  Theorem ps_classifier : IsSubobjectClassifier (C := PSC) (isterminal_ps_terminal tz PB D) (cls tru).
  Proof.
    intros X Y mc. revert mc. srapply Quotient_ind_hprop. intros m hm.
    rewrite (@path_contr _ (isterminal_ps_terminal tz PB D X) _ (cls (τ X))).
    snapply Build_Contr.
    - exact (cls (ps_char tz PB D m σ G); ispullback_ps_char tz PB D m σ G hle hm).
    - intros [χc Hχ]. apply path_sigma_hprop; cbn. revert χc Hχ.
      srapply Quotient_ind_hprop. intros χ' Hχ.
      exact (ps_char_unique m χ' (fst Hχ) Hχ)^.
  Qed.

  Definition ps_subobject_classifier : SubobjectClassifier (C := PSC) (isterminal_ps_terminal tz PB D)
    := {| sc_ob := (Ω : PSC) ; sc_true := cls tru ; sc_is := ps_classifier |}.

End Classifier.

(** * 3. Examples *)

Section Examples.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b) -> P a}
    {eq0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b)
           -> P (hd_prod (pbprod_binproduct tz PB) (hd_prod (pbprod_binproduct tz PB) a b) b)}
    (D : IsFoHyperdoctrine (pbprod_binproduct tz PB) P rx0 imp0 ex0 all0 eq0)
    `{Univalence} (hle : forall (c : C) (x y : P c), IsHProp (x ≤ y))
    {S : C} (σ : P S) (G : GenericPredicate rx0 σ).

  (** The classifying object is [Ω], and truth is the class of
      [ps_true]. *)
  Example ps_subobject_classifier_ob
    : sc_ob (ps_subobject_classifier tz PB D hle σ G) = omega_partial_setoid tz PB D σ
    := idpath.

  Example ps_subobject_classifier_true
    : sc_true (ps_subobject_classifier tz PB D hle σ G) = ps_class tz PB (ps_true tz PB D σ G)
    := idpath.

End Examples.
