(** The pullback square of the subobject classifier of partial setoids,
    in a first-order hyperdoctrine with a generic predicate. For a
    monomorphism [m : X → Y] with characteristic map [χ : Y → Ω]
    ([Logic/PartialSetoidCharacteristic]), the square [m ; χ = ! ;
    true] is a pullback ([ispullback_ps_char]). Given [ψ₁ : W → Y] and
    [ψ₂ : W → 1] with [ψ₁ ; χ = ψ₂ ; true], the gap map [W → X] relates
    [w] and [x] when [∃y. ψ₁(w, y) ⊓ m(x, y)] ([ps_gap_rel], [ps_gap]):
    it is single-valued because [m] is monic, and total because
    [ψ₁(w, y) ⊓ χ(y, ⊤)] gives an [x] with [m(x, y)].

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.PERSubobjectClassifier,
    section 4.2
    ([is_pullback_subobject_classifier_partial_setoid_map_form],
    [is_pullback_subobject_classifier_partial_setoid_map_laws],
    [is_pullback_subobject_classifier_partial_setoid_map],
    [is_pullback_subobject_classifier_partial_setoid_map_pr1],
    [is_pullback_subobject_classifier_partial_setoid_map_pr2],
    [is_pullback_subobject_classifier_partial_setoid_unique],
    [is_pullback_subobject_classifier_partial_setoid]; the file names
    no author), into the Coq-HoTT foundation, over the first-order
    hyperdoctrines of [Logic/Hyperdoctrine], as
    [Logic/PartialSetoidCharacteristic] is. The gap relation is the
    composite of [ψ₁] with the converse of [m], so the composite's
    introduction and elimination serve for it. UniMath proves each
    equation of morphisms both ways; here each is one inclusion, which
    [ps_class_path] makes an equality of classes, and an equation of
    classes gives an inclusion merely ([ps_class_path_le]), so the
    universal property takes [Univalence] and propositional entailment,
    as [Logic/PartialSetoidEqualizer] does.

    Contents:
    1. The converse of a morphism
    2. The gap map
    3. The two triangles and uniqueness
    4. The pullback
    5. Examples

    Layer: Logic.
    Dependencies: PartialSetoidCharacteristic, PartialSetoidOmega,
    PartialSetoidEqualizer, PartialSetoidPoint, PartialSetoidCategory,
    PartialSetoidTerminal, PartialSetoidCompose, PartialSetoidMorphism,
    PartialSetoidProduct, PartialSetoid, GenericPredicate,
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
  PartialSetoidOmega PartialSetoidCharacteristic.

Local Open Scope hierarchy_scope.

Section CharPullback.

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

  Local Instance hd_heyting_fibre_pscp (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  Context {X Y : PS} (m : PsMor X Y) {S : C} (σ : P S) (G : GenericPredicate rx0 σ).

  Local Notation f := (psm_rel tz PB m).
  Local Notation χ := (ps_char tz PB D m σ G).
  Local Notation tru := (ps_true tz PB D σ G).
  Local Notation τ := (ps_to_terminal tz PB D X).

  (** * 1. The converse of a morphism *)

  (** [m(x, y)], over [Y × X]. *)
  Definition ps_conv_rel : P (prod (ob Y) (ob X)) := per_at f pr2 pr1.

  Lemma ps_conv_at {A : C} (y : hom A (ob Y)) (x : hom A (ob X))
    : (per_at ps_conv_rel y x ≤ per_at f x y) * (per_at f x y ≤ per_at ps_conv_rel y x).
  Proof. exact (along f (pair y x) (pbpair_pr2 tz PB y x) (pbpair_pr1 tz PB y x)). Qed.

  (** * 2. The gap map *)

  Section Gap.

    Context {W : PS} (ψ1 : PsMor W Y).

    Local Notation g := (psm_rel tz PB ψ1).

    (** UniMath's [is_pullback_subobject_classifier_partial_setoid_map_form]:
        [∃y. ψ₁(w, y) ⊓ m(x, y)]. *)
    Definition ps_gap_rel : P (prod (ob W) (ob X)) := comp_rel g ps_conv_rel.

    Lemma ps_gap_intro {A : C} (w : hom A (ob W)) (x : hom A (ob X)) (y : hom A (ob Y))
      : per_at g w y ⊓ per_at f x y ≤ per_at ps_gap_rel w x.
    Proof.
      exact (le_trans (hpo_meet_mono (le_refl _) (snd (ps_conv_at y x)))
               (ps_comp_intro tz PB D _ _ w y x)).
    Qed.

    Lemma ps_gap_elim {A : C} (w : hom A (ob W)) (x : hom A (ob X)) (γ θ : P A)
      (h : rx pr1 γ ⊓ (per_at g (cat_comp pr1 w) pr2 ⊓ per_at f (cat_comp pr1 x) pr2) ≤ rx pr1 θ)
      : γ ⊓ per_at ps_gap_rel w x ≤ θ.
    Proof.
      apply (ps_comp_elim tz PB D).
      refine (le_trans _ h).
      exact (hpo_meet_mono (le_refl _) (hpo_meet_mono (le_refl _) (fst (ps_conv_at _ _)))).
    Qed.

    Lemma ps_gap_elim' {A : C} (w : hom A (ob W)) (x : hom A (ob X)) (θ : P A)
      (h : per_at g (cat_comp pr1 w) pr2 ⊓ per_at f (cat_comp pr1 x) pr2 ≤ rx pr1 θ)
      : per_at ps_gap_rel w x ≤ θ.
    Proof.
      apply (ps_comp_elim' tz PB D).
      exact (le_trans (hpo_meet_mono (le_refl _) (fst (ps_conv_at _ _))) h).
    Qed.

    (** If [m] is monic, the gap relation is single-valued: from
        [ψ₁(w, y₁) ⊓ m(x₁, y₁)] and [ψ₁(w, y₂) ⊓ m(x₂, y₂)], [y₁ ~ y₂],
        so [m] sends [x₁] and [x₂] to [y₁]. *)
    Lemma ps_gap_unique `{Univalence} (hle : forall (c : C) (x y : P c), IsHProp (x ≤ y))
      (hm : IsMonic (C := PSC) (cls m)) {A : C} (w : hom A (ob W)) (x1 x2 : hom A (ob X))
      : per_at ps_gap_rel w x1 ⊓ per_at ps_gap_rel w x2 ≤ per_at (rel X) x1 x2.
    Proof.
      apply ps_gap_elim.
      refine (le_trans (hpo_meet_intro _ _ _ meet_r (le_trans meet_l (fst (RX _ pr1 w x1)))) _).
      refine (le_trans _ (snd (RX _ pr1 x1 x2))).
      apply ps_gap_elim.
      refine (le_trans _ (snd (RX _ pr1 _ _))).
      set (a := cat_comp pr1 (cat_comp pr1 w)).
      set (b1 := cat_comp pr1 (cat_comp pr1 x1)).
      set (b2 := cat_comp pr1 (cat_comp pr1 x2)).
      set (y2 := cat_comp pr1 pr2 : hom (prod (prod A (ob Y)) (ob Y)) (ob Y)).
      set (Δ := rx pr1 (per_at g (cat_comp pr1 w) pr2 ⊓ per_at f (cat_comp pr1 x2) pr2)
                ⊓ (per_at g a pr2 ⊓ per_at f b1 pr2)).
      assert (hg2 : Δ ≤ per_at g a y2)
        by exact (le_trans meet_l (le_trans (hd_rx_mono D _ meet_l) (fst (RX _ pr1 _ _)))).
      assert (hf2 : Δ ≤ per_at f b2 y2)
        by exact (le_trans meet_l (le_trans (hd_rx_mono D _ meet_r) (fst (RX _ pr1 _ _)))).
      assert (hf1 : Δ ≤ per_at f b1 pr2) by exact (le_trans meet_r meet_r).
      assert (hy : Δ ≤ per_at (rel Y) y2 pr2)
        by exact (le_trans (hpo_meet_intro _ _ _ hg2 (le_trans meet_r meet_l))
                    (psm_unique_im tz PB D ψ1 _ _ _)).
      assert (hf2' : Δ ≤ per_at f b2 pr2).
      { refine (le_trans _ (psm_eq_defined tz PB D m b2 b2 y2 pr2)).
        apply hpo_meet_intro; [apply hpo_meet_intro |]; [| exact hy | exact hf2].
        exact (le_trans hf2 (psm_dom_defined tz PB D m _ _)). }
      exact (Trunc_rec (IsTrunc0 := hle _ _ _) idmap (ps_mono_eq tz PB D Δ m b1 b2 pr2 hf1 hf2' hm)).
    Qed.

    Context (ψ2 : PsMor W one)
      (q : comp_rel (psm_rel tz PB ψ2) (psm_rel tz PB tru) ≤ comp_rel g (psm_rel tz PB χ)).

    (** The gap relation is total: [w ~ w] gives [ψ₂(w, ·)], so
        [(ψ₂ ; true)(w, ⊤)], so [(ψ₁ ; χ)(w, ⊤)], so some [ψ₁(w, y)]
        with [∃x. m(x, y)]. *)
    Lemma ps_gap_total {A : C} (w : hom A (ob W))
      : per_at (rel W) w w ≤ ex (per_at ps_gap_rel (cat_comp pr1 w) pr2).
    Proof.
      pose (c := @center _ (tz A)).
      pose (t := gp_code G (⊤ : P A)).
      refine (le_trans _ (le_trans (hd_rx_mono D (pair w t) q) _)).
      - refine (le_trans _ (ps_comp_intro tz PB D _ _ w c t)).
        apply hpo_meet_intro.
        + refine (le_trans (snd (ps_to_terminal_at tz PB D W w c)) (hd_rx_mono D _ _)).
          exact (psm_le_ge tz PB D ψ2 (ps_to_terminal tz PB D W) (ps_to_terminal_le tz PB D W ψ2)).
        + refine (le_trans (hpo_top _) (le_trans (gp_le_code G ⊤) _)).
          exact (snd (ps_true_at tz PB D σ c t)).
      - apply (ps_comp_elim' tz PB D).
        refine (le_trans (hpo_meet_intro _ (rx pr2 (ps_im tz PB m)) _ meet_l _) _).
        + refine (le_trans _ (hd_iff_elim_r D _ (rx (cat_comp pr1 t) σ))).
          apply hpo_meet_intro; [exact (le_trans meet_r (ps_char_iff tz PB D m σ _ _)) |].
          refine (le_trans (hpo_top _) (le_trans (hd_rx_top D pr1) _)).
          refine (le_trans (hd_rx_mono D pr1 (gp_le_code G ⊤)) _).
          exact (snd (hd_rx_path_comp D idpath σ)).
        + apply (ps_im_elim tz PB D m).
          refine (le_trans _ (fst (hd_rx_path_comp D idpath _))).
          refine (le_trans _ (ex_intro_along tz PB D _ (cat_comp pr1 pr1) pr2)).
          refine (le_trans _ (snd (along _ (pair (cat_comp pr1 pr1) pr2)
                                     (assoc _ _ _ @ ap (fun h => cat_comp h w) (pbpair_pr1 tz PB _ _))
                                     (pbpair_pr2 tz PB _ _)))).
          refine (le_trans _ (ps_gap_intro _ _ (cat_comp pr1 pr2))).
          apply hpo_meet_intro; [| exact meet_r].
          refine (le_trans meet_l (le_trans (fst (RX _ pr1 _ _)) _)).
          exact (per_at_path tz PB D g (assoc _ _ _) idpath).
    Qed.

    (** UniMath's [is_pullback_subobject_classifier_partial_setoid_map_laws],
        at every context. *)
    Theorem ispsm_gap `{Univalence} (hle : forall (c : C) (x y : P c), IsHProp (x ≤ y))
      (hm : IsMonic (C := PSC) (cls m))
      : IsPsMorphism tz PB (ex0 := ex0) W X ps_gap_rel.
    Proof.
      apply (ispsm_of_at tz PB D).
      - intros A w x. apply ps_gap_elim'.
        refine (le_trans _ (snd (RX _ pr1 w w))).
        exact (le_trans meet_l (psm_dom_defined tz PB D ψ1 _ _)).
      - intros A w x. apply ps_gap_elim'.
        refine (le_trans _ (snd (RX _ pr1 x x))).
        exact (le_trans meet_r (psm_dom_defined tz PB D m _ _)).
      - intros A w1 w2 x1 x2. apply ps_gap_elim.
        refine (le_trans _ (snd (RX _ pr1 w2 x2))).
        refine (le_trans _ (ps_gap_intro _ _ pr2)).
        refine (le_trans (hpo_meet_mono (hd_rx_meet_le D _ _ _) (le_refl _)) _).
        refine (le_trans (hpo_meet_mono (hpo_meet_mono (fst (RX _ pr1 w1 w2))
                                           (fst (RX _ pr1 x1 x2))) (le_refl _)) _).
        apply hpo_meet_intro.
        + refine (le_trans _ (psm_eq_defined tz PB D ψ1 _ _ pr2 pr2)).
          apply hpo_meet_intro; [apply hpo_meet_intro |].
          * exact (le_trans meet_l meet_l).
          * exact (le_trans meet_r (le_trans meet_l (psm_cod_defined tz PB D ψ1 _ _))).
          * exact (le_trans meet_r meet_l).
        + refine (le_trans _ (psm_eq_defined tz PB D m _ _ pr2 pr2)).
          apply hpo_meet_intro; [apply hpo_meet_intro |].
          * exact (le_trans meet_l meet_r).
          * exact (le_trans meet_r (le_trans meet_l (psm_cod_defined tz PB D ψ1 _ _))).
          * exact (le_trans meet_r meet_r).
      - intros A w x1 x2. exact (ps_gap_unique hle hm w x1 x2).
      - intros A w. exact (ps_gap_total w).
    Qed.

    (** UniMath's [is_pullback_subobject_classifier_partial_setoid_map]. *)
    Definition ps_gap `{Univalence} hle hm : PsMor W X
      := Build_PsMorphism tz PB (ex0 := ex0) W X ps_gap_rel (ispsm_gap hle hm).

  End Gap.

  (** * 3. The two triangles and uniqueness *)

  Section Triangles.

    Context {W : PS} (ψ1 : PsMor W Y).

    Local Notation g := (psm_rel tz PB ψ1).

    (** If [∃y'. ψ₁(w, y') ⊓ m(x, y')] and [m(x, y)], then [y' ~ y],
        so [ψ₁(w, y)]. *)
    Lemma ps_gap_comp_at {A : C} (w : hom A (ob W)) (x : hom A (ob X)) (y : hom A (ob Y))
      : per_at f x y ⊓ per_at (ps_gap_rel ψ1) w x ≤ per_at g w y.
    Proof.
      apply ps_gap_elim.
      refine (le_trans _ (snd (RX _ pr1 w y))).
      refine (le_trans _ (psm_eq_defined tz PB D ψ1 _ _ pr2 _)).
      apply hpo_meet_intro; [apply hpo_meet_intro |].
      - exact (le_trans meet_r (le_trans meet_l (psm_dom_defined tz PB D ψ1 _ _))).
      - refine (le_trans _ (psm_unique_im tz PB D m (cat_comp pr1 x) _ _)).
        exact (hpo_meet_intro _ _ _ (le_trans meet_r meet_r) (le_trans meet_l (fst (RX _ pr1 x y)))).
      - exact (le_trans meet_r meet_l).
    Qed.

    (** UniMath's [is_pullback_subobject_classifier_partial_setoid_map_pr1],
        one way: the gap relation followed by [m] is included in
        [ψ₁]. *)
    Theorem ps_gap_pr1 : comp_rel (ps_gap_rel ψ1) f ≤ g.
    Proof.
      apply (rel_le_of_at tz PB D).
      apply (ps_comp_elim' tz PB D).
      refine (le_trans _ (snd (RX _ pr1 pr1 pr2))).
      exact (le_trans (hpo_meet_intro _ _ _ meet_r meet_l) (ps_gap_comp_at _ _ _)).
    Qed.

    (** UniMath's [is_pullback_subobject_classifier_partial_setoid_unique],
        one way: a [ζ] with [ζ ; m] included in [ψ₁] is included in the
        gap relation. If [ζ(w, x)], then [x ~ x], so some [m(x, y)],
        and [(ζ ; m)(w, y)] gives [ψ₁(w, y)]. *)
    Theorem ps_gap_unique_le (ζ : PsMor W X) (hζ : comp_rel (psm_rel tz PB ζ) f ≤ g)
      : psm_rel tz PB ζ ≤ ps_gap_rel ψ1.
    Proof.
      apply (rel_le_of_at tz PB D).
      refine (le_trans (hpo_meet_intro _ _ _ (le_refl _)
                          (le_trans (psm_cod_defined tz PB D ζ _ _) (psm_hom_exists tz PB D m pr2))) _).
      refine (le_trans (hd_ex_frobenius D _ _) _).
      refine (le_trans (hd_ex_mono D _) (snd (ps_comp_at tz PB D _ _ pr1 pr2))).
      apply hpo_meet_intro.
      - refine (le_trans _ (le_trans (hd_rx_mono D _ hζ) (le_refl _))).
        refine (le_trans _ (ps_comp_intro tz PB D _ _ _ (cat_comp pr1 pr2) pr2)).
        exact (hpo_meet_mono (fst (RX _ pr1 pr1 pr2)) (le_refl _)).
      - exact (le_trans meet_r (snd (ps_conv_at _ _))).
    Qed.

  End Triangles.

  (** * 4. The pullback *)

  Context `{Univalence} (hle : forall (c : C) (x y : P c), IsHProp (x ≤ y))
    (hm : IsMonic (C := PSC) (cls m)).

  (** UniMath's [is_pullback_subobject_classifier_partial_setoid]. *)
  Theorem ispullback_ps_char
    : IsPullback (C := PSC) (cls χ) (cls tru) (cls m) (cls τ).
  Proof.
    split; [exact (ps_char_comm tz PB D m σ G) |].
    intros W h k. revert h k. srapply Quotient_ind_hprop. intro ψ1.
    srapply Quotient_ind_hprop. intros ψ2 e.
    pose proof (ps_class_path_le tz PB D (φ := ps_comp tz PB D ψ2 tru) (ψ := ps_comp tz PB D ψ1 χ) e^)
      as q.
    strip_truncations.
    pose (γ := ps_gap ψ1 ψ2 q hle hm).
    snapply Build_Contr.
    - exact (cls γ; (ps_class_path tz PB (φ := ps_comp tz PB D γ m) (ψ := ψ1) (ps_gap_pr1 ψ1),
                     @path_contr _ (isterminal_ps_terminal tz PB D W) _ _)).
    - intros [u r]. apply path_sigma_hprop; cbn.
      revert u r. srapply Quotient_ind_hprop. intros ζ [r1 r2].
      pose proof (ps_class_path_le tz PB D (φ := ps_comp tz PB D ζ m) (ψ := ψ1) r1) as r'.
      strip_truncations.
      exact (ps_class_path tz PB (φ := ζ) (ψ := γ) (ps_gap_unique_le ψ1 ζ r'))^.
  Qed.

End CharPullback.

(** * 5. Examples *)

Section ConstExamples.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (W X Y : C).

  Local Notation t := (const_true_psmorphism tz PB).

  (** In the constant hyperdoctrine of the booleans, the converse of
      the morphism with graph [true] is [true], and the gap relation of
      two such morphisms is [∃y. true ⊓ true], which is [true]. *)
  Example const_ps_conv_rel : ps_conv_rel tz PB (t X Y) = true := idpath.

  Example const_ps_gap_rel : ps_gap_rel tz PB (t X Y) (t W Y) = true := idpath.

End ConstExamples.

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
    {X Y W : PartialSetoid tz PB (rx0 := rx0)} (m : PsMorphism tz PB (ex0 := ex0) X Y)
    {S : C} (σ : P S) (G : GenericPredicate rx0 σ)
    (ψ1 : PsMorphism tz PB (ex0 := ex0) W Y)
    (ψ2 : PsMorphism tz PB (ex0 := ex0) W (eq_partial_setoid tz PB D z))
    (q : ps_comp_rel tz PB (rx0 := rx0) (ex0 := ex0) (psm_rel tz PB ψ2) (psm_rel tz PB (ps_true tz PB D σ G))
         ≤ ps_comp_rel tz PB (rx0 := rx0) (ex0 := ex0) (psm_rel tz PB ψ1) (psm_rel tz PB (ps_char tz PB D m σ G)))
    `{Univalence} (hle : forall (c : C) (x y : P c), IsHProp (x ≤ y))
    (hm : IsMonic (C := partial_setoid_precategory tz PB D) (ps_class tz PB m)).

  (** The gap map's graph is [ps_gap_rel]. *)
  Example ps_gap_unfold : psm_rel tz PB (ps_gap tz PB D m σ G ψ1 ψ2 q hle hm) = ps_gap_rel tz PB m ψ1
    := idpath.

End Examples.
