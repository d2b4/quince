(** The characteristic map of a morphism of partial setoids into the
    partial setoid of truth values, in a first-order hyperdoctrine with
    a generic predicate. For a morphism [m : X → Y] and a predicate [σ]
    on [S] with codes, the map [χ : Y → Ω] relates [y] and [ω] when
    [y ~ y] and [(∃x. m(x, y)) ⇔ σ(ω)] ([ps_char_rel], [ps_char]); its
    totality takes the code of [∃x. m(x, y)]. The square [m ; χ = ! ;
    true] commutes ([ps_char_comm]). When [m] is a monomorphism, this
    square is the pullback square of the subobject classifier of
    partial setoids.

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.PERSubobjectClassifier,
    section 4.1 ([subobject_classifier_partial_setoid_map_form],
    [subobject_classifier_partial_setoid_map_laws],
    [subobject_classifier_partial_setoid_map],
    [subobject_classifier_partial_setoid_comm]; the file names no
    author), into the Coq-HoTT foundation, over the first-order
    hyperdoctrines of [Logic/Hyperdoctrine], as
    [Logic/PartialSetoidOmega] is. UniMath assumes [m] monic from the
    start of section 4; neither the map nor the square uses it, so here
    [m] is any morphism. UniMath proves the square as an equality of
    morphisms; here it is one inclusion of relations, which
    [ps_class_path] makes an equality in the category. The laws hold at
    every context.

    Contents:
    1. The image of a morphism
    2. The characteristic map
    3. The square with truth
    4. Examples

    Layer: Logic.
    Dependencies: PartialSetoidOmega, PartialSetoidCategory,
    PartialSetoidTerminal, PartialSetoidCompose, PartialSetoidMorphism,
    PartialSetoidProduct, PartialSetoid, GenericPredicate,
    HyperdoctrineIff, Tripos, HyperdoctrineLaws, Hyperdoctrine,
    HeytingPreorder, ExtensionSquare, FinitePowers, Subobject;
    Categories Category, Terminal, BinProduct; Hierarchy Operations, Heyting,
    Notations, Orders; HoTT Basics, Types.Bool.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.Bool.
From Quince.Hierarchy Require Import Operations Notations Orders Heyting.
From Quince.Categories Require Import Category Terminal BinProduct.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine
  HyperdoctrineLaws Tripos HyperdoctrineIff GenericPredicate PartialSetoid PartialSetoidMorphism PartialSetoidCompose
  PartialSetoidProduct PartialSetoidTerminal PartialSetoidCategory PartialSetoidOmega.

Local Open Scope hierarchy_scope.

Section Characteristic.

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
  Local Notation iff := (hd_iff (imp0 := imp0)).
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
  Local Notation cls := (ps_class tz PB).

  Local Instance hd_heyting_fibre_psch (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  Context {X Y : PS} (m : PsMor X Y).

  Local Notation f := (psm_rel tz PB m).
  Local Notation ρ := (rel Y).

  (** * 1. The image of a morphism *)

  (** [∃x. m(x, y)], over [Y × X]. *)
  Definition ps_im : P (ob Y) := ex (per_at f pr2 pr1).

  (** [m(x, y)] gives [∃x. m(x, y)]. *)
  Lemma ps_im_intro {A : C} (x : hom A (ob X)) (y : hom A (ob Y)) : per_at f x y ≤ rx y ps_im.
  Proof.
    refine (le_trans (snd (along f (pair y x) (pbpair_pr2 tz PB y x) (pbpair_pr1 tz PB y x))) _).
    exact (ex_intro_along tz PB D _ y x).
  Qed.

  (** To bound [γ ⊓ ∃x. m(x, y)] over [A], it suffices to bound
      [γ ⊓ m(x, y)] over [A × X], at the generic [x]. *)
  Lemma ps_im_elim {A : C} (y : hom A (ob Y)) (γ θ : P A)
    (h : rx pr1 γ ⊓ per_at f pr2 (cat_comp pr1 y) ≤ rx pr1 θ)
    : γ ⊓ rx y ps_im ≤ θ.
  Proof.
    refine (le_trans (hpo_meet_mono (le_refl _) (hd_ex_bc D y _)) _).
    refine (le_trans (hd_ex_frobenius D _ _) (snd (hd_ex_adj D _ _) _)).
    refine (le_trans (hpo_meet_mono (le_refl _) _) h).
    exact (fst (along f _ (hd_times_pr2 (pbprod_binproduct tz PB) (ob X) y)
                  (hd_times_pr1 (pbprod_binproduct tz PB) (ob X) y))).
  Qed.

  (** The image is closed under the relation of [Y]. *)
  Lemma ps_im_transport {A : C} (y1 y2 : hom A (ob Y)) : per_at ρ y1 y2 ⊓ rx y1 ps_im ≤ rx y2 ps_im.
  Proof.
    apply ps_im_elim.
    refine (le_trans _ (fst (hd_rx_path_comp D idpath _))).
    refine (le_trans _ (ps_im_intro pr2 _)).
    refine (le_trans _ (psm_eq_defined tz PB D m _ _ _ _)).
    apply hpo_meet_intro; [apply hpo_meet_intro |].
    - exact (le_trans meet_r (psm_dom_defined tz PB D m _ _)).
    - exact (le_trans meet_l (fst (per_at_rx tz PB D ρ pr1 y1 y2))).
    - exact meet_r.
  Qed.

  Lemma ps_im_congr {A : C} (y1 y2 : hom A (ob Y)) : per_at ρ y1 y2 ≤ iff (rx y1 ps_im) (rx y2 ps_im).
  Proof.
    apply hpo_meet_intro; apply hpo_imp_intro.
    - exact (ps_im_transport y1 y2).
    - exact (le_trans (hpo_meet_mono (per_sym tz PB D (ps_isper tz PB Y) y1 y2) (le_refl _))
               (ps_im_transport y2 y1)).
  Qed.

  (** * 2. The characteristic map *)

  Context {S : C} (σ : P S).

  Local Notation Ω := (omega_partial_setoid tz PB D σ).

  (** [x] reindexed along a projection out of a pair is [x] at the
      component. *)
  Local Lemma rx_pair_pr1 {A B E : C} (u : hom A B) (v : hom A E) (x : P B)
    : (rx (pair u v) (rx pr1 x) ≤ rx u x) * (rx u x ≤ rx (pair u v) (rx pr1 x)).
  Proof. destruct (hd_rx_path_comp D (pbpair_pr1 tz PB u v)^ x) as [a b]. exact (b, a). Qed.

  Local Lemma rx_pair_pr2 {A B E : C} (u : hom A B) (v : hom A E) (x : P E)
    : (rx (pair u v) (rx pr2 x) ≤ rx v x) * (rx v x ≤ rx (pair u v) (rx pr2 x)).
  Proof. destruct (hd_rx_path_comp D (pbpair_pr2 tz PB u v)^ x) as [a b]. exact (b, a). Qed.

  (** UniMath's [subobject_classifier_partial_setoid_map_form]:
      [χ(y, ω)] is [y ~ y ⊓ ((∃x. m(x, y)) ⇔ σ(ω))]. *)
  Definition ps_char_rel : P (prod (ob Y) S)
    := per_at ρ pr1 pr1 ⊓ iff (rx pr1 ps_im) (rx pr2 σ).

  Lemma ps_char_at {A : C} (y : hom A (ob Y)) (w : hom A S)
    : (per_at ps_char_rel y w ≤ per_at ρ y y ⊓ iff (rx y ps_im) (rx w σ))
      * (per_at ρ y y ⊓ iff (rx y ps_im) (rx w σ) ≤ per_at ps_char_rel y w).
  Proof.
    pose (e := pbpair_pr1 tz PB y w).
    split.
    - refine (le_trans (hd_rx_meet_le D _ _ _) (hpo_meet_mono (fst (along ρ _ e e)) _)).
      refine (le_trans (fst (hd_rx_iff D (pair y w) _ _)) _).
      apply hpo_meet_mono; apply hpo_imp_mono.
      + exact (snd (rx_pair_pr1 y w _)).
      + exact (fst (rx_pair_pr2 y w _)).
      + exact (snd (rx_pair_pr2 y w _)).
      + exact (fst (rx_pair_pr1 y w _)).
    - refine (le_trans (hpo_meet_mono (snd (along ρ _ e e)) _) (hd_rx_meet D _ _ _)).
      refine (le_trans _ (snd (hd_rx_iff D (pair y w) _ _))).
      apply hpo_meet_mono; apply hpo_imp_mono.
      + exact (fst (rx_pair_pr1 y w _)).
      + exact (snd (rx_pair_pr2 y w _)).
      + exact (fst (rx_pair_pr2 y w _)).
      + exact (snd (rx_pair_pr1 y w _)).
  Qed.

  Lemma ps_char_iff {A : C} (y : hom A (ob Y)) (w : hom A S)
    : per_at ps_char_rel y w ≤ iff (rx y ps_im) (rx w σ).
  Proof. exact (le_trans (fst (ps_char_at y w)) meet_r). Qed.

  Context (G : GenericPredicate rx0 σ).

  (** UniMath's [subobject_classifier_partial_setoid_map_laws], at
      every context; the witness of totality is the code of
      [∃x. m(x, y)]. *)
  Theorem ispsm_char : IsPsMorphism tz PB (ex0 := ex0) Y Ω ps_char_rel.
  Proof.
    apply (ispsm_of_at tz PB D).
    - intros A y w. exact (le_trans (fst (ps_char_at y w)) meet_l).
    - intros A y w. exact (omega_refl tz PB D σ w _).
    - intros A y1 y2 w1 w2.
      refine (le_trans _ (snd (ps_char_at y2 w2))).
      apply hpo_meet_intro.
      + exact (le_trans meet_l (le_trans meet_l (per_refl_r tz PB D (ps_isper tz PB Y) y1 y2))).
      + refine (le_trans _ (hd_iff_trans D _ (rx w1 σ) _)).
        apply hpo_meet_intro.
        * refine (le_trans _ (hd_iff_trans D _ (rx y1 ps_im) _)).
          apply hpo_meet_intro.
          -- exact (le_trans meet_l (le_trans meet_l (le_trans (ps_im_congr y1 y2) (hd_iff_sym D _ _)))).
          -- exact (le_trans meet_r (ps_char_iff y1 w1)).
        * exact (le_trans meet_l (le_trans meet_r (fst (omega_at tz PB D σ w1 w2)))).
    - intros A y w1 w2.
      refine (le_trans _ (snd (omega_at tz PB D σ w1 w2))).
      refine (le_trans _ (hd_iff_trans D _ (rx y ps_im) _)).
      apply hpo_meet_intro.
      + exact (le_trans meet_l (le_trans (ps_char_iff y w1) (hd_iff_sym D _ _))).
      + exact (le_trans meet_r (ps_char_iff y w2)).
    - intros A y.
      pose (t := gp_code G (rx y ps_im)).
      refine (le_trans _ (ex_intro tz PB D _ t)).
      refine (le_trans _ (snd (along ps_char_rel (pair (cat_id A) t)
                                 (assoc _ _ _ @ ap (fun h => cat_comp h y) (pbpair_pr1 tz PB _ _)
                                  @ id_left y)
                                 (pbpair_pr2 tz PB _ _)))).
      refine (le_trans _ (snd (ps_char_at y t))).
      apply hpo_meet_intro; [exact (le_refl _) |].
      exact (le_trans (hpo_top _) (hd_iff_top D (gp_le_code G _) (gp_code_le G _))).
  Qed.

  (** UniMath's [subobject_classifier_partial_setoid_map]. *)
  Definition ps_char : PsMor Y Ω := Build_PsMorphism tz PB (ex0 := ex0) Y Ω ps_char_rel ispsm_char.

  (** * 3. The square with truth *)

  Local Notation τ := (ps_to_terminal tz PB D X).
  Local Notation tru := (ps_true tz PB D σ G).

  (** If [m(x, y)] and [χ(y, ω)], then [x ~ x] and [σ(ω)]. *)
  Lemma ps_char_comm_at {A : C} (x : hom A (ob X)) (y : hom A (ob Y)) (w : hom A S)
    : per_at f x y ⊓ per_at ps_char_rel y w
      ≤ per_at (comp_rel (psm_rel tz PB τ) (psm_rel tz PB tru)) x w.
  Proof.
    refine (le_trans _ (ps_comp_intro tz PB D _ _ x (@center _ (tz A)) w)).
    apply hpo_meet_intro.
    - refine (le_trans meet_l (le_trans (psm_dom_defined tz PB D m x y) _)).
      exact (snd (ps_to_terminal_at tz PB D X x _)).
    - refine (le_trans _ (snd (ps_true_at tz PB D σ _ w))).
      refine (le_trans _ (hd_iff_elim_l D (rx y ps_im) _)).
      apply hpo_meet_intro.
      + exact (le_trans meet_r (ps_char_iff y w)).
      + exact (le_trans meet_l (ps_im_intro x y)).
  Qed.

  (** UniMath's [subobject_classifier_partial_setoid_comm]: [m ; χ]
      is [! ; true]. *)
  Theorem ps_char_comm
    : cls (ps_comp tz PB D m ps_char) = cls (ps_comp tz PB D τ tru).
  Proof.
    apply (ps_class_path tz PB (φ := ps_comp tz PB D m ps_char) (ψ := ps_comp tz PB D τ tru)).
    apply (rel_le_of_at tz PB D).
    apply (ps_comp_elim' tz PB D).
    refine (le_trans _ (snd (per_at_rx tz PB D _ pr1 pr1 pr2))).
    exact (ps_char_comm_at _ _ _).
  Qed.

End Characteristic.

(** * 4. Examples *)

Section ConstExamples.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (X Y S : C).

  Local Notation D := (const_hyperdoctrine_bool (pbprod_binproduct tz PB)).
  Local Notation t := (const_true_psmorphism tz PB X Y).
  Local Notation bimp := (fun _ : C => @Heyting.himp Bool meet_bool join_bool top_bool bot_bool
                                         Heyting.isheytingalgebra_bool).

  (** In the constant hyperdoctrine of the booleans, the image of the
      morphism with graph [true] is [true]. *)
  Example const_ps_im : ps_im tz PB t = true := idpath.

  (** Its characteristic relation is [σ ⇔ true], which is [σ]. *)
  Example const_ps_char_rel_true : ps_char_rel tz PB (imp0 := bimp) t (S := S) true = true := idpath.

  Example const_ps_char_rel_false : ps_char_rel tz PB (imp0 := bimp) t (S := S) false = false := idpath.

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
    {X Y : PartialSetoid tz PB (rx0 := rx0)} (m : PsMorphism tz PB (ex0 := ex0) X Y)
    {S : C} (σ : P S) (G : GenericPredicate rx0 σ).

  (** The characteristic map's graph is [ps_char_rel]. *)
  Example ps_char_unfold : psm_rel tz PB (ps_char tz PB D m σ G) = ps_char_rel tz PB (imp0 := imp0) m σ
    := idpath.

End Examples.
