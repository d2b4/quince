(** Lambda abstraction of partial setoids, in a first-order
    hyperdoctrine with power objects. A morphism [φ : X × Z -> Y] of
    partial setoids abstracts to a morphism [ps_lam] from [Z] to the
    partial setoid of functions [ps_exp X Y] of
    [Logic/PartialSetoidExpPer]. It relates [z] to [f] when [z] is
    defined, [f] is a functional relation, and
    [φ((x, z), y) ⇔ (x, y) ∈ f] for all [x] and [y] ([ps_lam_eq],
    [ps_lam_rel]). The image of a defined [z] is the comprehension
    [ps_lam_image] of [Logic/PartialSetoidLamImage]
    ([ps_lam_image_rel_at]).

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.ExponentialLam,
    sections 1, 2 and 4 ([lam_partial_setoid_is_def],
    [lam_partial_setoid_eq], [lam_partial_setoid_form], the accessors
    [lam_partial_setoid_form_def_dom] to
    [lam_partial_setoid_eq_right], [to_lam_partial_setoid_eq],
    [lam_partial_setoid_eq_arg], [lam_partial_setoid_eq_image_form],
    [lam_partial_setoid_laws], [lam_partial_setoid]; the file names no
    author), into the Coq-HoTT foundation, over the first-order
    hyperdoctrines of [Logic/Hyperdoctrine] with the power objects of
    [Logic/Tripos], as [Logic/PartialSetoidExpPer] is. UniMath's
    agreement with [φ] quantifies over [x] and [y] in turn; here once
    over [X × Y]. Its accessors are the two halves of [ps_lam_at] and
    [ps_lam_eq_elim_l] and [_r]; [lam_partial_setoid_eq_arg], moving
    [z] along [~], is used in the law for equal arguments through
    [ps_lam_move], which is original.

    Contents:
    1. Agreement with the morphism
    2. The relation of abstraction
    3. The laws of abstraction
    4. Examples

    Layer: Logic.
    Dependencies: PartialSetoidLamImage, PartialSetoidExpPer,
    PartialSetoidFunRel, PartialSetoidProduct, PartialSetoidCompose,
    PartialSetoidMorphism, PartialSetoid, HyperdoctrineIff, Tripos,
    HyperdoctrineLaws, Hyperdoctrine, HeytingPreorder, FinitePowers,
    ExtensionSquare, Subobject; Categories Category, Terminal,
    BinProduct; Hierarchy Operations, Notations, Orders; HoTT Basics.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category Terminal BinProduct.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine HyperdoctrineLaws Tripos
  HyperdoctrineIff PartialSetoid PartialSetoidMorphism PartialSetoidCompose PartialSetoidProduct
  PartialSetoidFunRel PartialSetoidExpPer PartialSetoidLamImage.

Local Open Scope hierarchy_scope.

Section Lam.

  Context {C : PreCategory} {z0 : C} (tz : IsTerminal z0) (PB : Pullbacks C)
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b) -> P a}
    {eq0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b)
           -> P (hd_prod (pbprod_binproduct tz PB) (hd_prod (pbprod_binproduct tz PB) a b) b)}
    (D : IsFoHyperdoctrine (pbprod_binproduct tz PB) P rx0 imp0 ex0 all0 eq0).

  Local Notation rx := (rx0 _ _).
  Local Notation all := (all0 _ _).
  Local Notation iff := (hd_iff (imp0 := imp0)).
  Local Notation pr1 := (pbpr1 tz PB).
  Local Notation pr2 := (pbpr2 tz PB).
  Local Notation pair := (pbpair tz PB).
  Local Notation prod := (pbprod_ob tz PB).
  Local Notation per_at := (per_at tz PB (rx0 := rx0)).
  Local Notation PS := (PartialSetoid tz PB (rx0 := rx0)).
  Local Notation PsMor := (PsMorphism tz PB (ex0 := ex0)).
  Local Notation ob := (ps_ob tz PB).
  Local Notation rel := (ps_rel tz PB).
  Local Notation along := (per_at_along tz PB D).

  Local Instance hd_heyting_fibre_psl (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  Local Definition pair_pr1_comp_lm {A B B' E : C} (u : hom A B) (v : hom A B') (g : hom B E)
    : cat_comp (pair u v) (cat_comp pr1 g) = cat_comp u g
    := assoc _ _ _ @ ap (fun h => cat_comp h g) (pbpair_pr1 tz PB u v).

  Local Definition pair_pr2_comp_lm {A B B' E : C} (u : hom A B) (v : hom A B') (g : hom B' E)
    : cat_comp (pair u v) (cat_comp pr2 g) = cat_comp v g
    := assoc _ _ _ @ ap (fun h => cat_comp h g) (pbpair_pr2 tz PB u v).

  Context (T : PowerObjects (pbprod_binproduct tz PB) rx0) (X Y Z : PS)
    (φ : PsMor (prod_partial_setoid tz PB D X Z) Y).

  Local Notation XY := (prod (ob X) (ob Y)).
  Local Notation Pw := (tp_pow T XY).
  Local Notation ρZ := (rel Z).
  Local Notation hZ := (ps_isper tz PB Z).
  Local Notation E := (ps_exp tz PB D T X Y).
  Local Notation φa := (per_at (psm_rel tz PB φ)).
  Local Notation mem := (ps_exp_in tz PB T X Y).
  Local Notation memA := (ps_exp_in_along tz PB D T X Y).
  Local Notation law := (ps_fun_law tz PB (imp0 := imp0) (ex0 := ex0) (all0 := all0) T X Y).
  Local Notation eqE := (ps_exp_eq tz PB (imp0 := imp0) (all0 := all0) T X Y).
  Local Notation img := (ps_lam_image tz PB D T X Y Z φ).

  (** * 1. Agreement with the morphism *)

  (** UniMath's [lam_partial_setoid_eq]:
      [∀(x, y). φ((x, z), y) ⇔ (x, y) ∈ f], over [Z × ℙ(X × Y)]. *)
  Definition ps_lam_eq : P (prod (ob Z) Pw)
    := all (iff (φa (pair (cat_comp pr2 pr1) (cat_comp pr1 pr1)) (cat_comp pr2 pr2))
                (mem (cat_comp pr1 pr2) (cat_comp pr2 pr1) (cat_comp pr2 pr2))).

  (** UniMath's [lam_partial_setoid_eq_iff]. *)
  Lemma ps_lam_eq_iff {A : C} (z : hom A (ob Z)) (f : hom A Pw) (x : hom A (ob X)) (y : hom A (ob Y))
    : per_at ps_lam_eq z f ≤ iff (φa (pair x z) y) (mem f x y).
  Proof.
    pose (s := pair (pair z f) (pair x y)).
    pose (ex1 := pair_pr2_comp_lm (pair z f) (pair x y) pr1 @ pbpair_pr1 tz PB x y).
    pose (ey := pair_pr2_comp_lm (pair z f) (pair x y) pr2 @ pbpair_pr2 tz PB x y).
    pose (ez := pair_pr1_comp_lm (pair z f) (pair x y) pr1 @ pbpair_pr1 tz PB z f).
    pose (ef := pair_pr1_comp_lm (pair z f) (pair x y) pr2 @ pbpair_pr2 tz PB z f).
    pose (exz := pbpair_comp tz PB s _ _ @ ap011 pair ex1 ez).
    refine (le_trans (all_elim_along tz PB D _ (pair z f) (pair x y))
              (le_trans (fst (hd_rx_iff D s _ _)) _)).
    apply hpo_meet_mono; apply hpo_imp_mono.
    - exact (snd (along _ s exz ey)).
    - exact (fst (memA s ef ex1 ey)).
    - exact (snd (memA s ef ex1 ey)).
    - exact (fst (along _ s exz ey)).
  Qed.

  (** UniMath's [lam_partial_setoid_eq_left] and [_right]. *)
  Lemma ps_lam_eq_elim_l {A : C} (z : hom A (ob Z)) (f : hom A Pw) (x : hom A (ob X)) (y : hom A (ob Y))
    : per_at ps_lam_eq z f ⊓ φa (pair x z) y ≤ mem f x y.
  Proof. exact (le_trans (hpo_meet_mono (ps_lam_eq_iff z f x y) (le_refl _)) (hd_iff_elim_l D _ _)). Qed.

  Lemma ps_lam_eq_elim_r {A : C} (z : hom A (ob Z)) (f : hom A Pw) (x : hom A (ob X)) (y : hom A (ob Y))
    : per_at ps_lam_eq z f ⊓ mem f x y ≤ φa (pair x z) y.
  Proof. exact (le_trans (hpo_meet_mono (ps_lam_eq_iff z f x y) (le_refl _)) (hd_iff_elim_r D _ _)). Qed.

  (** Agreement with [φ], proved at every term over every context. *)
  Lemma ps_lam_eq_intro {A : C} (z : hom A (ob Z)) (f : hom A Pw) (γ : P A)
    (h1 : forall (A' : C) (k : hom A' A) (x : hom A' (ob X)) (y : hom A' (ob Y)),
          rx k γ ⊓ φa (pair x (cat_comp k z)) y ≤ mem (cat_comp k f) x y)
    (h2 : forall (A' : C) (k : hom A' A) (x : hom A' (ob X)) (y : hom A' (ob Y)),
          rx k γ ⊓ mem (cat_comp k f) x y ≤ φa (pair x (cat_comp k z)) y)
    : γ ≤ per_at ps_lam_eq z f.
  Proof.
    apply (all_intro_along tz PB D).
    pose (p1 := pr1 : hom (prod A XY) A).
    pose (p2 := pr2 : hom (prod A XY) XY).
    pose (s := pair (cat_comp p1 (pair z f)) p2).
    pose (ex1 := pair_pr2_comp_lm (cat_comp p1 (pair z f)) p2 (pr1 : hom XY (ob X))).
    pose (ey := pair_pr2_comp_lm (cat_comp p1 (pair z f)) p2 (pr2 : hom XY (ob Y))).
    pose (ez := pair_pr1_comp_lm (cat_comp p1 (pair z f)) p2 (pr1 : hom (prod (ob Z) Pw) (ob Z))
                @ (assoc _ _ _)^ @ ap (cat_comp p1) (pbpair_pr1 tz PB z f)).
    pose (ef := pair_pr1_comp_lm (cat_comp p1 (pair z f)) p2 (pr2 : hom (prod (ob Z) Pw) Pw)
                @ (assoc _ _ _)^ @ ap (cat_comp p1) (pbpair_pr2 tz PB z f)).
    pose (exz := pbpair_comp tz PB s _ _ @ ap011 pair ex1 ez).
    refine (le_trans _ (snd (hd_rx_iff D s _ _))).
    apply hpo_meet_intro; apply hpo_imp_adj.
    - refine (le_trans (hpo_meet_mono (le_refl _) (fst (along _ s exz ey)))
                (le_trans (h1 _ p1 _ _) (snd (memA s ef ex1 ey)))).
    - refine (le_trans (hpo_meet_mono (le_refl _) (fst (memA s ef ex1 ey)))
                (le_trans (h2 _ p1 _ _) (snd (along _ s exz ey)))).
  Qed.

  (** UniMath's [lam_partial_setoid_eq_arg], for [φ]: [φ((x, z), y)]
      moves along [z ~ z']. *)
  Lemma ps_lam_move {A : C} (x : hom A (ob X)) (z z' : hom A (ob Z)) (y : hom A (ob Y))
    : per_at ρZ z z' ⊓ φa (pair x z) y ≤ φa (pair x z') y.
  Proof.
    refine (le_trans _ (psm_eq_defined tz PB D φ (pair x z) (pair x z') y y)).
    apply hpo_meet_intro; [apply hpo_meet_intro |].
    - refine (le_trans _ (snd (ps_xz_at tz PB D X Z x x z z'))).
      apply hpo_meet_intro; [| exact meet_l].
      refine (le_trans meet_r (le_trans (psm_dom_defined tz PB D φ _ y) _)).
      exact (le_trans (fst (ps_xz_at tz PB D X Z x x z z)) meet_l).
    - exact (le_trans meet_r (psm_cod_defined tz PB D φ _ y)).
    - exact meet_r.
  Qed.

  (** * 2. The relation of abstraction *)

  (** UniMath's [lam_partial_setoid_form]: [z ~ z], [f] a functional
      relation, and agreement with [φ]. *)
  Definition ps_lam_rel : P (prod (ob Z) Pw) := per_at ρZ pr1 pr1 ⊓ rx pr2 law ⊓ ps_lam_eq.

  (** UniMath's accessors [lam_partial_setoid_form_def_dom] to
      [lam_partial_setoid_eq_iff], and [to_lam_partial_setoid_eq]. *)
  Lemma ps_lam_at {A : C} (z : hom A (ob Z)) (f : hom A Pw)
    : (per_at ps_lam_rel z f ≤ per_at ρZ z z ⊓ rx f law ⊓ per_at ps_lam_eq z f)
      * (per_at ρZ z z ⊓ rx f law ⊓ per_at ps_lam_eq z f ≤ per_at ps_lam_rel z f).
  Proof.
    pose (t := pair z f).
    pose (e1 := pbpair_pr1 tz PB z f).
    pose (el := hd_rx_path_comp D (pbpair_pr2 tz PB z f)^ law).
    split.
    - refine (le_trans (hd_rx_meet_le D t _ _) (hpo_meet_mono _ (le_refl _))).
      exact (le_trans (hd_rx_meet_le D t _ _) (hpo_meet_mono (fst (along _ t e1 e1)) (snd el))).
    - refine (le_trans (hpo_meet_mono _ (le_refl _)) (hd_rx_meet D t _ _)).
      exact (le_trans (hpo_meet_mono (snd (along _ t e1 e1)) (fst el)) (hd_rx_meet D t _ _)).
  Qed.

  (** A defined [z] is related to its image: its agreement with [φ] is
      UniMath's [lam_partial_setoid_eq_image_form], and the image is a
      functional relation by [ps_lam_image_law]. *)
  Lemma ps_lam_image_rel_at {A : C} (z : hom A (ob Z))
    : per_at ρZ z z ≤ per_at ps_lam_rel z (cat_comp z img).
  Proof.
    refine (le_trans _ (snd (ps_lam_at z _))).
    apply hpo_meet_intro; [exact (hpo_meet_intro _ _ _ (le_refl _) (ps_lam_image_law tz PB D T X Y Z φ z)) |].
    apply ps_lam_eq_intro; intros A' k x y.
    - refine (le_trans meet_r (le_trans (fst (ps_lam_image_in tz PB D T X Y Z φ _ x y)) _)).
      exact (ps_exp_in_path tz PB D T X Y (assoc _ _ _)^ idpath idpath).
    - refine (le_trans meet_r (le_trans _ (snd (ps_lam_image_in tz PB D T X Y Z φ _ x y)))).
      exact (ps_exp_in_path tz PB D T X Y (assoc _ _ _) idpath idpath).
  Qed.

  (** * 3. The laws of abstraction *)

  (** UniMath's [lam_partial_setoid_laws], at every context. *)
  Theorem ispsm_ps_lam : IsPsMorphism tz PB (ex0 := ex0) Z E ps_lam_rel.
  Proof.
    apply (ispsm_of_at tz PB D).
    - intros A z f. exact (le_trans (fst (ps_lam_at z f)) (le_trans meet_l meet_l)).
    - intros A z f.
      refine (le_trans (fst (ps_lam_at z f)) (le_trans _ (snd (ps_exp_rel_at tz PB D T X Y _ _)))).
      exact (hpo_meet_intro _ _ _ (le_trans meet_l meet_r) (ps_exp_eq_refl tz PB D T X Y _ _)).
    - intros A z1 z2 f1 f2.
      set (γ := per_at ρZ z1 z2 ⊓ per_at (rel E) f1 f2 ⊓ per_at ps_lam_rel z1 f1).
      assert (hz : γ ≤ per_at ρZ z1 z2) by exact (le_trans meet_l meet_l).
      assert (hE : γ ≤ rx f1 law ⊓ per_at eqE f1 f2)
        by exact (le_trans meet_l (le_trans meet_r (fst (ps_exp_rel_at tz PB D T X Y _ _)))).
      assert (hl : γ ≤ per_at ps_lam_eq z1 f1)
        by exact (le_trans meet_r (le_trans (fst (ps_lam_at z1 f1)) meet_r)).
      (* the three hypotheses, reindexed along [k] *)
      assert (hk : forall (A' : C) (k : hom A' A),
                 rx k γ ≤ per_at ρZ (cat_comp k z1) (cat_comp k z2)
                          ⊓ per_at eqE (cat_comp k f1) (cat_comp k f2)
                          ⊓ per_at ps_lam_eq (cat_comp k z1) (cat_comp k f1)).
      { intros A' k. apply hpo_meet_intro; [apply hpo_meet_intro |].
        - exact (le_trans (hd_rx_mono D k hz) (fst (per_at_rx tz PB D _ k _ _))).
        - exact (le_trans (hd_rx_mono D k (le_trans hE meet_r)) (fst (per_at_rx tz PB D _ k _ _))).
        - exact (le_trans (hd_rx_mono D k hl) (fst (per_at_rx tz PB D _ k _ _))). }
      refine (le_trans _ (snd (ps_lam_at z2 f2))).
      apply hpo_meet_intro; [apply hpo_meet_intro |].
      + exact (le_trans hz (per_refl_r tz PB D hZ _ _)).
      + exact (le_trans hE (ps_fun_law_eq tz PB D T X Y _ _)).
      + apply ps_lam_eq_intro; intros A' k x y.
        * (* [φ] at [z₂], then at [z₁], then membership in [f₁], then in [f₂] *)
          refine (le_trans _ (ps_exp_eq_elim_l tz PB D T X Y _ _ x y)).
          apply hpo_meet_intro; [exact (le_trans meet_l (le_trans (hk _ k) (le_trans meet_l meet_r))) |].
          refine (le_trans _ (ps_lam_eq_elim_l _ _ x y)).
          apply hpo_meet_intro; [exact (le_trans meet_l (le_trans (hk _ k) meet_r)) |].
          refine (le_trans _ (ps_lam_move x _ _ y)).
          refine (hpo_meet_intro _ _ _ _ meet_r).
          refine (le_trans meet_l (le_trans (hk _ k) (le_trans meet_l _))).
          exact (le_trans meet_l (per_sym tz PB D hZ _ _)).
        * refine (le_trans _ (ps_lam_move x _ _ y)).
          apply hpo_meet_intro; [exact (le_trans meet_l (le_trans (hk _ k) (le_trans meet_l meet_l))) |].
          refine (le_trans _ (ps_lam_eq_elim_r _ _ x y)).
          apply hpo_meet_intro; [exact (le_trans meet_l (le_trans (hk _ k) meet_r)) |].
          refine (le_trans _ (ps_exp_eq_elim_r tz PB D T X Y _ _ x y)).
          exact (hpo_meet_intro _ _ _ (le_trans meet_l (le_trans (hk _ k) (le_trans meet_l meet_r))) meet_r).
    - intros A z f1 f2.
      set (γ := per_at ps_lam_rel z f1 ⊓ per_at ps_lam_rel z f2).
      assert (hk : forall (A' : C) (k : hom A' A),
                 rx k γ ≤ per_at ps_lam_eq (cat_comp k z) (cat_comp k f1)
                          ⊓ per_at ps_lam_eq (cat_comp k z) (cat_comp k f2)).
      { intros A' k. refine (le_trans (hd_rx_meet_le D k _ _) (hpo_meet_mono _ _)).
        - exact (le_trans (hd_rx_mono D k (le_trans (fst (ps_lam_at z f1)) meet_r))
                   (fst (per_at_rx tz PB D _ k _ _))).
        - exact (le_trans (hd_rx_mono D k (le_trans (fst (ps_lam_at z f2)) meet_r))
                   (fst (per_at_rx tz PB D _ k _ _))). }
      refine (le_trans _ (snd (ps_exp_rel_at tz PB D T X Y _ _))).
      apply hpo_meet_intro;
        [exact (le_trans meet_l (le_trans (fst (ps_lam_at z f1)) (le_trans meet_l meet_r))) |].
      apply (ps_exp_eq_intro tz PB D T X Y); intros A' k x y.
      + refine (le_trans _ (ps_lam_eq_elim_l _ _ x y)).
        apply hpo_meet_intro; [exact (le_trans meet_l (le_trans (hk _ k) meet_r)) |].
        refine (le_trans _ (ps_lam_eq_elim_r _ _ x y)).
        exact (hpo_meet_mono (le_trans (hk _ k) meet_l) (le_refl _)).
      + refine (le_trans _ (ps_lam_eq_elim_l _ _ x y)).
        apply hpo_meet_intro; [exact (le_trans meet_l (le_trans (hk _ k) meet_l)) |].
        refine (le_trans _ (ps_lam_eq_elim_r _ _ x y)).
        exact (hpo_meet_mono (le_trans (hk _ k) meet_r) (le_refl _)).
    - intros A z.
      exact (le_trans (ps_lam_image_rel_at z) (ex_intro_at tz PB D ps_lam_rel z (cat_comp z img))).
  Qed.

  (** UniMath's [lam_partial_setoid]. *)
  Definition ps_lam : PsMor Z E := Build_PsMorphism tz PB (ex0 := ex0) Z E ps_lam_rel ispsm_ps_lam.

End Lam.

(** * 4. Examples *)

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

  (** Abstraction goes into the partial setoid of functions, and its
      relation is [ps_lam_rel]. *)
  Example ps_lam_rel_unfold
    : psm_rel tz PB (ps_lam tz PB D T X Y Z φ)
      = ps_lam_rel tz PB D T X Y Z φ
    := idpath.

End Examples.
