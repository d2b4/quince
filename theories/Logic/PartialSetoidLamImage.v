(** The image of a morphism into the partial setoid of functions, in a
    first-order hyperdoctrine with power objects. A morphism
    [φ : X × Z -> Y] of partial setoids sends each [z] to the relation
    [{(x, y) | φ((x, z), y)}], a point of the power object [ℙ(X × Y)]
    given by comprehension ([ps_lam_image]). Membership in it is [φ]
    itself ([ps_lam_image_in]), and at a defined [z] it is a functional
    relation ([ps_lam_image_law]): each of its laws is a law of the
    morphism [φ].

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.ExponentialLam,
    section 3 ([lam_image_form], [lam_image_form_eq],
    [is_function_lam_image_form]; the file names no author), into the
    Coq-HoTT foundation, over the first-order hyperdoctrines of
    [Logic/Hyperdoctrine] with the power objects of [Logic/Tripos], as
    [Logic/PartialSetoidExpPer] is. UniMath's image formula lives over
    [(X × Y) × (1 × Z)] and is an equation of formulas; here it lives
    over [Z × (X × Y)], and [ps_lam_image_in] is the two inclusions
    given by the comprehension laws [tp_le_compr] and [tp_compr_le].
    UniMath proves the image a functional relation for a variable [z]
    of [Z] with [z ~ z]; here at every term [z] with [z ~ z] as the
    hypothesis. [ps_xz_at] is original.

    Contents:
    1. Products at pairs
    2. The image of a morphism
    3. The image is a functional relation
    4. Examples

    Layer: Logic.
    Dependencies: PartialSetoidExpPer, PartialSetoidFunRel,
    PartialSetoidMorphism, PartialSetoid, Tripos, HyperdoctrineLaws,
    Hyperdoctrine, HeytingPreorder, FinitePowers, ExtensionSquare,
    Subobject; Categories Category, Terminal, BinProduct; Hierarchy
    Operations, Notations, Orders; HoTT Basics.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category Terminal BinProduct.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine HyperdoctrineLaws Tripos
  PartialSetoid PartialSetoidMorphism PartialSetoidFunRel PartialSetoidExpPer.

Local Open Scope hierarchy_scope.

Section LamImage.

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
  Local Notation ex := (ex0 _ _).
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

  Local Instance hd_heyting_fibre_psli (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  Local Definition pair_pr2_comp_li {A B B' E : C} (u : hom A B) (v : hom A B') (g : hom B' E)
    : cat_comp (pair u v) (cat_comp pr2 g) = cat_comp v g
    := assoc _ _ _ @ ap (fun h => cat_comp h g) (pbpair_pr2 tz PB u v).

  (** * 1. Products at pairs *)

  (** [(x, z) ~ (x', z')] in the product partial setoid is
      [x ~ x' ⊓ z ~ z']. *)
  Lemma ps_xz_at (X Z : PS) {A : C} (x x' : hom A (ob X)) (z z' : hom A (ob Z))
    : (per_at (rel (prod_partial_setoid tz PB D X Z)) (pair x z) (pair x' z')
       ≤ per_at (rel X) x x' ⊓ per_at (rel Z) z z')
      * (per_at (rel X) x x' ⊓ per_at (rel Z) z z'
         ≤ per_at (rel (prod_partial_setoid tz PB D X Z)) (pair x z) (pair x' z')).
  Proof.
    pose (PP := per_at_prod_per tz PB D (rel X) (rel Z) (pair x z) (pair x' z')).
    split.
    - refine (le_trans (fst PP) (hpo_meet_mono _ _)).
      + exact (per_at_path tz PB D _ (pbpair_pr1 tz PB _ _) (pbpair_pr1 tz PB _ _)).
      + exact (per_at_path tz PB D _ (pbpair_pr2 tz PB _ _) (pbpair_pr2 tz PB _ _)).
    - refine (le_trans (hpo_meet_mono _ _) (snd PP)).
      + exact (per_at_path tz PB D _ (pbpair_pr1 tz PB _ _)^ (pbpair_pr1 tz PB _ _)^).
      + exact (per_at_path tz PB D _ (pbpair_pr2 tz PB _ _)^ (pbpair_pr2 tz PB _ _)^).
  Qed.

  Context (T : PowerObjects (pbprod_binproduct tz PB) rx0) (X Y Z : PS)
    (φ : PsMor (prod_partial_setoid tz PB D X Z) Y).

  Local Notation XY := (prod (ob X) (ob Y)).
  Local Notation Pw := (tp_pow T XY).
  Local Notation ρX := (rel X).
  Local Notation ρZ := (rel Z).
  Local Notation hZ := (ps_isper tz PB Z).
  Local Notation φa := (per_at (psm_rel tz PB φ)).
  Local Notation mem := (ps_exp_in tz PB T X Y).
  Local Notation law := (ps_fun_law tz PB (imp0 := imp0) (ex0 := ex0) (all0 := all0) T X Y).

  (** * 2. The image of a morphism *)

  (** UniMath's [lam_image_form]: [φ((x, z), y)], over [Z × (X × Y)]. *)
  Definition ps_lam_image_rel : P (prod (ob Z) XY)
    := φa (pair (cat_comp pr2 pr1) pr1) (cat_comp pr2 pr2).

  (** The point [z ↦ {(x, y) | φ((x, z), y)}] of [ℙ(X × Y)]. *)
  Definition ps_lam_image : hom (ob Z) Pw := tp_compr T ps_lam_image_rel.

  (** UniMath's [lam_image_form_eq], both ways. *)
  Lemma ps_lam_image_in {A : C} (z : hom A (ob Z)) (x : hom A (ob X)) (y : hom A (ob Y))
    : (φa (pair x z) y ≤ mem (cat_comp z ps_lam_image) x y)
      * (mem (cat_comp z ps_lam_image) x y ≤ φa (pair x z) y).
  Proof.
    pose (t := pair z (pair x y)).
    pose (ht := hd_times (pbprod_binproduct tz PB) XY ps_lam_image).
    assert (e : pair (cat_comp z ps_lam_image) (pair x y) = cat_comp t ht).
    { refine (_ @ pbpair_eta tz PB (cat_comp t ht)). apply ap011.
      - exact ((ap (fun h => cat_comp h _) (pbpair_pr1 tz PB z _))^ @ (assoc _ _ _)^
               @ ap (cat_comp t) (hd_times_pr1 (pbprod_binproduct tz PB) XY ps_lam_image)^ @ assoc _ _ _).
      - exact ((pbpair_pr2 tz PB z _)^ @ ap (cat_comp t) (hd_times_pr2 (pbprod_binproduct tz PB) XY ps_lam_image)^
               @ assoc _ _ _). }
    assert (ea : cat_comp t (pair (cat_comp pr2 pr1) pr1) = pair x z).
    { exact (pbpair_comp tz PB t _ _
             @ ap011 pair (pair_pr2_comp_li z _ pr1 @ pbpair_pr1 tz PB x y) (pbpair_pr1 tz PB z _)). }
    pose (ey := pair_pr2_comp_li z (pair x y) pr2 @ pbpair_pr2 tz PB x y).
    pose (ec := hd_rx_path_comp D e (tp_mem T XY)).
    split.
    - refine (le_trans (snd (along _ t ea ey)) _).
      exact (le_trans (hd_rx_mono D t (tp_le_compr T ps_lam_image_rel)) (snd ec)).
    - refine (le_trans (fst ec) _).
      exact (le_trans (hd_rx_mono D t (tp_compr_le T ps_lam_image_rel)) (fst (along _ t ea ey))).
  Qed.

  (** * 3. The image is a functional relation *)

  (** UniMath's [is_function_lam_image_form]: at a defined [z], the
      image is a functional relation. *)
  Theorem ps_lam_image_law {A : C} (z : hom A (ob Z))
    : per_at ρZ z z ≤ rx (cat_comp z ps_lam_image) law.
  Proof.
    (* the context gives [g ; z ~ g ; z]; membership is [φ] at [g ; z] *)
    assert (hg : forall (A' : C) (g : hom A' A),
               rx g (per_at ρZ z z) ≤ per_at ρZ (cat_comp g z) (cat_comp g z))
      by (intros A' g; exact (fst (per_at_rx tz PB D ρZ g z z))).
    assert (hin : forall (A' : C) (g : hom A' A) x y, mem (cat_comp g (cat_comp z ps_lam_image)) x y
                                                    ≤ φa (pair x (cat_comp g z)) y).
    { intros A' g x y. exact (le_trans (ps_exp_in_path tz PB D T X Y (assoc _ _ _) idpath idpath)
                                (snd (ps_lam_image_in _ x y))). }
    assert (hout : forall (A' : C) (g : hom A' A) x y, φa (pair x (cat_comp g z)) y
                                                     ≤ mem (cat_comp g (cat_comp z ps_lam_image)) x y).
    { intros A' g x y. exact (le_trans (fst (ps_lam_image_in _ x y))
                                (ps_exp_in_path tz PB D T X Y (assoc _ _ _)^ idpath idpath)). }
    apply (ps_fun_intro tz PB D T X Y); intros A' g.
    - intros x y.
      refine (le_trans meet_r (le_trans (hin _ g x y) _)).
      refine (le_trans (psm_dom_defined tz PB D φ _ y) _).
      exact (le_trans (fst (ps_xz_at X Z x x _ _)) meet_l).
    - intros x y.
      exact (le_trans meet_r (le_trans (hin _ g x y) (psm_cod_defined tz PB D φ _ y))).
    - intros x x' y y'.
      refine (le_trans _ (le_trans (psm_eq_defined tz PB D φ (pair x (cat_comp g z))
                                      (pair x' (cat_comp g z)) y y') (hout _ g x' y'))).
      apply hpo_meet_intro; [apply hpo_meet_intro |].
      + refine (le_trans _ (snd (ps_xz_at X Z x x' _ _))).
        exact (hpo_meet_intro _ _ _ (le_trans meet_r (le_trans meet_l meet_l)) (le_trans meet_l (hg _ g))).
      + exact (le_trans meet_r (le_trans meet_l meet_r)).
      + exact (le_trans meet_r (le_trans meet_r (hin _ g x y))).
    - intros x y y'.
      refine (le_trans meet_r (le_trans (hpo_meet_mono (hin _ g x y) (hin _ g x y')) _)).
      exact (psm_unique_im tz PB D φ _ y y').
    - intros x.
      refine (le_trans (hpo_meet_intro _ _ _ meet_r (le_trans meet_l (hg _ g))) _).
      refine (le_trans (snd (ps_xz_at X Z x x _ _)) _).
      refine (le_trans (psm_hom_exists tz PB D φ _) (hd_ex_mono D _)).
      refine (le_trans (per_at_path tz PB D _ (pbpair_comp tz PB pr1 x (cat_comp g z)) idpath) _).
      refine (le_trans (fst (ps_lam_image_in _ _ _)) _).
      exact (ps_exp_in_path tz PB D T X Y ((assoc _ _ _)^ @ ap (cat_comp pr1) (assoc _ _ _)^)
               idpath idpath).
  Qed.

End LamImage.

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

  (** The image is the comprehension of [φ((x, z), y)]. *)
  Example ps_lam_image_unfold
    : ps_lam_image tz PB D T X Y Z φ = tp_compr T (ps_lam_image_rel tz PB D X Y Z φ)
    := idpath.

End Examples.
