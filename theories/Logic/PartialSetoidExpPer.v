(** The partial setoid of functions between partial setoids, in a
    first-order hyperdoctrine with power objects. Its carrier is the
    power object [ℙ(X × Y)], and [f ~ g] holds when [f] is a functional
    relation ([ps_fun_law] of [Logic/PartialSetoidFunRel]) and
    [(x, y) ∈ f ⇔ (x, y) ∈ g] for all [x] and [y] ([ps_exp_eq]). Being
    a functional relation passes along pointwise equality
    ([ps_fun_law_eq]), so the relation is symmetric and transitive
    ([isper_ps_exp]), and [ps_exp] is a partial setoid, whose defined
    elements are the functional relations.

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.ExponentialPER,
    sections 3 to 5 ([exp_partial_setoid_eq],
    [from_exp_partial_setoid_eq], [exp_partial_setoid_eq_refl],
    [exp_partial_setoid_eq_sym], [exp_partial_setoid_eq_trans],
    [exp_partial_setoid_eq_is_function],
    [exp_partial_setoid_per_form], [exp_partial_setoid_per_axioms],
    [exp_partial_setoid], [eq_in_exp_partial_setoid],
    [from_eq_in_exp_partial_setoid]; the file names no author), into the
    Coq-HoTT foundation, over the first-order hyperdoctrines of
    [Logic/Hyperdoctrine] with the power objects of [Logic/Tripos], as
    [Logic/PartialSetoidFunRel] is. UniMath's pointwise equality
    quantifies over [x] and [y] in turn; here once over [X × Y].

    Contents:
    1. Pointwise equality
    2. Functional relations along pointwise equality
    3. The partial setoid of functions
    4. Examples

    Layer: Logic.
    Dependencies: PartialSetoidFunRel, PartialSetoidMorphism,
    PartialSetoid, HyperdoctrineIff, Tripos, HyperdoctrineLaws,
    Hyperdoctrine, HeytingPreorder, FinitePowers, ExtensionSquare,
    Subobject; Categories Category, Terminal, BinProduct; Hierarchy
    Operations, Notations, Orders; HoTT Basics.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category Terminal BinProduct.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine HyperdoctrineLaws Tripos
  HyperdoctrineIff PartialSetoid PartialSetoidMorphism PartialSetoidFunRel.

Local Open Scope hierarchy_scope.

Section ExpPer.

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
  Local Notation imp := (imp0 _).
  Local Notation ex := (ex0 _ _).
  Local Notation all := (all0 _ _).
  Local Notation iff := (hd_iff (imp0 := imp0)).
  Local Notation pr1 := (pbpr1 tz PB).
  Local Notation pr2 := (pbpr2 tz PB).
  Local Notation pair := (pbpair tz PB).
  Local Notation prod := (pbprod_ob tz PB).
  Local Notation per_at := (per_at tz PB (rx0 := rx0)).
  Local Notation PS := (PartialSetoid tz PB (rx0 := rx0)).
  Local Notation ob := (ps_ob tz PB).
  Local Notation rel := (ps_rel tz PB).
  Local Notation along := (per_at_along tz PB D).

  Local Instance hd_heyting_fibre_psep (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  Local Definition pair_pr1_comp_ep {A B B' E : C} (u : hom A B) (v : hom A B') (g : hom B E)
    : cat_comp (pair u v) (cat_comp pr1 g) = cat_comp u g
    := assoc _ _ _ @ ap (fun h => cat_comp h g) (pbpair_pr1 tz PB u v).

  Local Definition pair_pr2_comp_ep {A B B' E : C} (u : hom A B) (v : hom A B') (g : hom B' E)
    : cat_comp (pair u v) (cat_comp pr2 g) = cat_comp v g
    := assoc _ _ _ @ ap (fun h => cat_comp h g) (pbpair_pr2 tz PB u v).

  Context (T : PowerObjects (pbprod_binproduct tz PB) rx0) (X Y : PS).

  Local Notation XY := (prod (ob X) (ob Y)).
  Local Notation Pw := (tp_pow T XY).
  Local Notation ρX := (rel X).
  Local Notation ρY := (rel Y).
  Local Notation mem := (ps_exp_in tz PB T X Y).
  Local Notation memA := (ps_exp_in_along tz PB D T X Y).
  Local Notation law := (ps_fun_law tz PB (imp0 := imp0) (ex0 := ex0) (all0 := all0) T X Y).

  (** * 1. Pointwise equality *)

  (** UniMath's [exp_partial_setoid_eq]: [∀(x, y). (x, y) ∈ f ⇔ (x, y) ∈ g],
      over [ℙ(X × Y) × ℙ(X × Y)]. *)
  Definition ps_exp_eq : P (prod Pw Pw)
    := all (iff (mem (cat_comp pr1 pr1) (cat_comp pr2 pr1) (cat_comp pr2 pr2))
                (mem (cat_comp pr1 pr2) (cat_comp pr2 pr1) (cat_comp pr2 pr2))).

  Lemma ps_exp_eq_iff {A : C} (f g : hom A Pw) (x : hom A (ob X)) (y : hom A (ob Y))
    : per_at ps_exp_eq f g ≤ iff (mem f x y) (mem g x y).
  Proof.
    pose (s := pair (pair f g) (pair x y)).
    pose (ex1 := pair_pr2_comp_ep (pair f g) (pair x y) pr1 @ pbpair_pr1 tz PB x y).
    pose (ey := pair_pr2_comp_ep (pair f g) (pair x y) pr2 @ pbpair_pr2 tz PB x y).
    pose (ef := pair_pr1_comp_ep (pair f g) (pair x y) pr1 @ pbpair_pr1 tz PB f g).
    pose (eg := pair_pr1_comp_ep (pair f g) (pair x y) pr2 @ pbpair_pr2 tz PB f g).
    refine (le_trans (all_elim_along tz PB D _ (pair f g) (pair x y)) (le_trans (fst (hd_rx_iff D s _ _)) _)).
    apply hpo_meet_mono; apply hpo_imp_mono.
    - exact (snd (memA s ef ex1 ey)).
    - exact (fst (memA s eg ex1 ey)).
    - exact (snd (memA s eg ex1 ey)).
    - exact (fst (memA s ef ex1 ey)).
  Qed.

  (** UniMath's [from_exp_partial_setoid_eq], both ways. *)
  Lemma ps_exp_eq_elim_l {A : C} (f g : hom A Pw) (x : hom A (ob X)) (y : hom A (ob Y))
    : per_at ps_exp_eq f g ⊓ mem f x y ≤ mem g x y.
  Proof. exact (le_trans (hpo_meet_mono (ps_exp_eq_iff f g x y) (le_refl _)) (hd_iff_elim_l D _ _)). Qed.

  Lemma ps_exp_eq_elim_r {A : C} (f g : hom A Pw) (x : hom A (ob X)) (y : hom A (ob Y))
    : per_at ps_exp_eq f g ⊓ mem g x y ≤ mem f x y.
  Proof. exact (le_trans (hpo_meet_mono (ps_exp_eq_iff f g x y) (le_refl _)) (hd_iff_elim_r D _ _)). Qed.

  (** Pointwise equality, proved at every term over every context. *)
  Lemma ps_exp_eq_intro {A : C} (f g : hom A Pw) (γ : P A)
    (h1 : forall (A' : C) (k : hom A' A) (x : hom A' (ob X)) (y : hom A' (ob Y)),
          rx k γ ⊓ mem (cat_comp k f) x y ≤ mem (cat_comp k g) x y)
    (h2 : forall (A' : C) (k : hom A' A) (x : hom A' (ob X)) (y : hom A' (ob Y)),
          rx k γ ⊓ mem (cat_comp k g) x y ≤ mem (cat_comp k f) x y)
    : γ ≤ per_at ps_exp_eq f g.
  Proof.
    apply (all_intro_along tz PB D).
    pose (p1 := pr1 : hom (prod A XY) A).
    pose (p2 := pr2 : hom (prod A XY) XY).
    pose (s := pair (cat_comp p1 (pair f g)) p2).
    pose (ex1 := pair_pr2_comp_ep (cat_comp p1 (pair f g)) p2 (pr1 : hom XY (ob X))).
    pose (ey := pair_pr2_comp_ep (cat_comp p1 (pair f g)) p2 (pr2 : hom XY (ob Y))).
    pose (ef := pair_pr1_comp_ep (cat_comp p1 (pair f g)) p2 (pr1 : hom (prod Pw Pw) Pw) @ (assoc _ _ _)^
                @ ap (cat_comp p1) (pbpair_pr1 tz PB f g)).
    pose (eg := pair_pr1_comp_ep (cat_comp p1 (pair f g)) p2 (pr2 : hom (prod Pw Pw) Pw) @ (assoc _ _ _)^
                @ ap (cat_comp p1) (pbpair_pr2 tz PB f g)).
    refine (le_trans _ (snd (hd_rx_iff D s _ _))).
    apply hpo_meet_intro; apply hpo_imp_adj.
    - refine (le_trans (hpo_meet_mono (le_refl _) (fst (memA s ef ex1 ey)))
                (le_trans (h1 _ p1 _ _) (snd (memA s eg ex1 ey)))).
    - refine (le_trans (hpo_meet_mono (le_refl _) (fst (memA s eg ex1 ey)))
                (le_trans (h2 _ p1 _ _) (snd (memA s ef ex1 ey)))).
  Qed.

  (** Reindexing pointwise equality along [k]. *)
  Local Lemma eq_rx {A' A : C} (k : hom A' A) (f g : hom A Pw)
    : rx k (per_at ps_exp_eq f g) ≤ per_at ps_exp_eq (cat_comp k f) (cat_comp k g).
  Proof. exact (fst (per_at_rx tz PB D _ k f g)). Qed.

  (** UniMath's [exp_partial_setoid_eq_refl]. *)
  Lemma ps_exp_eq_refl {A : C} (f : hom A Pw) (γ : P A) : γ ≤ per_at ps_exp_eq f f.
  Proof. apply ps_exp_eq_intro; intros; exact meet_r. Qed.

  (** UniMath's [exp_partial_setoid_eq_sym]. *)
  Lemma ps_exp_eq_sym {A : C} (f g : hom A Pw) : per_at ps_exp_eq f g ≤ per_at ps_exp_eq g f.
  Proof.
    apply ps_exp_eq_intro; intros A' k x y.
    - exact (le_trans (hpo_meet_mono (eq_rx k f g) (le_refl _)) (ps_exp_eq_elim_r _ _ x y)).
    - exact (le_trans (hpo_meet_mono (eq_rx k f g) (le_refl _)) (ps_exp_eq_elim_l _ _ x y)).
  Qed.

  (** UniMath's [exp_partial_setoid_eq_trans]. *)
  Lemma ps_exp_eq_trans {A : C} (f g h : hom A Pw)
    : per_at ps_exp_eq f g ⊓ per_at ps_exp_eq g h ≤ per_at ps_exp_eq f h.
  Proof.
    apply ps_exp_eq_intro; intros A' k x y;
      refine (le_trans (hpo_meet_mono (hd_rx_meet_le D k _ _) (le_refl _)) _);
      refine (le_trans (hpo_meet_mono (hpo_meet_mono (eq_rx k _ _) (eq_rx k _ _)) (le_refl _)) _).
    - refine (le_trans (hpo_meet_intro _ _ _ (le_trans meet_l meet_r) _) (ps_exp_eq_elim_l _ _ x y)).
      exact (le_trans (hpo_meet_mono meet_l (le_refl _)) (ps_exp_eq_elim_l _ _ x y)).
    - refine (le_trans (hpo_meet_intro _ _ _ (le_trans meet_l meet_l) _) (ps_exp_eq_elim_r _ _ x y)).
      exact (le_trans (hpo_meet_mono meet_r (le_refl _)) (ps_exp_eq_elim_r _ _ x y)).
  Qed.

  (** * 2. Functional relations along pointwise equality *)

  (** UniMath's [exp_partial_setoid_eq_is_function]: each law for [g]
      reads its memberships in [g] as memberships in [f], uses the law
      for [f], and reads the result back in [g]. *)
  Theorem ps_fun_law_eq {A : C} (f g : hom A Pw)
    : rx f law ⊓ per_at ps_exp_eq f g ≤ rx g law.
  Proof.
    set (γ := rx f law ⊓ per_at ps_exp_eq f g).
    assert (hk : forall (A' : C) (k : hom A' A),
               rx k γ ≤ rx (cat_comp k f) law ⊓ per_at ps_exp_eq (cat_comp k f) (cat_comp k g)).
    { intros A' k. refine (le_trans (hd_rx_meet_le D k _ _) (hpo_meet_mono _ (eq_rx k f g))).
      exact (snd (hd_rx_path_comp D idpath _)). }
    (* a membership in [k ; g] is one in [k ; f] *)
    assert (hm : forall (A' : C) (k : hom A' A) (x : hom A' (ob X)) (y : hom A' (ob Y)),
               rx k γ ⊓ mem (cat_comp k g) x y ≤ mem (cat_comp k f) x y).
    { intros A' k x y.
      exact (le_trans (hpo_meet_mono (le_trans (hk _ k) meet_r) (le_refl _)) (ps_exp_eq_elim_r _ _ x y)). }
    apply (ps_fun_intro tz PB D T X Y); intros A' k.
    - intros x y.
      refine (le_trans _ (ps_fun_dom_defined tz PB D T X Y (cat_comp k f) x y)).
      exact (hpo_meet_intro _ _ _ (le_trans meet_l (le_trans (hk _ k) meet_l)) (hm _ k x y)).
    - intros x y.
      refine (le_trans _ (ps_fun_cod_defined tz PB D T X Y (cat_comp k f) x y)).
      exact (hpo_meet_intro _ _ _ (le_trans meet_l (le_trans (hk _ k) meet_l)) (hm _ k x y)).
    - intros x x' y y'.
      refine (le_trans _ (ps_exp_eq_elim_l _ _ x' y')).
      apply hpo_meet_intro; [exact (le_trans meet_l (le_trans (hk _ k) meet_r)) |].
      refine (le_trans _ (ps_fun_eq_defined tz PB D T X Y (cat_comp k f) x x' y y')).
      apply hpo_meet_intro; [exact (le_trans meet_l (le_trans (hk _ k) meet_l)) |].
      apply hpo_meet_intro; [exact (le_trans meet_r meet_l) |].
      exact (le_trans (hpo_meet_mono (le_refl _) meet_r) (hm _ k x y)).
    - intros x y y'.
      refine (le_trans _ (ps_fun_unique_im tz PB D T X Y (cat_comp k f) x y y')).
      apply hpo_meet_intro; [exact (le_trans meet_l (le_trans (hk _ k) meet_l)) |].
      apply hpo_meet_intro.
      + exact (le_trans (hpo_meet_mono (le_refl _) meet_l) (hm _ k x y)).
      + exact (le_trans (hpo_meet_mono (le_refl _) meet_r) (hm _ k x y')).
    - intro x.
      refine (le_trans (hpo_meet_intro _ _ _ (le_trans meet_l (le_trans (hk _ k) meet_r))
                          (le_trans (hpo_meet_mono (le_trans (hk _ k) meet_l) (le_refl _))
                             (ps_fun_im_exists tz PB D T X Y (cat_comp k f) x))) _).
      refine (le_trans (hd_ex_frobenius D _ _) (hd_ex_mono D _)).
      refine (le_trans (hpo_meet_mono (eq_rx pr1 _ _) (le_refl _)) _).
      exact (ps_exp_eq_elim_l _ _ _ _).
  Qed.

  (** * 3. The partial setoid of functions *)

  (** UniMath's [exp_partial_setoid_per_form]: [f ~ g] when [f] is a
      functional relation and [f] and [g] are pointwise equal. *)
  Definition ps_exp_rel : P (prod Pw Pw) := rx pr1 law ⊓ ps_exp_eq.

  (** UniMath's [eq_in_exp_partial_setoid] and
      [from_eq_in_exp_partial_setoid]. *)
  Lemma ps_exp_rel_at {A : C} (f g : hom A Pw)
    : (per_at ps_exp_rel f g ≤ rx f law ⊓ per_at ps_exp_eq f g)
      * (rx f law ⊓ per_at ps_exp_eq f g ≤ per_at ps_exp_rel f g).
  Proof.
    pose (e := hd_rx_path_comp D (pbpair_pr1 tz PB f g)^ law).
    split.
    - exact (le_trans (hd_rx_meet_le D _ _ _) (hpo_meet_mono (snd e) (le_refl _))).
    - exact (le_trans (hpo_meet_mono (fst e) (le_refl _)) (hd_rx_meet D _ _ _)).
  Qed.

  Lemma ps_exp_rel_sym {A : C} (f g : hom A Pw) : per_at ps_exp_rel f g ≤ per_at ps_exp_rel g f.
  Proof.
    refine (le_trans (fst (ps_exp_rel_at f g)) (le_trans _ (snd (ps_exp_rel_at g f)))).
    exact (hpo_meet_intro _ _ _ (ps_fun_law_eq f g) (le_trans meet_r (ps_exp_eq_sym f g))).
  Qed.

  Lemma ps_exp_rel_trans {A : C} (f g h : hom A Pw)
    : per_at ps_exp_rel f g ⊓ per_at ps_exp_rel g h ≤ per_at ps_exp_rel f h.
  Proof.
    refine (le_trans (hpo_meet_mono (fst (ps_exp_rel_at f g)) (fst (ps_exp_rel_at g h)))
              (le_trans _ (snd (ps_exp_rel_at f h)))).
    apply hpo_meet_intro; [exact (le_trans meet_l meet_l) |].
    exact (le_trans (hpo_meet_mono meet_r meet_r) (ps_exp_eq_trans f g h)).
  Qed.

  (** UniMath's [exp_partial_setoid_per_axioms]. *)
  Theorem isper_ps_exp : IsPer tz PB (rx0 := rx0) ps_exp_rel.
  Proof. split; [exact (ps_exp_rel_sym _ _) | exact (ps_exp_rel_trans _ _ _)]. Qed.

  (** UniMath's [exp_partial_setoid]. *)
  Definition ps_exp : PS := Build_PartialSetoid tz PB (rx0 := rx0) Pw ps_exp_rel isper_ps_exp.

End ExpPer.

(** * 4. Examples *)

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
    (T : PowerObjects (pbprod_binproduct tz PB) rx0) (X Y : PartialSetoid tz PB (rx0 := rx0)).

  (** The carrier of the partial setoid of functions is the power
      object of [X × Y], and its relation is [ps_exp_rel]. *)
  Example ps_exp_ob
    : ps_ob tz PB (ps_exp tz PB D T X Y) = tp_pow T (pbprod_ob tz PB (ps_ob tz PB X) (ps_ob tz PB Y))
    := idpath.

  Example ps_exp_rel_unfold
    : ps_rel tz PB (ps_exp tz PB D T X Y)
      = ps_exp_rel tz PB (imp0 := imp0) (ex0 := ex0) (all0 := all0) T X Y
    := idpath.

End Examples.
