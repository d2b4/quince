(** The evaluation morphism of partial setoids, in a first-order
    hyperdoctrine with power objects. For partial setoids [X] and [Y],
    evaluation goes from the product of [X] and the partial setoid of
    functions [ps_exp X Y] of [Logic/PartialSetoidExpPer] to [Y]: it
    relates [(x, f)] to [y] when [f] is a functional relation and
    [(x, y) ∈ f] ([ps_eval_rel]). Each law of a morphism is a law of
    the functional relation [f] ([ps_fun_dom_defined] to
    [ps_fun_im_exists] of [Logic/PartialSetoidFunRel]); the law for
    equal arguments also moves [f] along pointwise equality
    ([ps_fun_law_eq], [ps_exp_eq_elim_l]). So [ps_eval] is a morphism
    of partial setoids.

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.ExponentialEval,
    sections 1 to 3 ([eval_partial_setoid_form],
    [eval_partial_setoid_laws], [eval_partial_setoid]; the file names
    no author), into the Coq-HoTT foundation, over the first-order
    hyperdoctrines of [Logic/Hyperdoctrine] with the power objects of
    [Logic/Tripos], as [Logic/PartialSetoidExpPer] is. UniMath proves
    the laws in the internal language; here they hold at every context
    ([ispsm_of_at] of [Logic/PartialSetoidCompose]), read through
    [ps_eval_at], which is original.

    Contents:
    1. The relation of evaluation
    2. The laws of evaluation
    3. Examples

    Layer: Logic.
    Dependencies: PartialSetoidExpPer, PartialSetoidFunRel,
    PartialSetoidProduct, PartialSetoidCompose, PartialSetoidMorphism,
    PartialSetoid, Tripos, HyperdoctrineLaws, Hyperdoctrine,
    HeytingPreorder, FinitePowers, ExtensionSquare, Subobject;
    Categories Category, Terminal, BinProduct; Hierarchy Operations,
    Notations, Orders; HoTT Basics.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category Terminal BinProduct.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine HyperdoctrineLaws Tripos
  PartialSetoid PartialSetoidMorphism PartialSetoidCompose PartialSetoidProduct PartialSetoidFunRel
  PartialSetoidExpPer.

Local Open Scope hierarchy_scope.

Section ExpEval.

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
  Local Notation PsMor := (PsMorphism tz PB (ex0 := ex0)).
  Local Notation ob := (ps_ob tz PB).
  Local Notation rel := (ps_rel tz PB).

  Local Instance hd_heyting_fibre_pse (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  Local Definition pair_pr1_comp_ee {A B B' E : C} (u : hom A B) (v : hom A B') (g : hom B E)
    : cat_comp (pair u v) (cat_comp pr1 g) = cat_comp u g
    := assoc _ _ _ @ ap (fun h => cat_comp h g) (pbpair_pr1 tz PB u v).

  Context (T : PowerObjects (pbprod_binproduct tz PB) rx0) (X Y : PS).

  Local Notation Pw := (tp_pow T (prod (ob X) (ob Y))).
  Local Notation E := (ps_exp tz PB D T X Y).
  Local Notation XE := (prod_partial_setoid tz PB D X E).
  Local Notation PP := (per_at_prod_per tz PB D (rel X) (rel E)).
  Local Notation mem := (ps_exp_in tz PB T X Y).
  Local Notation memA := (ps_exp_in_along tz PB D T X Y).
  Local Notation law := (ps_fun_law tz PB (imp0 := imp0) (ex0 := ex0) (all0 := all0) T X Y).

  (** * 1. The relation of evaluation *)

  (** UniMath's [eval_partial_setoid_form]: [((x, f), y)] are related
      when [f] is a functional relation and [(x, y) ∈ f]. *)
  Definition ps_eval_rel : P (prod (prod (ob X) Pw) (ob Y))
    := rx (cat_comp pr1 pr2) law ⊓ mem (cat_comp pr1 pr2) (cat_comp pr1 pr1) pr2.

  (** Evaluation at terms [u = (x, f)] and [y]. *)
  Lemma ps_eval_at {A : C} (u : hom A (prod (ob X) Pw)) (y : hom A (ob Y))
    : (per_at ps_eval_rel u y
       ≤ rx (cat_comp u pr2) law ⊓ mem (cat_comp u pr2) (cat_comp u pr1) y)
      * (rx (cat_comp u pr2) law ⊓ mem (cat_comp u pr2) (cat_comp u pr1) y
         ≤ per_at ps_eval_rel u y).
  Proof.
    pose (t := pair u y).
    pose (ef := pair_pr1_comp_ee u y pr2).
    pose (ex1 := pair_pr1_comp_ee u y pr1).
    pose (ey := pbpair_pr2 tz PB u y).
    pose (el := hd_rx_path_comp D ef^ law).
    split.
    - refine (le_trans (hd_rx_meet_le D t _ _) _).
      exact (hpo_meet_mono (snd el) (fst (memA t ef ex1 ey))).
    - refine (le_trans _ (hd_rx_meet D t _ _)).
      exact (hpo_meet_mono (fst el) (snd (memA t ef ex1 ey))).
  Qed.

  (** * 2. The laws of evaluation *)

  (** UniMath's [eval_partial_setoid_laws], at every context. *)
  Theorem ispsm_ps_eval : IsPsMorphism tz PB (ex0 := ex0) XE Y ps_eval_rel.
  Proof.
    apply (ispsm_of_at tz PB D).
    - intros A u y.
      refine (le_trans (fst (ps_eval_at u y)) (le_trans _ (snd (PP u u)))).
      apply hpo_meet_intro.
      + exact (ps_fun_dom_defined tz PB D T X Y _ _ _).
      + refine (le_trans _ (snd (ps_exp_rel_at tz PB D T X Y _ _))).
        exact (hpo_meet_intro _ _ _ meet_l (ps_exp_eq_refl tz PB D T X Y _ _)).
    - intros A u y.
      exact (le_trans (fst (ps_eval_at u y)) (ps_fun_cod_defined tz PB D T X Y _ _ _)).
    - intros A u1 u2 y1 y2.
      refine (le_trans (hpo_meet_mono (hpo_meet_mono (fst (PP u1 u2)) (le_refl _))
                          (fst (ps_eval_at u1 y1))) (le_trans _ (snd (ps_eval_at u2 y2)))).
      (* the pointwise equality of the two functions, and the law for the first *)
      assert (hE : per_at (rel X) (cat_comp u1 pr1) (cat_comp u2 pr1)
                     ⊓ per_at (rel E) (cat_comp u1 pr2) (cat_comp u2 pr2)
                     ⊓ per_at (rel Y) y1 y2
                     ⊓ (rx (cat_comp u1 pr2) law ⊓ mem (cat_comp u1 pr2) (cat_comp u1 pr1) y1)
                   ≤ rx (cat_comp u1 pr2) law
                     ⊓ per_at (ps_exp_eq tz PB (imp0 := imp0) (all0 := all0) T X Y)
                         (cat_comp u1 pr2) (cat_comp u2 pr2)).
      { exact (le_trans meet_l (le_trans meet_l (le_trans meet_r
                 (fst (ps_exp_rel_at tz PB D T X Y _ _))))). }
      apply hpo_meet_intro.
      + exact (le_trans hE (ps_fun_law_eq tz PB D T X Y _ _)).
      + refine (le_trans _ (ps_exp_eq_elim_l tz PB D T X Y _ _ _ _)).
        apply hpo_meet_intro; [exact (le_trans hE meet_r) |].
        refine (le_trans _ (ps_fun_eq_defined tz PB D T X Y _ _ _ _ _)).
        apply hpo_meet_intro; [exact (le_trans meet_r meet_l) |].
        apply hpo_meet_intro; [apply hpo_meet_intro |].
        * exact (le_trans meet_l (le_trans meet_l meet_l)).
        * exact (le_trans meet_l meet_r).
        * exact (le_trans meet_r meet_r).
    - intros A u y1 y2.
      refine (le_trans (hpo_meet_mono (fst (ps_eval_at u y1)) (fst (ps_eval_at u y2)))
                (le_trans _ (ps_fun_unique_im tz PB D T X Y _ _ _ _))).
      exact (hpo_meet_intro _ _ _ (le_trans meet_l meet_l) (hpo_meet_mono meet_r meet_r)).
    - intros A u.
      (* the law for [f] holds, so [x] has an image under [f] *)
      assert (hL : per_at (rel X) (cat_comp u pr1) (cat_comp u pr1)
                     ⊓ per_at (rel E) (cat_comp u pr2) (cat_comp u pr2)
                   ≤ rx (cat_comp u pr2) law).
      { exact (le_trans meet_r (le_trans (fst (ps_exp_rel_at tz PB D T X Y _ _)) meet_l)). }
      refine (le_trans (fst (PP u u)) _).
      refine (le_trans (hpo_meet_intro _ _ _ hL (le_trans (hpo_meet_intro _ _ _ hL meet_l)
                          (ps_fun_im_exists tz PB D T X Y _ _))) _).
      refine (le_trans (hd_ex_frobenius D _ _) (hd_ex_mono D _)).
      refine (le_trans _ (snd (ps_eval_at (cat_comp pr1 u) pr2))).
      apply hpo_meet_mono.
      + exact (snd (hd_rx_path_comp D (assoc _ _ _)^ law)).
      + exact (ps_exp_in_path tz PB D T X Y (assoc _ _ _) (assoc _ _ _) idpath).
  Qed.

  (** UniMath's [eval_partial_setoid]. *)
  Definition ps_eval : PsMor XE Y := Build_PsMorphism tz PB (ex0 := ex0) XE Y ps_eval_rel ispsm_ps_eval.

End ExpEval.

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
    (T : PowerObjects (pbprod_binproduct tz PB) rx0) (X Y : PartialSetoid tz PB (rx0 := rx0)).

  (** The domain of evaluation is carried by [X × ℙ(X × Y)], and its
      relation is [ps_eval_rel]. *)
  Example ps_eval_dom_ob
    : ps_ob tz PB (prod_partial_setoid tz PB D X (ps_exp tz PB D T X Y))
      = pbprod_ob tz PB (ps_ob tz PB X) (tp_pow T (pbprod_ob tz PB (ps_ob tz PB X) (ps_ob tz PB Y)))
    := idpath.

  Example ps_eval_rel_unfold
    : psm_rel tz PB (ps_eval tz PB D T X Y)
      = ps_eval_rel tz PB (imp0 := imp0) (ex0 := ex0) (all0 := all0) T X Y
    := idpath.

End Examples.
