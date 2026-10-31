(** Functional relations in a power object, in a first-order
    hyperdoctrine with power objects. For partial setoids [X] and [Y], a
    point [f] of [ℙ(X × Y)] is a functional relation when membership
    [(x, y) ∈ f] ([ps_exp_in]) satisfies the five laws of a morphism of
    partial setoids: [x ~ x] and [y ~ y] for a member, closure under
    [~] in both places, single values, and an image for every defined
    [x] ([ps_fun_law]). Each law is a predicate on [ℙ(X × Y)], a
    universal quantifier over an implication; at terms it is used by
    [ps_fun_dom_defined] to [ps_fun_im_exists], and proved by
    [ps_fun_intro] from the five laws at every term over every context.

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.ExponentialPER,
    sections 1 and 2 ([exp_partial_setoid_dom_defined_law] to
    [exp_partial_setoid_im_exists_law],
    [exp_partial_setoid_is_function], [exp_partial_setoid_dom_defined]
    to [exp_partial_setoid_im_exists]; the file names no author), after
    van Oosten, "Realizability: an introduction to its categorical
    side", the proof of Theorem 2.2.1, as UniMath cites it, into the
    Coq-HoTT foundation, over the first-order hyperdoctrines of
    [Logic/Hyperdoctrine] with the power objects of [Logic/Tripos], as
    [Logic/PartialSetoid] is. UniMath quantifies over each variable in
    turn and curries the hypotheses; here each law quantifies once over
    a product of the variables, and its hypotheses are one meet.

    Contents:
    1. Universal quantifiers at terms
    2. Membership at terms
    3. The laws of a functional relation
    4. Examples

    Layer: Logic.
    Dependencies: PartialSetoidMorphism, PartialSetoid, Tripos,
    HyperdoctrineLaws, Hyperdoctrine, HeytingPreorder, FinitePowers,
    ExtensionSquare, Subobject;
    Categories Category, Terminal, BinProduct; Hierarchy Operations,
    Notations, Orders; HoTT Basics.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category Terminal BinProduct.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine HyperdoctrineLaws Tripos
  PartialSetoid PartialSetoidMorphism.

Local Open Scope hierarchy_scope.

Section FunRel.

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
  Local Notation pr1 := (pbpr1 tz PB).
  Local Notation pr2 := (pbpr2 tz PB).
  Local Notation pair := (pbpair tz PB).
  Local Notation prod := (pbprod_ob tz PB).
  Local Notation per_at := (per_at tz PB (rx0 := rx0)).
  Local Notation PS := (PartialSetoid tz PB (rx0 := rx0)).
  Local Notation ob := (ps_ob tz PB).
  Local Notation rel := (ps_rel tz PB).
  Local Notation along := (per_at_along tz PB D).

  Local Instance hd_heyting_fibre_psfr (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  Local Definition pair_pr1_comp {A B B' E : C} (u : hom A B) (v : hom A B') (g : hom B E)
    : cat_comp (pair u v) (cat_comp pr1 g) = cat_comp u g
    := assoc _ _ _ @ ap (fun h => cat_comp h g) (pbpair_pr1 tz PB u v).

  Local Definition pair_pr2_comp {A B B' E : C} (u : hom A B) (v : hom A B') (g : hom B' E)
    : cat_comp (pair u v) (cat_comp pr2 g) = cat_comp v g
    := assoc _ _ _ @ ap (fun h => cat_comp h g) (pbpair_pr2 tz PB u v).

  (** * 1. Universal quantifiers at terms *)

  (** [s^*(∀y. θ(-, y)) ≤ θ(s, t)]. *)
  Lemma all_elim_along {A' A B : C} (θ : P (prod A B)) (s : hom A' A) (t : hom A' B)
    : rx s (all θ) ≤ per_at θ s t.
  Proof.
    refine (le_trans (fst (hd_rx_path_comp D (pbpair_pr1 tz PB s t)^ _)) _).
    exact (hd_rx_mono D _ (hd_all_counit D θ)).
  Qed.

  (** To prove [γ ≤ s^*(∀y. θ(-, y))] over [A], prove [γ ≤ θ(s, y)]
      over [A × B], at the generic [y]. *)
  Lemma all_intro_along {A B E : C} (θ : P (prod E B)) (s : hom A E) (γ : P A)
    (h : rx pr1 γ ≤ per_at θ (cat_comp pr1 s) pr2)
    : γ ≤ rx s (all θ).
  Proof.
    refine (le_trans _ (hd_all_bc D s θ)).
    apply (snd (hd_all_adj D _ _)).
    refine (le_trans h (le_trans (per_at_path tz PB D θ (hd_times_pr1 (pbprod_binproduct tz PB) B s)^
                                    (hd_times_pr2 (pbprod_binproduct tz PB) B s)^) _)).
    exact (hd_rx_path D (pbpair_eta tz PB _) θ).
  Qed.

  (** A universally quantified implication, used at terms. *)
  Lemma all_imp_elim {B V A : C} (a b : P (prod B V)) (f : hom A B) (v : hom A V)
    : rx f (all (imp a b)) ⊓ per_at a f v ≤ per_at b f v.
  Proof.
    refine (le_trans (hpo_meet_mono (le_trans (all_elim_along _ f v) (hd_rx_imp_le D _ _ _))
                        (le_refl _)) _).
    exact (hpo_imp_elim _ _).
  Qed.

  (** A universally quantified implication, proved at every term over
      every context. *)
  Lemma all_imp_intro {B V A : C} (a b : P (prod B V)) (f : hom A B) (γ : P A)
    (h : forall (A' : C) (g : hom A' A) (v : hom A' V),
         rx g γ ⊓ per_at a (cat_comp g f) v ≤ per_at b (cat_comp g f) v)
    : γ ≤ rx f (all (imp a b)).
  Proof.
    apply all_intro_along.
    refine (le_trans _ (hd_rx_imp D _ _ _)).
    apply hpo_imp_adj. exact (h _ pr1 pr2).
  Qed.

  (** * 2. Membership at terms *)

  Context (T : PowerObjects (pbprod_binproduct tz PB) rx0) (X Y : PS).

  Local Notation XY := (prod (ob X) (ob Y)).
  Local Notation Pw := (tp_pow T XY).
  Local Notation ρX := (rel X).
  Local Notation ρY := (rel Y).

  (** [(x, y) ∈ f], UniMath's [⟨ x , y ⟩ ∈ f]. *)
  Definition ps_exp_in {A : C} (f : hom A Pw) (x : hom A (ob X)) (y : hom A (ob Y)) : P A
    := per_at (tp_mem T XY) f (pair x y).

  Lemma ps_exp_in_along {A' A : C} (t : hom A' A) {f : hom A Pw} {x : hom A (ob X)} {y : hom A (ob Y)}
    {f' : hom A' Pw} {x' : hom A' (ob X)} {y' : hom A' (ob Y)}
    (ef : cat_comp t f = f') (ex1 : cat_comp t x = x') (ey : cat_comp t y = y')
    : (rx t (ps_exp_in f x y) ≤ ps_exp_in f' x' y') * (ps_exp_in f' x' y' ≤ rx t (ps_exp_in f x y)).
  Proof.
    exact (along (tp_mem T XY) t ef (pbpair_comp tz PB t x y @ ap011 pair ex1 ey)).
  Qed.

  Lemma ps_exp_in_path {A : C} {f f' : hom A Pw} {x x' : hom A (ob X)} {y y' : hom A (ob Y)}
    (ef : f = f') (ex1 : x = x') (ey : y = y') : ps_exp_in f x y ≤ ps_exp_in f' x' y'.
  Proof. destruct ef, ex1, ey. exact (le_refl _). Qed.

  (** * 3. The laws of a functional relation *)

  (** Each law is over [ℙ(X × Y) × V]: [pr1] is the relation, and
      [pr2] the tuple of variables the law quantifies over. *)

  (** UniMath's [exp_partial_setoid_dom_defined_law]. *)
  Definition ps_fun_dom_law : P Pw
    := all (imp (ps_exp_in pr1 (cat_comp pr2 pr1) (cat_comp pr2 pr2))
                (per_at ρX (cat_comp pr2 pr1) (cat_comp pr2 pr1))).

  (** UniMath's [exp_partial_setoid_cod_defined_law]. *)
  Definition ps_fun_cod_law : P Pw
    := all (imp (ps_exp_in pr1 (cat_comp pr2 pr1) (cat_comp pr2 pr2))
                (per_at ρY (cat_comp pr2 pr2) (cat_comp pr2 pr2))).

  (** UniMath's [exp_partial_setoid_eq_defined_law], over
      [((x, y), (x', y'))]. *)
  Definition ps_fun_eq_law : P Pw
    := all (imp (per_at ρX (cat_comp pr2 (cat_comp pr1 pr1)) (cat_comp pr2 (cat_comp pr2 pr1))
                 ⊓ per_at ρY (cat_comp pr2 (cat_comp pr1 pr2)) (cat_comp pr2 (cat_comp pr2 pr2))
                 ⊓ ps_exp_in pr1 (cat_comp pr2 (cat_comp pr1 pr1)) (cat_comp pr2 (cat_comp pr1 pr2)))
                (ps_exp_in pr1 (cat_comp pr2 (cat_comp pr2 pr1)) (cat_comp pr2 (cat_comp pr2 pr2)))).

  (** UniMath's [exp_partial_setoid_unique_im_law], over
      [((x, y), y')]. *)
  Definition ps_fun_unique_law : P Pw
    := all (imp (ps_exp_in pr1 (cat_comp pr2 (cat_comp pr1 pr1)) (cat_comp pr2 (cat_comp pr1 pr2))
                 ⊓ ps_exp_in pr1 (cat_comp pr2 (cat_comp pr1 pr1)) (cat_comp pr2 pr2))
                (per_at ρY (cat_comp pr2 (cat_comp pr1 pr2)) (cat_comp pr2 pr2))).

  (** UniMath's [exp_partial_setoid_im_exists_law]. *)
  Definition ps_fun_im_law : P Pw
    := all (imp (per_at ρX pr2 pr2) (ex (ps_exp_in (cat_comp pr1 pr1) (cat_comp pr1 pr2) pr2))).

  (** UniMath's [exp_partial_setoid_is_function]. *)
  Definition ps_fun_law : P Pw
    := ps_fun_dom_law ⊓ ps_fun_cod_law ⊓ ps_fun_eq_law ⊓ ps_fun_unique_law ⊓ ps_fun_im_law.

  (** The image of [x] under the relation [h], at a term:
      [(∃y. (x', y) ∈ F)(h, x)] is [∃y. (x, y) ∈ h]. *)
  Local Lemma im_at {A : C} (h : hom A Pw) (x : hom A (ob X))
    : (per_at (ex (ps_exp_in (cat_comp pr1 pr1) (cat_comp pr1 pr2) pr2)) h x
       ≤ ex (ps_exp_in (cat_comp pr1 h) (cat_comp pr1 x) pr2))
      * (ex (ps_exp_in (cat_comp pr1 h) (cat_comp pr1 x) pr2)
         ≤ per_at (ex (ps_exp_in (cat_comp pr1 pr1) (cat_comp pr1 pr2) pr2)) h x).
  Proof.
    pose (t := hd_times (pbprod_binproduct tz PB) (ob Y) (pair h x)).
    assert (e1 : cat_comp t pr1 = cat_comp pr1 (pair h x))
      by exact (hd_times_pr1 (pbprod_binproduct tz PB) (ob Y) (pair h x)).
    assert (e2 : cat_comp t pr2 = pr2) by exact (hd_times_pr2 (pbprod_binproduct tz PB) (ob Y) (pair h x)).
    assert (eh : cat_comp t (cat_comp pr1 pr1) = cat_comp pr1 h)
      by exact (assoc _ _ _ @ ap (fun k => cat_comp k pr1) e1 @ (assoc _ _ _)^
                @ ap (cat_comp pr1) (pbpair_pr1 tz PB h x)).
    assert (ex1 : cat_comp t (cat_comp pr1 pr2) = cat_comp pr1 x)
      by exact (assoc _ _ _ @ ap (fun k => cat_comp k pr2) e1 @ (assoc _ _ _)^
                @ ap (cat_comp pr1) (pbpair_pr2 tz PB h x)).
    split.
    - refine (le_trans (hd_ex_bc D (pair h x) _) (hd_ex_mono D _)).
      exact (fst (ps_exp_in_along t eh ex1 e2)).
    - refine (le_trans (hd_ex_mono D _) (hd_ex_bc_le D (pair h x) _)).
      exact (snd (ps_exp_in_along t eh ex1 e2)).
  Qed.

  Section Elim.

    Context {A : C} (f : hom A Pw).

    Local Notation law := (rx f ps_fun_law).

    (** UniMath's [exp_partial_setoid_dom_defined]. *)
    Lemma ps_fun_dom_defined (x : hom A (ob X)) (y : hom A (ob Y))
      : law ⊓ ps_exp_in f x y ≤ per_at ρX x x.
    Proof.
      pose (e1 := pair_pr2_comp f (pair x y) pr1 @ pbpair_pr1 tz PB x y).
      pose (e2 := pair_pr2_comp f (pair x y) pr2 @ pbpair_pr2 tz PB x y).
      refine (le_trans (hpo_meet_mono (hd_rx_mono D f (le_trans meet_l (le_trans meet_l (le_trans meet_l meet_l))))
                          (snd (ps_exp_in_along (pair f (pair x y)) (pbpair_pr1 tz PB _ _) e1 e2))) _).
      exact (le_trans (all_imp_elim _ _ f (pair x y)) (fst (along ρX _ e1 e1))).
    Qed.

    (** UniMath's [exp_partial_setoid_cod_defined]. *)
    Lemma ps_fun_cod_defined (x : hom A (ob X)) (y : hom A (ob Y))
      : law ⊓ ps_exp_in f x y ≤ per_at ρY y y.
    Proof.
      pose (e1 := pair_pr2_comp f (pair x y) pr1 @ pbpair_pr1 tz PB x y).
      pose (e2 := pair_pr2_comp f (pair x y) pr2 @ pbpair_pr2 tz PB x y).
      refine (le_trans (hpo_meet_mono (hd_rx_mono D f (le_trans meet_l (le_trans meet_l (le_trans meet_l meet_r))))
                          (snd (ps_exp_in_along (pair f (pair x y)) (pbpair_pr1 tz PB _ _) e1 e2))) _).
      exact (le_trans (all_imp_elim _ _ f (pair x y)) (fst (along ρY _ e2 e2))).
    Qed.

    (** UniMath's [exp_partial_setoid_eq_defined]. *)
    Lemma ps_fun_eq_defined (x x' : hom A (ob X)) (y y' : hom A (ob Y))
      : law ⊓ (per_at ρX x x' ⊓ per_at ρY y y' ⊓ ps_exp_in f x y) ≤ ps_exp_in f x' y'.
    Proof.
      pose (w := pair (pair x y) (pair x' y')).
      pose (s := pair f w).
      assert (ex1 : cat_comp s (cat_comp pr2 (cat_comp pr1 pr1)) = x)
        by exact (pair_pr2_comp f w _ @ pair_pr1_comp _ _ pr1 @ pbpair_pr1 tz PB x y).
      assert (ey : cat_comp s (cat_comp pr2 (cat_comp pr1 pr2)) = y)
        by exact (pair_pr2_comp f w _ @ pair_pr1_comp _ _ pr2 @ pbpair_pr2 tz PB x y).
      assert (ex' : cat_comp s (cat_comp pr2 (cat_comp pr2 pr1)) = x')
        by exact (pair_pr2_comp f w _ @ pair_pr2_comp _ _ pr1 @ pbpair_pr1 tz PB x' y').
      assert (ey' : cat_comp s (cat_comp pr2 (cat_comp pr2 pr2)) = y')
        by exact (pair_pr2_comp f w _ @ pair_pr2_comp _ _ pr2 @ pbpair_pr2 tz PB x' y').
      refine (le_trans (hpo_meet_mono (hd_rx_mono D f (le_trans meet_l (le_trans meet_l meet_r))) _)
                (le_trans (all_imp_elim _ _ f w) (fst (ps_exp_in_along s (pbpair_pr1 tz PB _ _) ex' ey')))).
      refine (le_trans _ (hd_rx_meet D _ _ _)).
      refine (hpo_meet_mono (le_trans _ (hd_rx_meet D _ _ _)) (snd (ps_exp_in_along s (pbpair_pr1 tz PB _ _) ex1 ey))).
      exact (hpo_meet_mono (snd (along ρX s ex1 ex')) (snd (along ρY s ey ey'))).
    Qed.

    (** UniMath's [exp_partial_setoid_unique_im]. *)
    Lemma ps_fun_unique_im (x : hom A (ob X)) (y y' : hom A (ob Y))
      : law ⊓ (ps_exp_in f x y ⊓ ps_exp_in f x y') ≤ per_at ρY y y'.
    Proof.
      pose (w := pair (pair x y) y').
      pose (s := pair f w).
      assert (ex1 : cat_comp s (cat_comp pr2 (cat_comp pr1 pr1)) = x)
        by exact (pair_pr2_comp f w _ @ pair_pr1_comp _ _ pr1 @ pbpair_pr1 tz PB x y).
      assert (ey : cat_comp s (cat_comp pr2 (cat_comp pr1 pr2)) = y)
        by exact (pair_pr2_comp f w _ @ pair_pr1_comp _ _ pr2 @ pbpair_pr2 tz PB x y).
      assert (ey' : cat_comp s (cat_comp pr2 pr2) = y')
        by exact (pair_pr2_comp f w pr2 @ pbpair_pr2 tz PB _ y').
      refine (le_trans (hpo_meet_mono (hd_rx_mono D f (le_trans meet_l meet_r)) _)
                (le_trans (all_imp_elim _ _ f w) (fst (along ρY s ey ey')))).
      refine (le_trans _ (hd_rx_meet D _ _ _)).
      exact (hpo_meet_mono (snd (ps_exp_in_along s (pbpair_pr1 tz PB _ _) ex1 ey))
               (snd (ps_exp_in_along s (pbpair_pr1 tz PB _ _) ex1 ey'))).
    Qed.

    (** UniMath's [exp_partial_setoid_im_exists]. *)
    Lemma ps_fun_im_exists (x : hom A (ob X))
      : law ⊓ per_at ρX x x ≤ ex (ps_exp_in (cat_comp pr1 f) (cat_comp pr1 x) pr2).
    Proof.
      pose (e := pbpair_pr2 tz PB f x).
      refine (le_trans (hpo_meet_mono (hd_rx_mono D f meet_r) (snd (along ρX (pair f x) e e)))
                (le_trans (all_imp_elim _ _ f x) (fst (im_at f x)))).
    Qed.

  End Elim.

  (** A functional relation, proved from the five laws at every term
      over every context. *)
  Theorem ps_fun_intro {A : C} (f : hom A Pw) (γ : P A)
    (hdom : forall (A' : C) (g : hom A' A) (x : hom A' (ob X)) (y : hom A' (ob Y)),
            rx g γ ⊓ ps_exp_in (cat_comp g f) x y ≤ per_at ρX x x)
    (hcod : forall (A' : C) (g : hom A' A) (x : hom A' (ob X)) (y : hom A' (ob Y)),
            rx g γ ⊓ ps_exp_in (cat_comp g f) x y ≤ per_at ρY y y)
    (heq : forall (A' : C) (g : hom A' A) (x x' : hom A' (ob X)) (y y' : hom A' (ob Y)),
           rx g γ ⊓ (per_at ρX x x' ⊓ per_at ρY y y' ⊓ ps_exp_in (cat_comp g f) x y)
           ≤ ps_exp_in (cat_comp g f) x' y')
    (huniq : forall (A' : C) (g : hom A' A) (x : hom A' (ob X)) (y y' : hom A' (ob Y)),
             rx g γ ⊓ (ps_exp_in (cat_comp g f) x y ⊓ ps_exp_in (cat_comp g f) x y') ≤ per_at ρY y y')
    (him : forall (A' : C) (g : hom A' A) (x : hom A' (ob X)),
           rx g γ ⊓ per_at ρX x x ≤ ex (ps_exp_in (cat_comp pr1 (cat_comp g f)) (cat_comp pr1 x) pr2))
    : γ ≤ rx f ps_fun_law.
  Proof.
    refine (le_trans _ (hd_rx_meet D f _ _)).
    apply hpo_meet_intro; [refine (le_trans _ (hd_rx_meet D f _ _)); apply hpo_meet_intro;
      [refine (le_trans _ (hd_rx_meet D f _ _)); apply hpo_meet_intro;
        [refine (le_trans _ (hd_rx_meet D f _ _)); apply hpo_meet_intro |] |] |];
      apply all_imp_intro; intros A' g w; pose (s := pair (cat_comp g f) w).
    - pose (e1 := pair_pr2_comp (cat_comp g f) w pr1).
      pose (e2 := pair_pr2_comp (cat_comp g f) w pr2).
      refine (le_trans (hpo_meet_mono (le_refl _) (fst (ps_exp_in_along s (pbpair_pr1 tz PB _ _) e1 e2)))
                (le_trans (hdom _ g _ _) (snd (along ρX s e1 e1)))).
    - pose (e1 := pair_pr2_comp (cat_comp g f) w pr1).
      pose (e2 := pair_pr2_comp (cat_comp g f) w pr2).
      refine (le_trans (hpo_meet_mono (le_refl _) (fst (ps_exp_in_along s (pbpair_pr1 tz PB _ _) e1 e2)))
                (le_trans (hcod _ g _ _) (snd (along ρY s e2 e2)))).
    - pose (ex1 := pair_pr2_comp (cat_comp g f) w (cat_comp pr1 pr1)).
      pose (ey := pair_pr2_comp (cat_comp g f) w (cat_comp pr1 pr2)).
      pose (ex' := pair_pr2_comp (cat_comp g f) w (cat_comp pr2 pr1)).
      pose (ey' := pair_pr2_comp (cat_comp g f) w (cat_comp pr2 pr2)).
      refine (le_trans _ (le_trans (heq _ g _ _ _ _) (snd (ps_exp_in_along s (pbpair_pr1 tz PB _ _) ex' ey')))).
      refine (hpo_meet_mono (le_refl _) (le_trans (hd_rx_meet_le D _ _ _) _)).
      refine (hpo_meet_mono (le_trans (hd_rx_meet_le D _ _ _) _)
                (fst (ps_exp_in_along s (pbpair_pr1 tz PB _ _) ex1 ey))).
      exact (hpo_meet_mono (fst (along ρX s ex1 ex')) (fst (along ρY s ey ey'))).
    - pose (ex1 := pair_pr2_comp (cat_comp g f) w (cat_comp pr1 pr1)).
      pose (ey := pair_pr2_comp (cat_comp g f) w (cat_comp pr1 pr2)).
      pose (ey' := pair_pr2_comp (cat_comp g f) w pr2).
      refine (le_trans _ (le_trans (huniq _ g _ _ _) (snd (along ρY s ey ey')))).
      refine (hpo_meet_mono (le_refl _) (le_trans (hd_rx_meet_le D _ _ _) _)).
      exact (hpo_meet_mono (fst (ps_exp_in_along s (pbpair_pr1 tz PB _ _) ex1 ey))
               (fst (ps_exp_in_along s (pbpair_pr1 tz PB _ _) ex1 ey'))).
    - pose (e := pbpair_pr2 tz PB (cat_comp g f) w).
      refine (le_trans (hpo_meet_mono (le_refl _) (fst (along ρX s e e)))
                (le_trans (him _ g w) (snd (im_at _ w)))).
  Qed.

End FunRel.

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

  (** Membership is the power object's membership predicate at the
      pair. *)
  Example ps_exp_in_unfold {A : C} (f : hom A (tp_pow T (pbprod_ob tz PB (ps_ob tz PB X) (ps_ob tz PB Y))))
    (x : hom A (ps_ob tz PB X)) (y : hom A (ps_ob tz PB Y))
    : ps_exp_in tz PB T X Y f x y = per_at tz PB (tp_mem T _) f (pbpair tz PB x y)
    := idpath.

  (** A functional relation satisfies its five laws. *)
  Example ps_fun_law_unfold
    : ps_fun_law tz PB (imp0 := imp0) (ex0 := ex0) (all0 := all0) T X Y
      = ps_fun_dom_law tz PB (imp0 := imp0) (all0 := all0) T X Y
        ⊓ ps_fun_cod_law tz PB (imp0 := imp0) (all0 := all0) T X Y
        ⊓ ps_fun_eq_law tz PB (imp0 := imp0) (all0 := all0) T X Y
        ⊓ ps_fun_unique_law tz PB (imp0 := imp0) (all0 := all0) T X Y
        ⊓ ps_fun_im_law tz PB (imp0 := imp0) (ex0 := ex0) (all0 := all0) T X Y
    := idpath.

End Examples.
