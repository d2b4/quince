(** Partial equivalence relations in a first-order hyperdoctrine. A
    relation on [X] is a predicate [ρ] over [X × X]; at generalized
    elements [u v : A -> X] it is read as [ρ(u, v) = ⟨u, v⟩^* ρ]
    ([per_at]), as is a relation from [X] to [Y] over [X × Y]. It is a
    partial equivalence relation ([IsPer]) when it is symmetric over
    [X × X] and transitive over [(X × X) × X], at the generic elements; then it is symmetric and transitive at every
    context ([per_sym], [per_trans]), and [u ~ v] gives [u ~ u] and
    [v ~ v] ([per_refl_l], [per_refl_r]). A partial setoid
    ([PartialSetoid]) is an object with one. Equality,
    [hd_eqm π₁ π₂] of [Logic/HyperdoctrineSoundness], is one
    ([eq_partial_setoid]), and the product of two partial setoids
    relates pairs componentwise ([prod_partial_setoid]). These are the
    objects of the tripos-to-topos construction.

    Adapted from UniMath CategoryTheory.Hyperdoctrines.PartialEqRels.PERs
    ([per_axioms], [per_sym], [per_trans], [partial_setoid],
    [partial_setoid_refl_l], [partial_setoid_refl_r], [eq_per],
    [prod_per], [prod_partial_setoid]; the file names no author), into
    the Coq-HoTT foundation, over the first-order hyperdoctrines of
    [Logic/Hyperdoctrine] on a base with a terminal object and
    pullbacks. UniMath states the axioms and proves them in the
    internal language, with variables as de Bruijn indices; here they
    are stated by reindexing along pairings of projections, and each
    law is moved to another context by [per_at_rx], so no internal
    language is used. UniMath's header cites Pitts, "Tripos theory in
    retrospect" (2002), Definition 3.1, for the notion; that work was
    not read for this file.

    Contents:
    1. Partial equivalence relations
    2. Equality
    3. Products
    4. Examples

    Layer: Logic.
    Dependencies: HyperdoctrineSoundness, HyperdoctrineLaws,
    Hyperdoctrine, HeytingPreorder, ExtensionSquare, FinitePowers,
    Subobject; Categories Category, Terminal, BinProduct; Hierarchy
    Operations, Notations, Orders; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category Terminal BinProduct.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder
  Hyperdoctrine HyperdoctrineLaws HyperdoctrineSoundness.

Local Open Scope hierarchy_scope.

Section PartialSetoids.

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
  Local Notation pr1 := (pbpr1 tz PB).
  Local Notation pr2 := (pbpr2 tz PB).
  Local Notation pair := (pbpair tz PB).
  Local Notation prod := (pbprod_ob tz PB).
  Local Notation eqm := (hd_eqm tz PB (rx0 := rx0) (eq0 := eq0)).

  Local Instance hd_heyting_fibre_per (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).

  Local Definition pair_pr1_comp {A B B' E : C} (u : hom A B) (v : hom A B') (f : hom B E)
    : cat_comp (pair u v) (cat_comp pr1 f) = cat_comp u f
    := assoc _ _ _ @ ap (fun h => cat_comp h f) (pbpair_pr1 tz PB u v).

  Local Definition pair_pr2_comp {A B B' E : C} (u : hom A B) (v : hom A B') (f : hom B' E)
    : cat_comp (pair u v) (cat_comp pr2 f) = cat_comp v f
    := assoc _ _ _ @ ap (fun h => cat_comp h f) (pbpair_pr2 tz PB u v).

  (** * 1. Partial equivalence relations *)

  (** A relation [ρ] from [X] to [Y] at the generalized elements
      [u : A -> X] and [v : A -> Y]: [ρ(u, v) = ⟨u, v⟩^* ρ]. *)
  Definition per_at {X Y A : C} (ρ : P (prod X Y)) (u : hom A X) (v : hom A Y) : P A
    := rx (pair u v) ρ.

  Lemma per_at_path {X Y A : C} (ρ : P (prod X Y)) {u u' : hom A X} {v v' : hom A Y}
    (eu : u = u') (ev : v = v') : per_at ρ u v ≤ per_at ρ u' v'.
  Proof. destruct eu, ev. exact (le_refl _). Qed.

  (** Reindexing [ρ(u, v)] along [f] is [ρ(f · u, f · v)]. *)
  Lemma per_at_rx {X Y A' A : C} (ρ : P (prod X Y)) (f : hom A' A) (u : hom A X) (v : hom A Y)
    : (rx f (per_at ρ u v) ≤ per_at ρ (cat_comp f u) (cat_comp f v))
      * (per_at ρ (cat_comp f u) (cat_comp f v) ≤ rx f (per_at ρ u v)).
  Proof.
    destruct (hd_rx_path_comp D (pbpair_comp tz PB f u v)^ ρ) as [a b]. exact (b, a).
  Qed.

  (** UniMath's [per_axioms], at the generic elements: symmetry over
      [X × X] and transitivity over [(X × X) × X]. *)
  Definition IsPer {X : C} (ρ : P (prod X X)) : Type
    := (per_at ρ pr1 pr2 ≤ per_at ρ pr2 pr1)
       * (per_at ρ (cat_comp pr1 pr1) (cat_comp pr1 pr2) ⊓ per_at ρ (cat_comp pr1 pr2) pr2
          ≤ per_at ρ (cat_comp pr1 pr1) pr2).

  Section Laws.

    Context {X : C} {ρ : P (prod X X)} (hρ : IsPer ρ).

    (** UniMath's [per_sym]: symmetry at every context. *)
    Theorem per_sym {A : C} (u v : hom A X) : per_at ρ u v ≤ per_at ρ v u.
    Proof.
      refine (le_trans (per_at_path ρ (pbpair_pr1 tz PB u v)^ (pbpair_pr2 tz PB u v)^) _).
      refine (le_trans (snd (per_at_rx ρ (pair u v) pr1 pr2)) _).
      refine (le_trans (hd_rx_mono D _ (fst hρ)) _).
      refine (le_trans (fst (per_at_rx ρ (pair u v) pr2 pr1)) _).
      exact (per_at_path ρ (pbpair_pr2 tz PB u v) (pbpair_pr1 tz PB u v)).
    Qed.

    (** UniMath's [per_trans]: transitivity at every context. *)
    Theorem per_trans {A : C} (u v w : hom A X)
      : per_at ρ u v ⊓ per_at ρ v w ≤ per_at ρ u w.
    Proof.
      pose (t := pair (pair u v) w).
      assert (e1 : cat_comp t (cat_comp pr1 pr1) = u)
        by exact (pair_pr1_comp _ _ _ @ pbpair_pr1 tz PB u v).
      assert (e2 : cat_comp t (cat_comp pr1 pr2) = v)
        by exact (pair_pr1_comp _ _ _ @ pbpair_pr2 tz PB u v).
      assert (e3 : cat_comp t pr2 = w) by exact (pbpair_pr2 tz PB _ _).
      refine (le_trans (hpo_meet_mono (per_at_path ρ e1^ e2^) (per_at_path ρ e2^ e3^)) _).
      refine (le_trans (hpo_meet_mono (snd (per_at_rx ρ t _ _)) (snd (per_at_rx ρ t _ _))) _).
      refine (le_trans (hd_rx_meet D t _ _) _).
      refine (le_trans (hd_rx_mono D t (snd hρ)) _).
      refine (le_trans (fst (per_at_rx ρ t _ _)) _).
      exact (per_at_path ρ e1 e3).
    Qed.

    (** UniMath's [partial_setoid_refl_l] and [partial_setoid_refl_r]. *)
    Lemma per_refl_l {A : C} (u v : hom A X) : per_at ρ u v ≤ per_at ρ u u.
    Proof.
      exact (le_trans (hpo_meet_intro _ _ _ (le_refl _) (per_sym u v)) (per_trans u v u)).
    Qed.

    Lemma per_refl_r {A : C} (u v : hom A X) : per_at ρ u v ≤ per_at ρ v v.
    Proof.
      exact (le_trans (hpo_meet_intro _ _ _ (per_sym u v) (le_refl _)) (per_trans v u v)).
    Qed.

  End Laws.

  (** UniMath's [partial_setoid]: an object with a partial equivalence
      relation. *)
  Record PartialSetoid := {
    ps_ob : C ;
    ps_rel : P (prod ps_ob ps_ob) ;
    ps_isper : IsPer ps_rel }.

  (** * 2. Equality *)

  (** UniMath's [eq_per]: [x = y], as [hd_eqm π₁ π₂]. *)
  Definition eq_per (X : C) : P (prod X X) := eqm pr1 pr2.

  (** UniMath's [eq_in_eq_partial_setoid] and
      [from_eq_in_eq_partial_setoid]. *)
  Lemma per_at_eq_per {X A : C} (u v : hom A X)
    : (per_at (eq_per X) u v ≤ eqm u v) * (eqm u v ≤ per_at (eq_per X) u v).
  Proof. exact (hd_eqm_rx tz PB D (pair u v) (pbpair_pr1 tz PB u v) (pbpair_pr2 tz PB u v)). Qed.

  Theorem isper_eq_per (X : C) : IsPer (eq_per X).
  Proof.
    split.
    - refine (le_trans (fst (per_at_eq_per _ _)) _).
      exact (le_trans (hd_eqm_sym tz PB D _ _) (snd (per_at_eq_per _ _))).
    - refine (le_trans (hpo_meet_mono (fst (per_at_eq_per _ _)) (fst (per_at_eq_per _ _))) _).
      exact (le_trans (hd_eqm_trans tz PB D _ _ _) (snd (per_at_eq_per _ _))).
  Qed.

  Definition eq_partial_setoid (X : C) : PartialSetoid
    := Build_PartialSetoid X (eq_per X) (isper_eq_per X).

  (** * 3. Products *)

  (** UniMath's [prod_per]: [(x, y) ~ (x', y')] when [x ~ x'] and
      [y ~ y']. *)
  Definition prod_per {X Y : C} (ρ : P (prod X X)) (σ : P (prod Y Y))
    : P (prod (prod X Y) (prod X Y))
    := per_at ρ (cat_comp pr1 pr1) (cat_comp pr2 pr1)
       ⊓ per_at σ (cat_comp pr1 pr2) (cat_comp pr2 pr2).

  (** UniMath's [eq_in_prod_partial_setoid] and
      [from_eq_in_prod_partial_setoid]. *)
  Lemma per_at_prod_per {X Y A : C} (ρ : P (prod X X)) (σ : P (prod Y Y))
    (u v : hom A (prod X Y))
    : (per_at (prod_per ρ σ) u v
       ≤ per_at ρ (cat_comp u pr1) (cat_comp v pr1) ⊓ per_at σ (cat_comp u pr2) (cat_comp v pr2))
      * (per_at ρ (cat_comp u pr1) (cat_comp v pr1) ⊓ per_at σ (cat_comp u pr2) (cat_comp v pr2)
         ≤ per_at (prod_per ρ σ) u v).
  Proof.
    split.
    - refine (le_trans (hd_rx_meet_le D (pair u v) _ _) _).
      refine (hpo_meet_mono (le_trans (fst (per_at_rx ρ _ _ _)) _)
                (le_trans (fst (per_at_rx σ _ _ _)) _)).
      + exact (per_at_path ρ (pair_pr1_comp u v pr1) (pair_pr2_comp u v pr1)).
      + exact (per_at_path σ (pair_pr1_comp u v pr2) (pair_pr2_comp u v pr2)).
    - refine (le_trans _ (hd_rx_meet D (pair u v) _ _)).
      refine (hpo_meet_mono (le_trans _ (snd (per_at_rx ρ _ _ _)))
                (le_trans _ (snd (per_at_rx σ _ _ _)))).
      + exact (per_at_path ρ (pair_pr1_comp u v pr1)^ (pair_pr2_comp u v pr1)^).
      + exact (per_at_path σ (pair_pr1_comp u v pr2)^ (pair_pr2_comp u v pr2)^).
  Qed.

  Theorem isper_prod_per {X Y : C} {ρ : P (prod X X)} {σ : P (prod Y Y)}
    (hρ : IsPer ρ) (hσ : IsPer σ) : IsPer (prod_per ρ σ).
  Proof.
    split.
    - refine (le_trans (fst (per_at_prod_per ρ σ _ _)) _).
      refine (le_trans (hpo_meet_mono (per_sym hρ _ _) (per_sym hσ _ _)) _).
      exact (snd (per_at_prod_per ρ σ _ _)).
    - refine (le_trans (hpo_meet_mono (fst (per_at_prod_per ρ σ _ _))
                          (fst (per_at_prod_per ρ σ _ _))) _).
      refine (le_trans _ (snd (per_at_prod_per ρ σ _ _))).
      apply hpo_meet_intro.
      + exact (le_trans (hpo_meet_mono (hpo_meet_l _ _) (hpo_meet_l _ _)) (per_trans hρ _ _ _)).
      + exact (le_trans (hpo_meet_mono (hpo_meet_r _ _) (hpo_meet_r _ _)) (per_trans hσ _ _ _)).
  Qed.

  (** UniMath's [prod_partial_setoid]. *)
  Definition prod_partial_setoid (X Y : PartialSetoid) : PartialSetoid
    := Build_PartialSetoid (prod (ps_ob X) (ps_ob Y)) (prod_per (ps_rel X) (ps_rel Y))
         (isper_prod_per (ps_isper X) (ps_isper Y)).

End PartialSetoids.

(** * 4. Examples *)

Section Examples.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
    {P : C -> Type} `{forall c, Top (P c), forall c, Meet (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {eq0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b)
           -> P (hd_prod (pbprod_binproduct tz PB) (hd_prod (pbprod_binproduct tz PB) a b) b)}.

  Example per_at_unfold {X A : C} (ρ : P (pbprod_ob tz PB X X)) (u v : hom A X)
    : per_at tz PB (rx0 := rx0) ρ u v = rx0 _ _ (pbpair tz PB u v) ρ := idpath.

  Example eq_per_unfold (X : C)
    : eq_per tz PB (rx0 := rx0) (eq0 := eq0) X
      = hd_eqm tz PB (rx0 := rx0) (eq0 := eq0) (pbpr1 tz PB) (pbpr2 tz PB) := idpath.

End Examples.

(** In the constant hyperdoctrine of the booleans, every relation is
    read at every pair of elements as itself: equality is [true], and
    the product of two relations is their conjunction. *)
Example const_eq_per_bool {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  (X : C)
  : ps_rel tz PB (eq_partial_setoid tz PB (const_hyperdoctrine_bool (pbprod_binproduct tz PB)) X)
    = true := idpath.

Example const_prod_per_bool {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  (X Y : C) (x y : Bool)
  : prod_per tz PB (P := fun _ => Bool) (rx0 := @const_rx C Bool) (X := X) (Y := Y) x y
    = andb x y := idpath.
