(** The identity and composition of morphisms of partial setoids in a
    first-order hyperdoctrine. A relation satisfying the laws of
    [IsPsMorphism] at every context is a morphism ([ispsm_of_at]). The
    partial equivalence relation of [X] is a morphism from [X] to
    itself ([ps_id]), and two morphisms [φ : X -> Y] and [ψ : Y -> Z]
    compose to [∃y. φ(x, y) ⊓ ψ(y, z)] ([ps_comp_rel], [ps_comp]),
    read at any context by Beck-Chevalley ([ps_comp_at]). These are the
    identities and composites of the category of partial setoids.

    Adapted from UniMath
    CategoryTheory.Hyperdoctrines.PartialEqRels.PERCategory, sections 1
    and 2 ([id_partial_setoid_morphism_form],
    [id_partial_setoid_morphism_laws], [id_partial_setoid_morphism],
    [partial_setoid_comp_morphism_form],
    [partial_setoid_comp_morphism_laws],
    [partial_setoid_comp_morphism]; the file names no author), into the
    Coq-HoTT foundation, over the first-order hyperdoctrines of
    [Logic/Hyperdoctrine], as [Logic/PartialSetoidMorphism] is. UniMath
    proves the laws in the internal language; here each is an
    inequality between relations at a context, with [∃] eliminated by
    its adjunction and Frobenius ([hd_ex_adj], [hd_ex_frobenius]) and
    introduced at a term ([ex_intro]). [ispsm_of_at], [ex_intro] and
    [ps_comp_at] are original.

    Contents:
    1. Morphisms from laws at every context
    2. The identity
    3. Composition
    4. Examples

    Layer: Logic.
    Dependencies: PartialSetoidMorphism, PartialSetoid,
    HyperdoctrineLaws, Hyperdoctrine, HeytingPreorder, ExtensionSquare,
    FinitePowers, Subobject; Categories Category, Terminal, BinProduct;
    Hierarchy Operations, Notations, Orders; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category Terminal BinProduct.
From Quince.Logic Require Import Subobject FinitePowers ExtensionSquare HeytingPreorder Hyperdoctrine
  HyperdoctrineLaws PartialSetoid PartialSetoidMorphism.

Local Open Scope hierarchy_scope.

Section Compose.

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

  Local Instance hd_heyting_fibre_psc (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).
  Local Notation meet_l := (hpo_meet_l (imp := imp0 _) _ _).
  Local Notation meet_r := (hpo_meet_r (imp := imp0 _) _ _).

  Local Definition pair_pr1_comp {A B B' E : C} (u : hom A B) (v : hom A B') (f : hom B E)
    : cat_comp (pair u v) (cat_comp pr1 f) = cat_comp u f
    := assoc _ _ _ @ ap (fun h => cat_comp h f) (pbpair_pr1 tz PB u v).

  Local Definition pair_pr2_comp {A B B' E : C} (u : hom A B) (v : hom A B') (f : hom B' E)
    : cat_comp (pair u v) (cat_comp pr2 f) = cat_comp v f
    := assoc _ _ _ @ ap (fun h => cat_comp h f) (pbpair_pr2 tz PB u v).

  (** [s × 1] followed by [π₁ · f] is [π₁ · (s · f)]. *)
  Local Definition times_pr1_comp {A' A B E : C} (s : hom A' A) (f : hom A E)
    : cat_comp (hd_times (pbprod_binproduct tz PB) B s) (cat_comp pr1 f)
      = cat_comp pr1 (cat_comp s f)
    := assoc _ _ _ @ ap (fun h => cat_comp h f) (hd_times_pr1 _ B s) @ assoc' _ _ _.

  (** [∃] introduced at a term: [θ(1, t) ≤ ∃y. θ(-, y)]. *)
  Lemma ex_intro {A B : C} (θ : P (prod A B)) (t : hom A B)
    : per_at θ (cat_id A) t ≤ ex θ.
  Proof.
    refine (le_trans (hd_rx_mono D _ (hd_ex_unit D θ)) _).
    refine (le_trans (snd (hd_rx_path_comp D idpath _)) _).
    refine (le_trans (hd_rx_path D (pbpair_pr1 tz PB _ _) _) _).
    exact (ipo_id_le (hd_indexed D) _).
  Qed.

  (** * 1. Morphisms from laws at every context *)

  Theorem ispsm_of_at {X Y : PS} (f : P (prod (ob X) (ob Y)))
    (hdom : forall (A : C) (u : hom A (ob X)) (v : hom A (ob Y)),
        per_at f u v ≤ per_at (rel X) u u)
    (hcod : forall (A : C) (u : hom A (ob X)) (v : hom A (ob Y)),
        per_at f u v ≤ per_at (rel Y) v v)
    (heq : forall (A : C) (u1 u2 : hom A (ob X)) (v1 v2 : hom A (ob Y)),
        per_at (rel X) u1 u2 ⊓ per_at (rel Y) v1 v2 ⊓ per_at f u1 v1 ≤ per_at f u2 v2)
    (huni : forall (A : C) (u : hom A (ob X)) (v1 v2 : hom A (ob Y)),
        per_at f u v1 ⊓ per_at f u v2 ≤ per_at (rel Y) v1 v2)
    (htot : forall (A : C) (u : hom A (ob X)),
        per_at (rel X) u u ≤ ex (per_at f (cat_comp pr1 u) pr2))
    : IsPsMorphism tz PB (ex0 := ex0) X Y f.
  Proof.
    split.
    - exact (hdom _ pr1 pr2).
    - exact (hcod _ pr1 pr2).
    - exact (heq _ _ _ _ _).
    - exact (huni _ _ _ _).
    - refine (le_trans (htot _ (cat_id _)) (hd_ex_mono D _)).
      exact (le_trans (per_at_path tz PB D f (id_right pr1) idpath) (snd (per_at_pr tz PB D f))).
  Qed.

  (** * 2. The identity *)

  Section Identity.

    Context (X : PS).

    Local Notation ρ := (rel X).
    Local Notation h := (ps_isper tz PB X).

    (** UniMath's [id_partial_setoid_morphism_laws], at every context. *)
    Theorem ispsm_id : IsPsMorphism tz PB (ex0 := ex0) X X ρ.
    Proof.
      apply ispsm_of_at.
      - intros A u v. exact (per_refl_l tz PB D h u v).
      - intros A u v. exact (per_refl_r tz PB D h u v).
      - intros A u1 u2 v1 v2.
        refine (le_trans _ (per_trans tz PB D h u2 v1 v2)).
        apply hpo_meet_intro.
        + refine (le_trans _ (per_trans tz PB D h u2 u1 v1)).
          apply hpo_meet_intro; [| exact meet_r].
          exact (le_trans meet_l (le_trans meet_l (per_sym tz PB D h u1 u2))).
        + exact (le_trans meet_l meet_r).
      - intros A u v1 v2.
        exact (le_trans (hpo_meet_mono (per_sym tz PB D h u v1) (le_refl _))
                 (per_trans tz PB D h v1 u v2)).
      - intros A u.
        refine (le_trans _ (ex_intro _ u)).
        exact (snd (along ρ (pair (cat_id A) u) (pair_pr1_comp _ _ _ @ id_left u)
                      (pbpair_pr2 tz PB _ _))).
    Qed.

    (** UniMath's [id_partial_setoid_morphism]. *)
    Definition ps_id : PsMor X X := Build_PsMorphism tz PB (ex0 := ex0) X X ρ ispsm_id.

  End Identity.

  (** * 3. Composition *)

  (** UniMath's [partial_setoid_comp_morphism_form]:
      [∃y. φ(x, y) ⊓ ψ(y, z)], over [(X × Z) × Y]. *)
  Definition ps_comp_rel {X Y Z : C} (φ : P (prod X Y)) (ψ : P (prod Y Z)) : P (prod X Z)
    := ex (per_at φ (cat_comp pr1 pr1) pr2 ⊓ per_at ψ pr2 (cat_comp pr1 pr2)).

  (** The composite at [u], [w] over [A] is [∃y. φ(u, y) ⊓ ψ(y, w)]
      over [A × Y], by Beck-Chevalley along [⟨u, w⟩]. *)
  Lemma ps_comp_at {X Y Z A : C} (φ : P (prod X Y)) (ψ : P (prod Y Z))
    (u : hom A X) (w : hom A Z)
    : (per_at (ps_comp_rel φ ψ) u w
       ≤ ex (per_at φ (cat_comp pr1 u) pr2 ⊓ per_at ψ pr2 (cat_comp pr1 w)))
      * (ex (per_at φ (cat_comp pr1 u) pr2 ⊓ per_at ψ pr2 (cat_comp pr1 w))
         ≤ per_at (ps_comp_rel φ ψ) u w).
  Proof.
    pose (s := pair u w).
    pose (e1 := times_pr1_comp (B := Y) s pr1 @ ap (cat_comp pr1) (pbpair_pr1 tz PB u w)).
    pose (e2 := times_pr1_comp (B := Y) s pr2 @ ap (cat_comp pr1) (pbpair_pr2 tz PB u w)).
    pose (e3 := hd_times_pr2 (pbprod_binproduct tz PB) Y s).
    split.
    - refine (le_trans (hd_ex_bc D s _) (hd_ex_mono D _)).
      refine (le_trans (hd_rx_meet_le D _ _ _) _).
      exact (hpo_meet_mono (fst (along φ _ e1 e3)) (fst (along ψ _ e3 e2))).
    - refine (le_trans (hd_ex_mono D _) (hd_ex_bc_le D s _)).
      refine (le_trans _ (hd_rx_meet D _ _ _)).
      exact (hpo_meet_mono (snd (along φ _ e1 e3)) (snd (along ψ _ e3 e2))).
  Qed.

  Section Composite.

    Context {X Y Z : PS} (φ : PsMor X Y) (ψ : PsMor Y Z).

    Local Notation f := (psm_rel tz PB φ).
    Local Notation g := (psm_rel tz PB ψ).
    Local Notation dom := (psm_dom_defined tz PB D).
    Local Notation cod := (psm_cod_defined tz PB D).
    Local Notation eqd := (psm_eq_defined tz PB D).
    Local Notation uni := (psm_unique_im tz PB D).
    Local Notation tot := (psm_hom_exists tz PB D).

    (** UniMath's [partial_setoid_comp_morphism_laws], at every
        context. *)
    Theorem ispsm_comp : IsPsMorphism tz PB (ex0 := ex0) X Z (ps_comp_rel f g).
    Proof.
      apply ispsm_of_at.
      - intros A u w.
        refine (le_trans (fst (ps_comp_at f g u w)) (snd (hd_ex_adj D _ _) _)).
        refine (le_trans (le_trans meet_l (dom φ _ _)) _).
        exact (snd (along (rel X) pr1 idpath idpath)).
      - intros A u w.
        refine (le_trans (fst (ps_comp_at f g u w)) (snd (hd_ex_adj D _ _) _)).
        refine (le_trans (le_trans meet_r (cod ψ _ _)) _).
        exact (snd (along (rel Z) pr1 idpath idpath)).
      - intros A u1 u2 w1 w2.
        refine (le_trans (hpo_meet_mono (le_refl _) (fst (ps_comp_at f g u1 w1))) _).
        refine (le_trans (hd_ex_frobenius D _ _) _).
        refine (le_trans _ (snd (ps_comp_at f g u2 w2))).
        apply (hd_ex_mono D).
        refine (le_trans (hpo_meet_mono (le_trans (hd_rx_meet_le D _ _ _)
                   (hpo_meet_mono (fst (along (rel X) pr1 idpath idpath))
                      (fst (along (rel Z) pr1 idpath idpath)))) (le_refl _)) _).
        apply hpo_meet_intro.
        + refine (le_trans _ (eqd φ _ _ pr2 pr2)).
          apply hpo_meet_intro; [apply hpo_meet_intro |].
          * exact (le_trans meet_l meet_l).
          * exact (le_trans meet_r (le_trans meet_l (cod φ _ _))).
          * exact (le_trans meet_r meet_l).
        + refine (le_trans _ (eqd ψ pr2 pr2 _ _)).
          apply hpo_meet_intro; [apply hpo_meet_intro |].
          * exact (le_trans meet_r (le_trans meet_l (cod φ _ _))).
          * exact (le_trans meet_l meet_r).
          * exact (le_trans meet_r meet_r).
      - intros A u w1 w2.
        refine (le_trans (hpo_meet_mono (fst (ps_comp_at f g u w1))
                            (fst (ps_comp_at f g u w2))) _).
        refine (le_trans (hd_ex_frobenius D _ _) (snd (hd_ex_adj D _ _) _)).
        refine (le_trans _ (snd (along (rel Z) pr1 idpath idpath))).
        refine (le_trans (hpo_meet_mono (hd_ex_bc D pr1 _) (le_refl _)) _).
        refine (le_trans (hpo_meet_swap _ _) _).
        refine (le_trans (hd_ex_frobenius D _ _) (snd (hd_ex_adj D _ _) _)).
        refine (le_trans _ (snd (along (rel Z) pr1 idpath idpath))).
        pose (t := hd_times (pbprod_binproduct tz PB) (ob Y) (pr1 : hom (prod A (ob Y)) A)).
        pose (e3 := hd_times_pr2 (pbprod_binproduct tz PB) (ob Y) (pr1 : hom (prod A (ob Y)) A)).
        refine (le_trans (hpo_meet_mono
                  (le_trans (hd_rx_meet_le D _ _ _)
                     (hpo_meet_mono (fst (along f pr1 idpath idpath))
                        (fst (along g pr1 idpath idpath))))
                  (le_trans (hd_rx_meet_le D _ _ _)
                     (hpo_meet_mono (fst (along f t (times_pr1_comp _ u) e3))
                        (fst (along g t e3 (times_pr1_comp _ w1)))))) _).
        refine (le_trans _ (uni ψ (cat_comp pr1 pr2) _ _)).
        apply hpo_meet_intro; [| exact (le_trans meet_l meet_r)].
        refine (le_trans _ (eqd ψ pr2 (cat_comp pr1 pr2) _ _)).
        apply hpo_meet_intro; [apply hpo_meet_intro |].
        + refine (le_trans _ (uni φ _ pr2 (cat_comp pr1 pr2))).
          exact (hpo_meet_intro _ _ _ (le_trans meet_r meet_l) (le_trans meet_l meet_l)).
        + exact (le_trans meet_r (le_trans meet_r (cod ψ _ _))).
        + exact (le_trans meet_r meet_r).
      - intros A u.
        refine (le_trans (tot φ u) (snd (hd_ex_adj D _ _) _)).
        refine (le_trans (hpo_meet_intro _ _ _ (le_refl _) (cod φ _ pr2)) _).
        refine (le_trans (hpo_meet_mono (le_refl _) (tot ψ pr2)) _).
        refine (le_trans (hd_ex_frobenius D _ _) _).
        refine (le_trans _ (hd_ex_bc_le D pr1 _)).
        apply (hd_ex_mono D).
        refine (le_trans _ (snd (along (ps_comp_rel f g) _ (times_pr1_comp _ u)
                                   (hd_times_pr2 _ _ _)))).
        refine (le_trans _ (snd (ps_comp_at f g _ _))).
        refine (le_trans _ (ex_intro _ (cat_comp pr1 pr2))).
        refine (le_trans _ (hd_rx_meet D _ _ _)).
        refine (hpo_meet_mono (le_trans (fst (along f pr1 idpath idpath)) _) _).
        + exact (snd (along f _ (pair_pr1_comp _ _ _ @ id_left _) (pbpair_pr2 tz PB _ _))).
        + exact (snd (along g _ (pbpair_pr2 tz PB _ _) (pair_pr1_comp _ _ _ @ id_left _))).
    Qed.

    (** UniMath's [partial_setoid_comp_morphism]. *)
    Definition ps_comp : PsMor X Z := Build_PsMorphism tz PB (ex0 := ex0) X Z (ps_comp_rel f g) ispsm_comp.

  End Composite.

End Compose.

(** * 4. Examples *)

(** In the constant hyperdoctrine of the booleans, the identity of an
    equality partial setoid is [true], and so is the composite of
    [true] with itself. *)
Example const_ps_id_rel {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (X : C)
  : psm_rel tz PB (ex0 := @const_quant C Bool)
      (ps_id tz PB (const_hyperdoctrine_bool (pbprod_binproduct tz PB))
         (eq_partial_setoid tz PB (const_hyperdoctrine_bool (pbprod_binproduct tz PB)) X))
    = true := idpath.

Example const_ps_comp_rel {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  (X Y Z : C)
  : psm_rel tz PB (ex0 := @const_quant C Bool)
      (ps_comp tz PB (const_hyperdoctrine_bool (pbprod_binproduct tz PB))
         (const_true_psmorphism tz PB X Y) (const_true_psmorphism tz PB Y Z))
    = true := idpath.
