(** Soundness of first-order logic with equality for models in a
    first-order hyperdoctrine. A structure ([HdStructure]) is a model
    of a theory ([HdModel]) when each axiom [φ ⊢_n ψ] has
    [⟦φ⟧ ≤ ⟦ψ⟧] in the fibre over [X^n], with [⟦-⟧ = hinterp]; then
    every derivation of [φ ⊢_n ψ] gives [⟦φ⟧ ≤ ⟦ψ⟧] ([hd_soundness]).

    The connectives are checked in the fibre, the quantifiers by the
    adjunctions [∃ ⊣ π^* ⊣ ∀] with the weakening lemma
    [hinterp_foshift], and substitution by [hinterp_fosubst]. Equality
    is read through morphisms: for [u v : A -> B], [hd_eqm u v] is
    [⟨⟨!, u⟩, v⟩^*(Eq(⊤))] with [Eq] over the terminal object, so that
    [⟦s = t⟧] is [hd_eqm ⟦s⟧ ⟦t⟧]. Reflexivity is the unit of
    [Eq ⊣ δ^*] ([hd_eqm_refl]; under any formula, [hd_eqm_top]).
    Beck-Chevalley along [! × 1] moves [hd_eqm u v] below
    [⟨⟨1, u⟩, v⟩^*(Eq_A(⊤))], with [Eq] over the
    context [A] ([hd_eqm_le_ctx]), and there [Eq_A(⊤)] lies below the
    implication [π₁₂^*θ ⊃ π₁₃^*θ] for each predicate [θ] over [A × B],
    since its reindexing along [δ] is [θ ⊃ θ]. That gives the Leibniz
    rule [hd_eqm u v ∧ ⟨1, u⟩^*θ ≤ ⟨1, v⟩^*θ] ([hd_eqm_leibniz]), from
    which symmetry, transitivity, pairing, composition and the
    replacement of predicates follow, each by a choice of [θ]. The
    equations [foeqs s t] between tuples are read as [hd_eqm] at
    [X^k], one coordinate at a time ([hinterp_foeqs]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Lemma 4.3.3 (Soundness), p. 249, for first-order
    logic in a first-order fibration, and [Logic/FirstOrderSoundness]
    for the shape of the proof.

    Contents:
    1. Equality through morphisms
    2. Models and soundness
    3. Examples

    Layer: Logic.
    Dependencies: HyperdoctrineSemantics, Hyperdoctrine,
    HyperdoctrineLaws, HeytingPreorder, SubobjectHyperdoctrine,
    HeytingCategory, CoherentCategory, RegularCategory,
    SubobjectPullback, SubobjectExists, FirstOrderCalculus,
    FirstOrderSyntax, RegularSyntax, Syntax, Subobject, TermInterp,
    FinitePowers, ExtensionSquare; TypeTheory Binding; Categories
    Category, Terminal, BinProduct; Hierarchy FinSets, Operations,
    Notations, Orders; HoTT Basics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders.
From Quince.TypeTheory Require Import Binding.
From Quince.Categories Require Import Category Terminal BinProduct.
From Quince.Logic Require Import Syntax RegularSyntax FirstOrderSyntax FirstOrderCalculus
  Subobject FinitePowers ExtensionSquare TermInterp HeytingPreorder Hyperdoctrine HyperdoctrineLaws
  HyperdoctrineSemantics RegularCategory CoherentCategory HeytingCategory SubobjectPullback
  SubobjectExists SubobjectHyperdoctrine.

Local Open Scope hierarchy_scope.

Section Soundness.

  Context `{Funext} {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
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
  Local Notation bang := (term_mor tz).
  Local Notation BP := (pbprod_binproduct tz PB).

  Local Instance hd_heyting_fibre_sound (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).

  (** * 1. Equality through morphisms *)

  (** [u = v] for [u v : A -> B]: [⟨⟨!, u⟩, v⟩^*(Eq(⊤))]. *)
  Definition hd_eqm {A B : C} (u v : hom A B) : P A
    := rx (pair (pair (bang A) u) v) (eq0 z B ⊤).

  (** Reindexing [hd_eqm u v] along [f] is [hd_eqm (u ∘ f) (v ∘ f)]. *)
  Lemma hd_eqm_rx {A' A B : C} (f : hom A' A) {u v : hom A B} {u' v' : hom A' B}
    (e1 : cat_comp f u = u') (e2 : cat_comp f v = v')
    : (rx f (hd_eqm u v) ≤ hd_eqm u' v') * (hd_eqm u' v' ≤ rx f (hd_eqm u v)).
  Proof.
    destruct e1, e2.
    assert (e : pair (pair (bang A') (cat_comp f u)) (cat_comp f v)
                = cat_comp f (pair (pair (bang A) u) v)).
    { rewrite !pbpair_comp. exact (ap (fun w => pair (pair w _) _) (term_unique tz _ _)). }
    destruct (hd_rx_path_comp D e (eq0 z B ⊤)) as [a b].
    exact (b, a).
  Qed.

  Lemma hd_eqm_refl {A B : C} (u : hom A B) : ⊤ ≤ hd_eqm u u.
  Proof.
    assert (e : pair (pair (bang A) u) u = cat_comp (pair (bang A) u) (hd_diag BP z B)).
    { change (hd_diag BP z B) with (pair (cat_id (pbprod_ob tz PB z B)) pr2).
      rewrite pbpair_comp, id_right, pbpair_pr2. reflexivity. }
    refine (le_trans (hd_rx_top D (pair (bang A) u)) _).
    refine (le_trans (hd_rx_mono D _ (le_trans (hpo_top _) (hd_eq_unit D ⊤))) _).
    exact (snd (hd_rx_path_comp D e _)).
  Qed.

  (** Every term is equal to itself, under any formula. *)
  Lemma hd_eqm_top {A B : C} (u : hom A B) (x : P A) : x ≤ hd_eqm u u.
  Proof. exact (le_trans (hpo_top _) (hd_eqm_refl u)). Qed.

  (** By Beck-Chevalley along [! × 1], [Eq] over the terminal object
      reindexed to [A] lies below [Eq] over [A]. *)
  Lemma hd_eqm_le_ctx {A B : C} (u v : hom A B)
    : hd_eqm u v ≤ rx (pair (pair (cat_id A) u) v) (eq0 A B ⊤).
  Proof.
    assert (e : pair (pair (bang A) u) v
                = cat_comp (pair (pair (cat_id A) u) v)
                    (hd_times BP B (hd_times BP B (bang A)))).
    { unfold hd_times, hd_pr1, hd_pr2; cbn.
      rewrite pbpair_comp, assoc, pbpair_pr1, pbpair_comp, assoc, pbpair_pr1, !pbpair_pr2,
        id_left.
      reflexivity. }
    refine (le_trans (fst (hd_rx_path_comp D e _)) _).
    refine (hd_rx_mono D _ _).
    refine (le_trans (hd_eq_bc D (bang A) ⊤) _).
    exact (hd_eq_mono D (hpo_top _)).
  Qed.

  (** Leibniz's rule: [u = v ∧ θ(u) ≤ θ(v)] for [θ] over [A × B]. *)
  Theorem hd_eqm_leibniz {A B : C} (θ : P (pbprod_ob tz PB A B)) (u v : hom A B)
    : hd_eqm u v ⊓ rx (pair (cat_id A) u) θ ≤ rx (pair (cat_id A) v) θ.
  Proof.
    pose (p13 := pair (cat_comp pr1 pr1) pr2 : hom (pbprod_ob tz PB (pbprod_ob tz PB A B) B) _).
    pose (w := pair (pair (cat_id A) u) v).
    (* [Eq_A(⊤) ≤ π₁₂^*θ ⊃ π₁₃^*θ], since [δ] is a section of both. *)
    assert (le_imp : eq0 A B ⊤ ≤ imp0 _ (rx pr1 θ) (rx p13 θ)).
    { apply (snd (hd_eq_adj D _ _)).
      refine (le_trans _ (hd_rx_imp D _ _ _)).
      apply hpo_imp_intro.
      refine (le_trans (hpo_meet_r _ _) _).
      refine (hd_rx_square D _ _).
      change (hd_diag BP A B) with (pair (cat_id (pbprod_ob tz PB A B)) pr2).
      refine (pbpair_pr1 tz PB _ _ @ _).
      apply pbprod_hom_unique; subst p13;
        rewrite assoc', ?pbpair_pr1, ?pbpair_pr2, ?assoc, ?pbpair_pr1, ?pbpair_pr2, ?id_left;
        reflexivity. }
    assert (e1 : pair (cat_id A) u = cat_comp w pr1) by exact (pbpair_pr1 tz PB _ _)^.
    assert (e2 : pair (cat_id A) v = cat_comp w p13).
    { subst p13 w. rewrite pbpair_comp, assoc, !pbpair_pr1, pbpair_pr2. reflexivity. }
    refine (le_trans (hpo_meet_mono (le_refl _) (fst (hd_rx_path_comp D e1 θ))) _).
    refine (le_trans _ (snd (hd_rx_path_comp D e2 θ))).
    apply (hpo_imp_adj (imp := imp0 _)).
    refine (le_trans (hd_eqm_le_ctx u v) _).
    refine (le_trans (hd_rx_mono D _ le_imp) _).
    exact (hd_rx_imp_le D _ _ _).
  Qed.

  (** A Leibniz step: [θ(u)] above [x] and [θ(v)] below [y] give
      [u = v ∧ x ≤ y]. *)
  Lemma hd_eqm_replace {A B : C} (θ : P (pbprod_ob tz PB A B)) {u v : hom A B} {x y : P A}
    (a : x ≤ rx (pair (cat_id A) u) θ) (b : rx (pair (cat_id A) v) θ ≤ y)
    : hd_eqm u v ⊓ x ≤ y.
  Proof.
    exact (le_trans (hpo_meet_mono (le_refl _) a) (le_trans (hd_eqm_leibniz θ u v) b)).
  Qed.

  (** [⟨1, u⟩] followed by [π₁] and by [π₂]. *)
  Local Definition pair_id_pr1 {A B D' : C} (u : hom A B) (f : hom A D')
    : cat_comp (pair (cat_id A) u) (cat_comp pr1 f) = f
    := pbpair_pr1_comp tz PB _ _ f @ id_left f.

  Local Definition pair_id_pr2 {A B : C} (u : hom A B)
    : cat_comp (pair (cat_id A) u) pr2 = u
    := pbpair_pr2 tz PB _ _.

  Lemma hd_eqm_sym {A B : C} (u v : hom A B) : hd_eqm u v ≤ hd_eqm v u.
  Proof.
    refine (le_trans (hpo_meet_intro _ _ _ (le_refl _) (hpo_top _)) _).
    refine (hd_eqm_replace (hd_eqm pr2 (cat_comp pr1 u)) _ _).
    - refine (le_trans (hd_eqm_refl u) _).
      exact (snd (hd_eqm_rx _ (pair_id_pr2 u) (pair_id_pr1 u u))).
    - exact (fst (hd_eqm_rx _ (pair_id_pr2 v) (pair_id_pr1 v u))).
  Qed.

  Lemma hd_eqm_trans {A B : C} (s t u : hom A B) : hd_eqm s t ⊓ hd_eqm t u ≤ hd_eqm s u.
  Proof.
    refine (le_trans (hpo_meet_swap _ _) _).
    refine (hd_eqm_replace (hd_eqm (cat_comp pr1 s) pr2) _ _).
    - exact (snd (hd_eqm_rx _ (pair_id_pr1 t s) (pair_id_pr2 t))).
    - exact (fst (hd_eqm_rx _ (pair_id_pr1 u s) (pair_id_pr2 u))).
  Qed.

  (** [u = v] gives [f ∘ u = f ∘ v]. *)
  Lemma hd_eqm_comp {A B B' : C} (f : hom B B') (u v : hom A B)
    : hd_eqm u v ≤ hd_eqm (cat_comp u f) (cat_comp v f).
  Proof.
    refine (le_trans (hpo_meet_intro _ _ _ (le_refl _) (hpo_top _)) _).
    refine (hd_eqm_replace (hd_eqm (cat_comp pr1 (cat_comp u f)) (cat_comp pr2 f)) _ _).
    - refine (le_trans (hd_eqm_refl (cat_comp u f)) _).
      refine (snd (hd_eqm_rx _ (pair_id_pr1 u _) _)).
      exact (assoc _ _ _ @ ap (fun h => cat_comp h f) (pair_id_pr2 u)).
    - refine (fst (hd_eqm_rx _ (pair_id_pr1 v _) _)).
      exact (assoc _ _ _ @ ap (fun h => cat_comp h f) (pair_id_pr2 v)).
  Qed.

  (** [u = v] gives [Q(u) ≤ Q(v)]. *)
  Lemma hd_eqm_subst {A B : C} (Q : P B) (u v : hom A B) : hd_eqm u v ⊓ rx u Q ≤ rx v Q.
  Proof.
    refine (hd_eqm_replace (rx pr2 Q) _ _).
    - exact (fst (hd_rx_path_comp D (pair_id_pr2 u)^ Q)).
    - exact (snd (hd_rx_path_comp D (pair_id_pr2 v)^ Q)).
  Qed.

  (** Equal components give equal pairs, one component at a time. *)
  Lemma hd_eqm_pair {A B1 B2 : C} (u1 v1 : hom A B1) (u2 v2 : hom A B2)
    : hd_eqm u1 v1 ⊓ hd_eqm u2 v2 ≤ hd_eqm (pair u1 u2) (pair v1 v2).
  Proof.
    assert (l : forall {B B' : C} (u : hom A B) (f : hom A B'),
               cat_comp (pair (cat_id A) u) (pair (cat_comp pr1 f) pr2) = pair f u).
    { intros B B' u f. exact (pbpair_comp tz PB _ _ _ @ ap011 pair (pair_id_pr1 u f) (pair_id_pr2 u)). }
    assert (r : forall {B B' : C} (u : hom A B) (f : hom A B'),
               cat_comp (pair (cat_id A) u) (pair pr2 (cat_comp pr1 f)) = pair u f).
    { intros B B' u f. exact (pbpair_comp tz PB _ _ _ @ ap011 pair (pair_id_pr2 u) (pair_id_pr1 u f)). }
    (* First [u₁ = v₁] gives [⟨u₁, u₂⟩ = ⟨v₁, u₂⟩]. *)
    assert (s1 : hd_eqm u1 v1 ≤ hd_eqm (pair u1 u2) (pair v1 u2)).
    { refine (le_trans (hpo_meet_intro _ _ _ (le_refl _) (hpo_top _)) _).
      refine (hd_eqm_replace (hd_eqm (cat_comp pr1 (pair u1 u2)) (pair pr2 (cat_comp pr1 u2))) _ _).
      - refine (le_trans (hd_eqm_refl (pair u1 u2)) _).
        exact (snd (hd_eqm_rx _ (pair_id_pr1 u1 _) (r _ _ u1 u2))).
      - exact (fst (hd_eqm_rx _ (pair_id_pr1 v1 _) (r _ _ v1 u2))). }
    refine (le_trans (hpo_meet_swap _ _) _).
    refine (le_trans (hpo_meet_mono (le_refl _) s1) _).
    refine (hd_eqm_replace (hd_eqm (cat_comp pr1 (pair u1 u2)) (pair (cat_comp pr1 v1) pr2)) _ _).
    - exact (snd (hd_eqm_rx _ (pair_id_pr1 u2 _) (l _ _ u2 v1))).
    - exact (fst (hd_eqm_rx _ (pair_id_pr1 v2 _) (l _ _ v2 v1))).
  Qed.

  (** * 2. Models and soundness *)

  Context {Sg : FolSig} (M : HdStructure tz PB P Sg).

  Local Notation X := (hs_carrier M).
  Local Notation hinterp := (hinterp tz PB rx0 imp0 ex0 all0 eq0 M).
  Local Notation tinterp_term := (tinterp_term tz PB X (hs_func M)).

  (** The equations between two tuples, read at [X^k]. *)
  Lemma hinterp_foeqs {n k : nat} (s t : Fin k -> term Sg n)
    : hinterp (foeqs s t)
      ≤ hd_eqm (ftuple tz PB X (fun i => tinterp_term (s i)))
          (ftuple tz PB X (fun i => tinterp_term (t i))).
  Proof.
    induction k as [|k IHk].
    - exact (hd_eqm_refl _).
    - exact (le_trans (hpo_meet_mono (IHk _ _) (le_refl _)) (hd_eqm_pair _ _ _ _)).
  Qed.

  (** Every axiom holds in [M]. *)
  Definition HdModel (T : FoTheory Sg) : Type
    := forall (n : nat) (φ ψ : foform Sg n), T n φ ψ -> hinterp φ ≤ hinterp ψ.

  Definition hd_empty_model : HdModel (fo_empty_theory Sg)
    := fun _ _ _ e => Empty_rec _ e.

  Theorem hd_soundness (T : FoTheory Sg) (mT : HdModel T) {n : nat} {φ ψ : foform Sg n}
    (d : foderiv T φ ψ) : hinterp φ ≤ hinterp ψ.
  Proof.
    induction d.
    - exact (mT _ _ _ t).
    - exact (le_refl _).
    - exact (le_trans IHd1 IHd2).
    - exact (le_trans (fst (hinterp_fosubst tz PB D M φ σ))
               (le_trans (hd_rx_mono D _ IHd) (snd (hinterp_fosubst tz PB D M ψ σ)))).
    - exact (hpo_top _).
    - exact (le_trans IHd (hpo_meet_l _ _)).
    - exact (le_trans IHd (hpo_meet_r _ _)).
    - exact (hpo_meet_intro _ _ _ IHd1 IHd2).
    - exact (hpo_bot _).
    - exact (le_trans IHd (hpo_join_l _ _)).
    - exact (le_trans IHd (hpo_join_r _ _)).
    - exact (hpo_join_elim _ _ _ IHd1 IHd2).
    - exact (hpo_imp_intro _ _ _ IHd).
    - exact (le_trans (hpo_meet_intro _ _ _ IHd1 IHd2) (hpo_imp_elim _ _)).
    - exact (snd (hd_ex_adj D _ _) (le_trans IHd (fst (hinterp_foshift tz PB D M p)))).
    - exact (le_trans (fst (hd_ex_adj D _ _) IHd) (snd (hinterp_foshift tz PB D M p))).
    - exact (snd (hd_all_adj D _ _) (le_trans (snd (hinterp_foshift tz PB D M p)) IHd)).
    - exact (le_trans (fst (hinterp_foshift tz PB D M p)) (fst (hd_all_adj D _ _) IHd)).
    - exact (hd_eqm_refl _).
    - exact (hd_eqm_sym _ _).
    - exact (hd_eqm_trans _ _ _).
    - exact (le_trans (hinterp_foeqs s t) (hd_eqm_comp _ _ _)).
    - exact (le_trans (hpo_meet_mono (hinterp_foeqs s t) (le_refl _)) (hd_eqm_subst _ _ _)).
  Qed.

End Soundness.

(** * 3. Examples *)

Section Examples.

  Context `{Funext} {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b) -> P a}
    {eq0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b)
           -> P (hd_prod (pbprod_binproduct tz PB) (hd_prod (pbprod_binproduct tz PB) a b) b)}
    (D : IsFoHyperdoctrine (pbprod_binproduct tz PB) P rx0 imp0 ex0 all0 eq0)
    {Sg : FolSig} (M : HdStructure tz PB P Sg).

  Local Notation hinterp := (hinterp tz PB rx0 imp0 ex0 all0 eq0 M).
  Local Notation tinterp_term := (tinterp_term tz PB (hs_carrier M) (hs_func M)).

  (** [⟦s = t⟧] is [hd_eqm ⟦s⟧ ⟦t⟧]. *)
  Example hinterp_foeq_eqm {n : nat} (s t : term Sg n)
    : hinterp (foeq s t)
      = hd_eqm tz PB (rx0 := rx0) (eq0 := eq0) (tinterp_term s) (tinterp_term t) := idpath.

  Example hd_empty_model_unfold {n : nat} (φ ψ : foform Sg n) (e : Empty)
    : hd_empty_model tz PB (rx0 := rx0) (imp0 := imp0) (ex0 := ex0) (all0 := all0) (eq0 := eq0)
        M n φ ψ e
      = Empty_rec _ e := idpath.

  (** [⊤ ⊢_0 ∀x. x = x] holds in every model, by [∀]-introduction
      from reflexivity. *)
  Example hd_soundness_all_refl
    : ⊤ ≤ hinterp (foall (foeq (tvar var0) (tvar var0)) : foform Sg 0)
    := hd_soundness tz PB D M (fo_empty_theory Sg) (hd_empty_model tz PB M) (φ := fotop)
         (fod_all_intro _ fotop _ (fod_eq_refl (tvar var0))).

End Examples.

Section SubobjectExample.

  Context `{Funext} {C : PreCategory} (HC : IsHeytingCategory C) {Sg : FolSig}.

  Local Notation R := (coh_regular (hey_coherent HC)).
  Local Notation PB := (reg_pullbacks R).
  Local Notation IM := (reg_images R).
  Local Notation tz := (reg_isterminal R).
  Local Notation K := (hey_coherent HC).
  Local Notation sinterp M
    := (@hinterp C _ tz PB (@Subobject C) (fun c => sub_meet PB)
          (fun c => sub_join (coh_joins K)) (fun c => sub_top c) (fun c => coh_bot K c)
          (fun a b f => sub_pull PB f) (fun c => sub_imp (hey_foralls HC)) (@sub_hd_ex C HC)
          (@sub_hd_all C HC) (fun a b => sub_hd_eq tz PB IM) Sg M _).

  (** In a Heyting category's subobject hyperdoctrine, a sequent
      derivable from no axioms holds for every structure. *)
  Example sub_hd_soundness (M : HdStructure tz PB (@Subobject C) Sg) {n : nat}
    {φ ψ : foform Sg n} (d : foderiv (fo_empty_theory Sg) φ ψ)
    : sinterp M φ ≤ sinterp M ψ
    := hd_soundness tz PB (sub_hyperdoctrine HC) M _ (hd_empty_model tz PB M) d.

End SubobjectExample.
