(** The interpretation of first-order formulas with equality in a
    first-order hyperdoctrine, and the substitution lemma. The base
    category has a terminal object and chosen pullbacks, so that its
    chosen binary products ([pbprod_binproduct]) and the powers [X^n]
    of [Logic/FinitePowers] are at hand; the hyperdoctrine
    ([Logic/Hyperdoctrine]) is over those products. A structure
    ([HdStructure]) gives each function symbol of arity [k] a morphism
    [X^k -> X] and each predicate symbol a predicate over [X^k]; terms
    are read as in [Logic/TermInterp].

    A formula in scope [n] is a predicate over [X^n] ([hinterp]): the
    connectives are those of the fibre, [∃] and [∀] the adjoints along
    the projection [X^(n+1) -> X^n], an atom is reindexed along the
    tuple of its terms, and [s = t] reindexes the equality predicate
    [Eq(⊤)] over [X^2] ([hd_eqpred]) along the pair of [s] and [t].

    Substituting [σ : Fin m -> term n] reindexes along the tuple
    [⟦σ⟧] of its terms ([hinterp_fosubst]), both ways in the
    preorder: the connectives because reindexing preserves them, [∃]
    and [∀] by Beck-Chevalley along [⟦σ⟧ × 1], the tuple of the lifted
    substitution. Weakening and instantiation are instances
    ([hinterp_foshift], [hinterp_foform_inst]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), section 4.3, pp. 246-247: a model is one of the
    signature's terms in the base with a predicate object over
    [M(σ₁) × ... × M(σₙ)] for each predicate symbol, and a formula in
    context [Γ] is interpreted over [M(Γ)], the connectives in the
    fibre, [∃] by the coproduct along the projection and [M = M'] by
    [Eq(M(M), M(M'))]. Notation 3.4.2 (p. 191) defines
    [Eq(u, v) = ⟨⟨id, u⟩, v⟩^*(Eq_{I,J}(⊤))], with [Eq] over the
    context [I]; here [Eq] is taken over the terminal object, as
    [⟨⟨!, u⟩, v⟩^*(Eq_{1,X}(⊤))], so that substitution in an equation
    needs no Beck-Chevalley for [Eq].

    Contents:
    1. Structures and formulas
    2. The substitution lemma
    3. Examples

    Layer: Logic.
    Dependencies: Hyperdoctrine, HyperdoctrineLaws, HeytingPreorder,
    SubobjectHyperdoctrine, HeytingCategory, CoherentCategory,
    RegularCategory, SubobjectPullback, SubobjectExists, TermInterp, FirstOrderSyntax, ExtensionSquare, FinitePowers,
    Syntax, Subobject; TypeTheory Binding, Substitution; Categories
    Category, Terminal, BinProduct; Hierarchy FinSets, Operations,
    Notations, Orders; HoTT Basics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Categories Require Import Category Terminal BinProduct.
From Quince.Logic Require Import Syntax FirstOrderSyntax Subobject FinitePowers ExtensionSquare
  TermInterp HeytingPreorder Hyperdoctrine HyperdoctrineLaws RegularCategory CoherentCategory
  HeytingCategory SubobjectPullback SubobjectExists SubobjectHyperdoctrine.

Local Open Scope hierarchy_scope.

(** * 1. Structures and formulas *)

(** A carrier, a morphism for each function symbol and a predicate
    for each predicate symbol. *)
Record HdStructure {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  (P : C -> Type) (Sg : FolSig) := {
  hs_carrier : C ;
  hs_func : forall f : fol_func Sg, hom (fpow tz PB hs_carrier (fol_func_arity f)) hs_carrier ;
  hs_pred : forall Q : fol_pred Sg, P (fpow tz PB hs_carrier (fol_pred_arity Q)) }.

Arguments Build_HdStructure {C z tz PB P Sg} hs_carrier hs_func hs_pred.
Arguments hs_carrier {C z tz PB P Sg} _.
Arguments hs_func {C z tz PB P Sg} _ f.
Arguments hs_pred {C z tz PB P Sg} _ Q.

Section Interpretation.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    (rx0 : forall a b : C, hom a b -> P b -> P a)
    (imp0 : forall c : C, P c -> P c -> P c)
    (ex0 all0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b) -> P a)
    (eq0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b)
           -> P (hd_prod (pbprod_binproduct tz PB) (hd_prod (pbprod_binproduct tz PB) a b) b))
    {Sg : FolSig} (M : HdStructure tz PB P Sg).

  Local Notation X := (hs_carrier M).
  Local Notation pw := (fpow tz PB X).
  Local Notation tinterp_term := (tinterp_term tz PB X (hs_func M)).

  (** [Eq(⊤)] over [X^2 = (1 × X) × X]. *)
  Definition hd_eqpred : P (pw 2) := eq0 z X ⊤.

  (** The pair [⟨s, t⟩ : X^n -> X^2]. *)
  Definition hd_eq_tuple {n : nat} (s t : term Sg n) : hom (pw n) (pw 2)
    := pbpair tz PB (pbpair tz PB (term_mor tz _) (tinterp_term s)) (tinterp_term t).

  Fixpoint hinterp {n : nat} (φ : foform Sg n) : P (pw n)
    := match φ in foform _ n return P (pw n) with
       | @fotop _ n => ⊤
       | @fobot _ n => ⊥
       | @foeq _ _ s t => rx0 _ _ (hd_eq_tuple s t) hd_eqpred
       | @foatom _ _ Q ts => rx0 _ _ (ftuple tz PB X (fun i => tinterp_term (ts i))) (hs_pred M Q)
       | @foand _ _ φ ψ => hinterp φ ⊓ hinterp ψ
       | @foor _ _ φ ψ => hinterp φ ⊔ hinterp ψ
       | @foimp _ _ φ ψ => imp0 _ (hinterp φ) (hinterp ψ)
       | @foex _ n φ => ex0 (pw n) X (hinterp φ)
       | @foall _ n φ => all0 (pw n) X (hinterp φ)
       end.

End Interpretation.

(** * 2. The substitution lemma *)

Section SubstitutionLemma.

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

  Local Notation X := (hs_carrier M).
  Local Notation rx := (rx0 _ _).
  Local Notation hinterp := (hinterp tz PB rx0 imp0 ex0 all0 eq0 M).
  Local Notation tinterp_term := (tinterp_term tz PB X (hs_func M)).
  Local Notation tinterp_sub := (tinterp_sub tz PB X (hs_func M)).

  Local Instance hd_heyting_fibre' (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).

  (** [⟦φ[σ]⟧ = ⟦σ⟧^*⟦φ⟧]. *)
  Theorem hinterp_fosubst {m : nat} (φ : foform Sg m) {n : nat} (σ : Fin m -> term Sg n)
    : (hinterp (fosubst φ σ) ≤ rx (tinterp_sub σ) (hinterp φ))
      * (rx (tinterp_sub σ) (hinterp φ) ≤ hinterp (fosubst φ σ)).
  Proof.
    revert n σ.
    induction φ as [m | m | m s t | m Q ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                    | m φ IHφ ψ IHψ | m φ IH | m φ IH];
      intros n σ.
    - exact (hd_rx_top D _, hpo_top (imp := imp0 _) _).
    - exact (hpo_bot (imp := imp0 _) _, hd_rx_bot D _).
    - refine (hd_rx_path_comp D _ _).
      refine (_ @ (pbpair_comp tz PB _ _ _)^).
      refine (ap011 (pbpair tz PB) _ (tinterp_term_subst tz PB X (hs_func M) t σ)).
      refine (_ @ (pbpair_comp tz PB _ _ _)^).
      exact (ap011 (pbpair tz PB) (term_unique tz _ _) (tinterp_term_subst tz PB X (hs_func M) s σ)).
    - refine (hd_rx_path_comp D _ _).
      exact (ftuple_ext tz PB X _ _ (fun i => tinterp_term_subst tz PB X (hs_func M) (ts i) σ)
               @ (ftuple_comp tz PB X _ _)^).
    - exact (le_trans (hpo_meet_mono (fst (IHφ n σ)) (fst (IHψ n σ))) (hd_rx_meet D _ _ _),
             le_trans (hd_rx_meet_le D _ _ _) (hpo_meet_mono (snd (IHφ n σ)) (snd (IHψ n σ)))).
    - exact (le_trans (hpo_join_mono (fst (IHφ n σ)) (fst (IHψ n σ))) (hd_rx_le_join D _ _ _),
             le_trans (hd_rx_join D _ _ _) (hpo_join_mono (snd (IHφ n σ)) (snd (IHψ n σ)))).
    - exact (le_trans (hpo_imp_mono (snd (IHφ n σ)) (fst (IHψ n σ))) (hd_rx_imp D _ _ _),
             le_trans (hd_rx_imp_le D _ _ _) (hpo_imp_mono (fst (IHφ n σ)) (snd (IHψ n σ)))).
    - (* The lifted substitution's tuple is [⟦σ⟧ × 1]. *)
      pose (p := tinterp_sub_lift tz PB X (hs_func M) σ).
      split.
      + refine (le_trans (hd_ex_mono D (fst (IH _ (lift_sub 1 σ)))) _).
        exact (le_trans (hd_ex_mono D (hd_rx_path D p _)) (hd_ex_bc_le D _ _)).
      + refine (le_trans (hd_ex_bc D _ _) _).
        refine (hd_ex_mono D _).
        exact (le_trans (hd_rx_path D p^ _) (snd (IH _ (lift_sub 1 σ)))).
    - pose (p := tinterp_sub_lift tz PB X (hs_func M) σ).
      split.
      + refine (le_trans (hd_all_mono D (fst (IH _ (lift_sub 1 σ)))) _).
        exact (le_trans (hd_all_mono D (hd_rx_path D p _)) (hd_all_bc D _ _)).
      + refine (le_trans (hd_all_bc_le D _ _) _).
        refine (hd_all_mono D _).
        exact (le_trans (hd_rx_path D p^ _) (snd (IH _ (lift_sub 1 σ)))).
  Qed.

  (** A dummy variable reindexes along the projection. *)
  Corollary hinterp_foshift {n : nat} (φ : foform Sg n)
    : (hinterp (foshift φ) ≤ rx (pbpr1 tz PB) (hinterp φ))
      * (rx (pbpr1 tz PB) (hinterp φ) ≤ hinterp (foshift φ)).
  Proof.
    pose (p := ftuple_fproj_incl tz PB X (n := n)).
    destruct (hinterp_fosubst φ (fun x => tvar (fin_incl x))) as [a b].
    exact (le_trans a (hd_rx_path D p _), le_trans (hd_rx_path D p^ _) b).
  Qed.

  (** Instantiating the last variable by [b] reindexes along
      [⟨1, ⟦b⟧⟩]. *)
  Corollary hinterp_foform_inst {n : nat} (φ : foform Sg (S n)) (b : term Sg n)
    : (hinterp (foform_inst φ b) ≤ rx (pbpair tz PB (cat_id _) (tinterp_term b)) (hinterp φ))
      * (rx (pbpair tz PB (cat_id _) (tinterp_term b)) (hinterp φ) ≤ hinterp (foform_inst φ b)).
  Proof.
    pose (p := ap (fun w => pbpair tz PB w (tinterp_term b)) (ftuple_fproj tz PB X (n := n))
               : tinterp_sub (inst_sub b) = _).
    destruct (hinterp_fosubst φ (inst_sub b)) as [a c].
    exact (le_trans a (hd_rx_path D p _), le_trans (hd_rx_path D p^ _) c).
  Qed.

End SubstitutionLemma.

(** * 3. Examples *)

Section Examples.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    (rx0 : forall a b : C, hom a b -> P b -> P a)
    (imp0 : forall c : C, P c -> P c -> P c)
    (ex0 all0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b) -> P a)
    (eq0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b)
           -> P (hd_prod (pbprod_binproduct tz PB) (hd_prod (pbprod_binproduct tz PB) a b) b))
    {Sg : FolSig} (M : HdStructure tz PB P Sg).

  Local Notation hinterp := (hinterp tz PB rx0 imp0 ex0 all0 eq0 M).

  Example hinterp_foeq {n : nat} (s t : term Sg n)
    : hinterp (foeq s t)
      = rx0 _ _ (hd_eq_tuple tz PB M s t) (eq0 z (hs_carrier M) ⊤) := idpath.

  Example hd_eq_tuple_unfold {n : nat} (s t : term Sg n)
    : hd_eq_tuple tz PB M s t
      = pbpair tz PB (pbpair tz PB (term_mor tz _) (tinterp_term tz PB _ (hs_func M) s))
          (tinterp_term tz PB _ (hs_func M) t) := idpath.

End Examples.

Section SubobjectExample.

  Context {C : PreCategory} (H : IsHeytingCategory C) {Sg : FolSig}.

  Local Notation R := (coh_regular (hey_coherent H)).
  Local Notation PB := (reg_pullbacks R).
  Local Notation IM := (reg_images R).
  Local Notation tz := (reg_isterminal R).
  Local Notation K := (hey_coherent H).
  Local Notation sinterp M
    := (@hinterp C _ tz PB (@Subobject C) (fun c => sub_meet PB)
          (fun c => sub_join (coh_joins K)) (fun c => sub_top c) (fun c => coh_bot K c)
          (fun a b f => sub_pull PB f) (fun c => sub_imp (hey_foralls H)) (@sub_hd_ex C H)
          (@sub_hd_all C H) (fun a b => sub_hd_eq tz PB IM) Sg M _).

  (** In a Heyting category's subobject hyperdoctrine, [∃x. φ] is the
      image of [φ] along the projection. *)
  Example sub_hinterp_foex (M : HdStructure tz PB (@Subobject C) Sg) {n : nat}
    (φ : foform Sg (S n))
    : sinterp M (foex φ) = sub_exists IM (pbpr1 tz PB) (sinterp M φ) := idpath.

End SubobjectExample.
