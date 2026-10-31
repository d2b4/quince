(** Generic predicates in a first-order hyperdoctrine, and their
    relation to power objects.

    A generic predicate ([GenericPredicate]) is a predicate [σ] on an
    object [Σ] such that every predicate [φ] on [Γ] is equivalent, in
    the fibre's preorder, to [{φ}^*(σ)] for a chosen code
    [{φ} : Γ -> Σ]. Given a terminal object [1], the power objects of a
    tripos ([Logic/Tripos]) give one on [P1], the predicate
    [⟨id, !⟩^*(∈_1)] ([tripos_generic]); given exponentials [Σ^X], a
    generic predicate gives power objects [∈_X = ev^*(σ)] with
    comprehension the transpose of the code ([generic_power_objects]).

    Original, following Hyland, Johnstone and Pitts, "Tripos theory",
    Math. Proc. Camb. Phil. Soc. 88 (1980), 205-232: Definition 1.2
    (iii), p. 207, a generic predicate, with the code chosen as there,
    and Remark 1.3 (ii), p. 207, membership predicates
    [∈_I = (ev_I)^*(σ)] from it, over sets. Here the base is any
    category with chosen binary products and the exponentials named.
    UniMath's [CategoryTheory.Hyperdoctrines.GenericPredicate] (the
    generic predicate on [P1] of a tripos) was read for comparison only.

    Contents:
    1. Generic predicates
    2. The generic predicate of a tripos
    3. Power objects from a generic predicate and exponentials
    4. Examples

    Layer: Logic.
    Dependencies: Tripos, Hyperdoctrine, HyperdoctrineLaws,
    HeytingPreorder; Categories Category, Terminal, BinProduct,
    Exponential; Hierarchy Operations, Notations, Orders; HoTT Basics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category Terminal BinProduct Exponential.
From Quince.Logic Require Import HeytingPreorder Hyperdoctrine HyperdoctrineLaws Tripos.

Local Open Scope hierarchy_scope.

(** * 1. Generic predicates *)

Section Definitions.

  Context {C : PreCategory} {P : C -> Type} `{forall c, Le (P c)}
    (rx : forall a b : C, hom a b -> P b -> P a).

  (** Hyland, Johnstone and Pitts's Definition 1.2 (iii), with the code
      [{φ}] chosen. *)
  Record GenericPredicate (S : C) (σ : P S) := {
    gp_code : forall {Γ : C}, P Γ -> hom Γ S ;
    gp_le_code : forall {Γ : C} (φ : P Γ), φ ≤ rx _ _ (gp_code φ) σ ;
    gp_code_le : forall {Γ : C} (φ : P Γ), rx _ _ (gp_code φ) σ ≤ φ }.

End Definitions.

Arguments GenericPredicate {C P _} rx {S} σ.
Arguments gp_code {C P _ rx S σ} _ {Γ} φ.
Arguments gp_le_code {C P _ rx S σ} _ {Γ} φ.
Arguments gp_code_le {C P _ rx S σ} _ {Γ} φ.

(** * 2. The generic predicate of a tripos *)

Section Generic.

  Context {C : PreCategory} {BP : forall a b : C, BinProduct a b}
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod BP a b) -> P a}
    {eq0 : forall a b : C, P (hd_prod BP a b) -> P (hd_prod BP (hd_prod BP a b) b)}
    (D : IsFoHyperdoctrine BP P rx0 imp0 ex0 all0 eq0).

  Local Notation rx := (rx0 _ _).

  Local Instance gp_heyting_fibre (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).

  Section Terminal.

    Context (T : PowerObjects BP rx0) {z : C} (tz : IsTerminal z).

    Local Notation bang a := (@center _ (tz a)).

    (** [⟨id, !⟩ : a -> a × 1]. *)
    Local Notation unit_r a := (bp_pair (BP a z) (cat_id a) (bang a)).

    (** The predicate [⟨id, !⟩^*(∈_1)] on [P1]. *)
    Definition tp_generic_pred : P (tp_pow T z) := rx (unit_r (tp_pow T z)) (tp_mem T z).

    Definition tp_generic_code {Γ : C} (φ : P Γ) : hom Γ (tp_pow T z)
      := tp_compr T (rx (hd_pr1 BP (b := z)) φ).

    Lemma tp_generic_square {Γ : C} (f : hom Γ (tp_pow T z))
      : cat_comp f (unit_r (tp_pow T z)) = cat_comp (unit_r Γ) (hd_times BP z f).
    Proof.
      apply (bp_unique (BP (tp_pow T z) z)).
      - refine (assoc' _ _ _ @ ap (cat_comp f) (bp_pair_pr1 _ _ _) @ id_right f @ _).
        refine (_ @ assoc _ _ _).
        refine (_ @ (ap (cat_comp _) (hd_times_pr1 BP z f))^).
        refine (_ @ assoc' _ _ _).
        exact ((id_left f)^ @ ap (fun h => cat_comp h f) (bp_pair_pr1 _ _ _)^).
      - exact (@path_contr _ (tz Γ) _ _).
    Qed.

    Theorem tripos_generic : GenericPredicate rx0 tp_generic_pred.
    Proof.
      snapply Build_GenericPredicate.
      - exact (@tp_generic_code).
      - intros Γ φ. unfold tp_generic_pred.
        refine (le_trans (ipo_le_id (hd_indexed D) φ) _).
        refine (le_trans (fst (hd_rx_path_comp D (bp_pair_pr1 _ _ _)^ φ)) _).
        refine (le_trans (hd_rx_mono D _ (tp_le_compr T _)) _).
        exact (hd_rx_square D (tp_generic_square _)^ _).
      - intros Γ φ. unfold tp_generic_pred.
        refine (le_trans (hd_rx_square D (tp_generic_square _) _) _).
        refine (le_trans (hd_rx_mono D _ (tp_compr_le T _)) _).
        refine (le_trans (snd (hd_rx_path_comp D (bp_pair_pr1 _ _ _)^ φ)) _).
        exact (ipo_id_le (hd_indexed D) φ).
    Defined. (* data: its codes and comprehensions are computed with *)

  End Terminal.

  (** * 3. Power objects from a generic predicate and exponentials *)

  Section Exponentials.

    Context {S : C} {σ : P S} (G : GenericPredicate rx0 σ)
      (E : forall X : C, Exponential BP X S).

    Definition gp_mem (X : C) : P (hd_prod BP (exp_ob (E X)) X) := rx (exp_eval (E X)) σ.

    Lemma gp_compr_square {Γ X : C} (R : P (hd_prod BP Γ X))
      : cat_comp (hd_times BP X (exp_lam (E X) (gp_code G R))) (exp_eval (E X)) = gp_code G R.
    Proof.
      exact (ap (fun h => cat_comp h _) (hd_times_bp_map BP X _) @ exp_beta (E X) _).
    Qed.

    Theorem generic_power_objects : PowerObjects BP rx0.
    Proof.
      snapply Build_PowerObjects.
      - exact (fun X => exp_ob (E X)).
      - exact gp_mem.
      - exact (fun Γ X R => exp_lam (E X) (gp_code G R)).
      - intros Γ X R. unfold gp_mem.
        refine (le_trans (gp_le_code G R) _).
        exact (fst (hd_rx_path_comp D (gp_compr_square R)^ σ)).
      - intros Γ X R. unfold gp_mem.
        refine (le_trans _ (gp_code_le G R)).
        exact (snd (hd_rx_path_comp D (gp_compr_square R)^ σ)).
    Defined. (* data: its codes and comprehensions are computed with *)

  End Exponentials.

End Generic.

(** * 4. Examples *)

Section Examples.

  Context {C : PreCategory} {BP : forall a b : C, BinProduct a b}
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod BP a b) -> P a}
    {eq0 : forall a b : C, P (hd_prod BP a b) -> P (hd_prod BP (hd_prod BP a b) b)}
    (D : IsFoHyperdoctrine BP P rx0 imp0 ex0 all0 eq0).

  (** The code of [φ] in [P1] is the comprehension of [φ] weakened to
      [Γ × 1]. *)
  Example tripos_generic_code (T : PowerObjects BP rx0) {z : C} (tz : IsTerminal z)
    {Γ : C} (φ : P Γ)
    : gp_code (tripos_generic D T tz) φ = tp_compr T (rx0 _ _ (hd_pr1 BP) φ) := idpath.

  (** From a generic predicate, [∈_X = ev^*(σ)] and [{R} = λ{R}]. *)
  Example generic_power_objects_mem {S : C} {σ : P S} (G : GenericPredicate rx0 σ)
    (E : forall X : C, Exponential BP X S) (X : C)
    : tp_mem (generic_power_objects D G E) X = rx0 _ _ (exp_eval (E X)) σ := idpath.

  Example generic_power_objects_compr {S : C} {σ : P S} (G : GenericPredicate rx0 σ)
    (E : forall X : C, Exponential BP X S) {Γ X : C} (R : P (hd_prod BP Γ X))
    : tp_compr (generic_power_objects D G E) R = exp_lam (E X) (gp_code G R) := idpath.

End Examples.
