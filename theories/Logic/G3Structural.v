(** The structural rules of the intuitionistic sequent calculus G3 of
    [Logic/SequentG3]: weakening along an inclusion of hypothesis lists
    ([ctx_incl]), with the inclusions it needs, contraction, and
    substitution of terms for the free variables, with shifting and
    instantiation as its cases. Substitution keeps a formula's shape
    ([shape_fsubst]), which the induction for cut in
    [Logic/CutAdmissible] uses.

    Original, following Pfenning, "Lecture notes on sequent calculus",
    15-317 Constructive Logic, Lecture 9 (Carnegie Mellon, 3 October
    2017), Theorems 4 and 5 (weakening and contraction, p. L9.7). Those
    notes are propositional; substitution is this file's. Moved here
    from [Logic/CutAdmissible], sections 1 and 2, on 2026-10-30.

    Contents:
    1. Weakening and contraction
    2. Substitution

    Layer: Logic.
    Dependencies: Logic Syntax, NaturalDeduction, SequentG3; TypeTheory
    Binding, Substitution; Hierarchy FinSets, List, ListLength; HoTT
    Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction SequentG3.

Local Open Scope list_scope.

(** * 1. Weakening and contraction *)

Section Weakening.

  Context {Sg : FolSig}.

  Theorem g3i_weaken {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (d : g3i Γ χ)
    : forall Δ, ctx_incl Γ Δ -> g3i Δ χ.
  Proof.
    induction d as [n Γ P ts i | n Γ χ i | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ ψ χ i d IH
                   | n Γ φ ψ d IH | n Γ φ ψ d IH | n Γ φ ψ χ i d1 IH1 d2 IH2
                   | n Γ φ ψ d IH | n Γ φ ψ χ i d1 IH1 d2 IH2 | n Γ φ d IH
                   | n Γ φ χ t i d IH | n Γ φ t d IH | n Γ φ χ i d IH]; intros Δ h.
    - exact (g3_ax P ts (h _ i)).
    - exact (g3_botL (h _ i)).
    - exact (g3_andR (IH1 Δ h) (IH2 Δ h)).
    - exact (g3_andL (h _ i) (IH _ (ctx_incl_cons φ (ctx_incl_cons ψ h)))).
    - exact (g3_orR1 (IH Δ h)).
    - exact (g3_orR2 (IH Δ h)).
    - exact (g3_orL (h _ i) (IH1 _ (ctx_incl_cons φ h)) (IH2 _ (ctx_incl_cons ψ h))).
    - exact (g3_impR (IH _ (ctx_incl_cons φ h))).
    - exact (g3_impL (h _ i) (IH1 Δ h) (IH2 _ (ctx_incl_cons ψ h))).
    - exact (g3_allR (IH _ (ctx_incl_shift h))).
    - exact (g3_allL t (h _ i) (IH _ (ctx_incl_cons _ h))).
    - exact (g3_exR t (IH Δ h)).
    - exact (g3_exL (h _ i) (IH _ (ctx_incl_cons φ (ctx_incl_shift h)))).
  Defined. (* data: a derivation is data, and the weakened one is the result *)

  Lemma ctx_incl_trans {n : nat} {Γ Δ Θ : list (form Sg n)}
    (h : ctx_incl Γ Δ) (k : ctx_incl Δ Θ) : ctx_incl Γ Θ.
  Proof.
    intros ψ i. exact (k ψ (h ψ i)).
  Defined. (* data: membership is proof-relevant *)

  (** A hypothesis already in the list may be dropped from its head. *)
  Lemma ctx_incl_absorb {n : nat} {φ : form Sg n} {Γ : list (form Sg n)} (i : InList φ Γ)
    : ctx_incl (φ :: Γ) Γ.
  Proof.
    intros ψ [p | j].
    - exact (transport (fun x => InList x Γ) p i).
    - exact j.
  Defined. (* data: membership is proof-relevant *)

  (** A hypothesis added under the head. *)
  Lemma ctx_incl_under {n : nat} (φ : form Sg n) {A : form Sg n} {Δ Γ : list (form Sg n)}
    (h : ctx_incl Δ (A :: Γ)) : ctx_incl (φ :: Δ) (A :: φ :: Γ).
  Proof.
    intros ψ [p | i].
    - exact (inr (inl p)).
    - destruct (h ψ i) as [q | j].
      + exact (inl q).
      + exact (inr (inr j)).
  Defined. (* data: membership is proof-relevant *)

  Lemma ctx_incl_swap {n : nat} (φ ψ : form Sg n) (Γ : list (form Sg n))
    : ctx_incl (φ :: ψ :: Γ) (ψ :: φ :: Γ).
  Proof.
    intros χ [p | [p | i]].
    - exact (inr (inl p)).
    - exact (inl p).
    - exact (inr (inr i)).
  Defined. (* data: membership is proof-relevant *)

  Corollary g3i_contract {n : nat} {Γ : list (form Sg n)} {φ χ : form Sg n}
    (d : g3i (φ :: φ :: Γ) χ) : g3i (φ :: Γ) χ.
  Proof.
    exact (g3i_weaken d _ (ctx_incl_absorb (inlist_here φ Γ))).
  Defined. (* data: the contracted derivation is the result *)

End Weakening.

(** [R x y, R x y ⇒ R x y] contracts to [R x y ⇒ R x y], still by the
    atomic identity. *)
Example g3i_contract_ax
  : g3i (rel_atom (n := 2) var0 var1 :: nil) (rel_atom var0 var1)
  := g3i_contract (g3_ax _ _ (inlist_here _ _)).

(** * 2. Substitution *)

Section G3Subst.

  Context `{Funext} {Sg : FolSig}.

  Theorem g3i_subst {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (d : g3i Γ χ)
    : forall {n'} (σ : Fin n -> term Sg n'), g3i (ctx_subst Γ σ) (fsubst χ σ).
  Proof.
    induction d as [n Γ P ts i | n Γ χ i | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ ψ χ i d IH
                   | n Γ φ ψ d IH | n Γ φ ψ d IH | n Γ φ ψ χ i d1 IH1 d2 IH2
                   | n Γ φ ψ d IH | n Γ φ ψ χ i d1 IH1 d2 IH2 | n Γ φ d IH
                   | n Γ φ χ t i d IH | n Γ φ t d IH | n Γ φ χ i d IH]; intros n' σ; cbn.
    - apply g3_ax. exact (inlist_map _ Γ _ i).
    - exact (g3_botL (inlist_map _ Γ _ i)).
    - exact (g3_andR (IH1 _ σ) (IH2 _ σ)).
    - exact (g3_andL (inlist_map _ Γ _ i) (IH _ σ)).
    - exact (g3_orR1 (IH _ σ)).
    - exact (g3_orR2 (IH _ σ)).
    - exact (g3_orL (inlist_map _ Γ _ i) (IH1 _ σ) (IH2 _ σ)).
    - exact (g3_impR (IH _ σ)).
    - exact (g3_impL (inlist_map _ Γ _ i) (IH1 _ σ) (IH2 _ σ)).
    - apply g3_allR. exact (transport (fun Δ => g3i Δ _) (ctx_shift_fsubst Γ σ) (IH _ _)).
    - refine (g3_allL (subst t σ) (inlist_map _ Γ _ i) _).
      exact (transport (fun ψ => g3i (ψ :: _) _) (fsubst_finst φ t σ) (IH _ σ)).
    - apply (g3_exR (subst t σ)).
      exact (transport (g3i _) (fsubst_finst φ t σ) (IH _ σ)).
    - apply (g3_exL (inlist_map _ Γ _ i)).
      refine (transport (fun Δ => g3i (_ :: Δ) _) (ctx_shift_fsubst Γ σ) _).
      exact (transport (g3i _) (fsubst_fshift χ σ) (IH _ (lift_sub 1 σ))).
  Defined. (* data: a derivation is data, and the substituted one is the result *)

  Corollary g3i_shift {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (d : g3i Γ χ)
    : g3i (ctx_shift Γ) (fshift χ).
  Proof.
    exact (g3i_subst d (fun x => tvar (fin_incl x))).
  Defined. (* data: the shifted derivation is the result *)

  (** Shifting and then instantiating the new variable gives the list
      back. *)
  Lemma ctx_subst_shift_inst {n : nat} (Γ : list (form Sg n)) (t : term Sg n)
    : ctx_subst (ctx_shift Γ) (inst_sub t) = Γ.
  Proof.
    induction Γ as [|ψ Γ IH].
    - reflexivity.
    - exact (ap011 cons (finst_fshift ψ t) IH).
  Qed.

  (** A derivation over the shifted hypotheses, with the new variable
      instantiated at [t]. *)
  Corollary g3i_inst {n : nat} {Γ : list (form Sg n)} {φ : form Sg (S n)} {χ : form Sg n}
    (t : term Sg n) (d : g3i (φ :: ctx_shift Γ) (fshift χ))
    : g3i (finst φ t :: Γ) χ.
  Proof.
    refine (transport (fun Δ => g3i (_ :: Δ) _) (ctx_subst_shift_inst Γ t) _).
    exact (transport (g3i _) (finst_fshift χ t) (g3i_subst d (inst_sub t))).
  Defined. (* data: the instantiated derivation is the result *)

  (** Substitution changes no connective or quantifier. *)
  Lemma shape_fsubst {m : nat} (φ : form Sg m) {n : nat} (σ : Fin m -> term Sg n)
    : form_shape (fsubst φ σ) = form_shape φ.
  Proof.
    revert n σ.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; intros n σ; cbn.
    - reflexivity.
    - reflexivity.
    - exact (ap011 sh_imp (IHφ _ _) (IHψ _ _)).
    - exact (ap011 sh_and (IHφ _ _) (IHψ _ _)).
    - exact (ap011 sh_or (IHφ _ _) (IHψ _ _)).
    - exact (ap sh_all (IH _ _)).
    - exact (ap sh_ex (IH _ _)).
  Qed.

End G3Subst.
