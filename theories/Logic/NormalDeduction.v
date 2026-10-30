(** Normal natural deductions for first-order intuitionistic logic:
    verifications and uses, with weakening, substitution of terms, and
    substitution of a use for a hypothesis. A normal deduction is a
    verification [nf_up Γ φ], built upwards by introduction rules, which
    meets uses [ne_down Γ φ], built downwards from a hypothesis by
    elimination rules, only at atoms; the eliminations of [∨], [⊥] and
    [∃], whose conclusion is arbitrary, end a verification. A
    verification is a natural deduction with no introduction followed
    by an elimination of the same connective. [Logic/NormalForm] shows
    that verifications and G3 derive the same sequents, so that every
    natural deduction has a normal form.

    Original, following Pfenning, "Lecture notes on sequent calculus",
    15-317 Constructive Logic, Lecture 9 (Carnegie Mellon, 3 October
    2017), section 2 (pp. L9.2-L9.5), which sets each rule for
    verifications ([↑]) and uses ([↓]) beside its sequent rule, with
    footnote 1 on p. L9.5 for the stricter version where [↓↑] is used
    only at atoms. Those notes are propositional; the quantifier rules
    and the substitution lemmas are this file's.

    Contents:
    1. Verifications and uses
    2. Weakening
    3. Substitution of terms
    4. Substitution of uses for hypotheses

    Layer: Logic.
    Dependencies: Logic Syntax, ContextIncl, NaturalDeduction;
    TypeTheory Binding, Substitution; Hierarchy FinSets, List,
    ListLength; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax ContextIncl NaturalDeduction.

Local Open Scope list_scope.

(** * 1. Verifications and uses *)

Inductive nf_up {Sg : FolSig} : forall {n : nat}, list (form Sg n) -> form Sg n -> Type :=
| nfu_down {n} {Γ : list (form Sg n)} P ts : ne_down Γ (fatom P ts) -> nf_up Γ (fatom P ts)
| nfu_impI {n} {Γ : list (form Sg n)} {φ ψ} : nf_up (φ :: Γ) ψ -> nf_up Γ (fimp φ ψ)
| nfu_andI {n} {Γ : list (form Sg n)} {φ ψ} : nf_up Γ φ -> nf_up Γ ψ -> nf_up Γ (fand φ ψ)
| nfu_orI1 {n} {Γ : list (form Sg n)} {φ ψ} : nf_up Γ φ -> nf_up Γ (forr φ ψ)
| nfu_orI2 {n} {Γ : list (form Sg n)} {φ ψ} : nf_up Γ ψ -> nf_up Γ (forr φ ψ)
| nfu_orE {n} {Γ : list (form Sg n)} {φ ψ χ}
  : ne_down Γ (forr φ ψ) -> nf_up (φ :: Γ) χ -> nf_up (ψ :: Γ) χ -> nf_up Γ χ
| nfu_botE {n} {Γ : list (form Sg n)} {χ} : ne_down Γ fbot -> nf_up Γ χ
| nfu_allI {n} {Γ : list (form Sg n)} {φ} : nf_up (ctx_shift Γ) φ -> nf_up Γ (fall φ)
| nfu_exI {n} {Γ : list (form Sg n)} {φ} (t : term Sg n) : nf_up Γ (finst φ t) -> nf_up Γ (fex φ)
| nfu_exE {n} {Γ : list (form Sg n)} {φ χ}
  : ne_down Γ (fex φ) -> nf_up (φ :: ctx_shift Γ) (fshift χ) -> nf_up Γ χ
with ne_down {Sg : FolSig} : forall {n : nat}, list (form Sg n) -> form Sg n -> Type :=
| ned_ax {n} {Γ : list (form Sg n)} {φ} : InList φ Γ -> ne_down Γ φ
| ned_impE {n} {Γ : list (form Sg n)} {φ ψ} : ne_down Γ (fimp φ ψ) -> nf_up Γ φ -> ne_down Γ ψ
| ned_andE1 {n} {Γ : list (form Sg n)} {φ ψ} : ne_down Γ (fand φ ψ) -> ne_down Γ φ
| ned_andE2 {n} {Γ : list (form Sg n)} {φ ψ} : ne_down Γ (fand φ ψ) -> ne_down Γ ψ
| ned_allE {n} {Γ : list (form Sg n)} {φ} (t : term Sg n)
  : ne_down Γ (fall φ) -> ne_down Γ (finst φ t).

Arguments nfu_down {Sg n Γ} P ts _.
Arguments nfu_impI {Sg n Γ φ ψ} _.
Arguments nfu_andI {Sg n Γ φ ψ} _ _.
Arguments nfu_orI1 {Sg n Γ φ ψ} _.
Arguments nfu_orI2 {Sg n Γ φ ψ} _.
Arguments nfu_orE {Sg n Γ φ ψ χ} _ _ _.
Arguments nfu_botE {Sg n Γ χ} _.
Arguments nfu_allI {Sg n Γ φ} _.
Arguments nfu_exI {Sg n Γ φ} t _.
Arguments nfu_exE {Sg n Γ φ χ} _ _.
Arguments ned_ax {Sg n Γ φ} _.
Arguments ned_impE {Sg n Γ φ ψ} _ _.
Arguments ned_andE1 {Sg n Γ φ ψ} _.
Arguments ned_andE2 {Sg n Γ φ ψ} _.
Arguments ned_allE {Sg n Γ φ} t _.

(** [R x y ∧ R y x ⊢ R y x ∧ R x y] as a verification: each conjunct
    is a use of the hypothesis, met at an atom. *)
Example nf_up_and_swap
  : nf_up (fand (rel_atom (n := 2) var1 var0) (rel_atom var0 var1) :: nil)
      (fand (rel_atom var0 var1) (rel_atom var1 var0)).
Proof.
  apply nfu_andI.
  - exact (nfu_down _ _ (ned_andE2 (ned_ax (inlist_here _ _)))).
  - exact (nfu_down _ _ (ned_andE1 (ned_ax (inlist_here _ _)))).
Defined. (* data: a verification *)

Section NfNd.

  Context {Sg : FolSig}.

  (** A verification, and a use, are natural deductions. *)
  Fixpoint nf_up_nd {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (d : nf_up Γ φ)
    {struct d} : nd intu Γ φ
  with ne_down_nd {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (e : ne_down Γ φ)
    {struct e} : nd intu Γ φ.
  Proof.
    - destruct d as [n Γ P ts e | n Γ φ ψ d | n Γ φ ψ d1 d2 | n Γ φ ψ d | n Γ φ ψ d
                    | n Γ φ ψ χ e d1 d2 | n Γ χ e | n Γ φ d | n Γ φ t d | n Γ φ χ e d].
      + exact (ne_down_nd _ _ _ e).
      + exact (nd_impI (nf_up_nd _ _ _ d)).
      + exact (nd_andI (nf_up_nd _ _ _ d1) (nf_up_nd _ _ _ d2)).
      + exact (nd_orI1 (nf_up_nd _ _ _ d)).
      + exact (nd_orI2 (nf_up_nd _ _ _ d)).
      + exact (nd_orE (ne_down_nd _ _ _ e) (nf_up_nd _ _ _ d1) (nf_up_nd _ _ _ d2)).
      + exact (nd_botE (ne_down_nd _ _ _ e)).
      + exact (nd_allI (nf_up_nd _ _ _ d)).
      + exact (nd_exI t (nf_up_nd _ _ _ d)).
      + exact (nd_exE (ne_down_nd _ _ _ e) (nf_up_nd _ _ _ d)).
    - destruct e as [n Γ φ i | n Γ φ ψ e d | n Γ φ ψ e | n Γ φ ψ e | n Γ φ t e].
      + exact (nd_ax i).
      + exact (nd_impE (ne_down_nd _ _ _ e) (nf_up_nd _ _ _ d)).
      + exact (nd_andE1 (ne_down_nd _ _ _ e)).
      + exact (nd_andE2 (ne_down_nd _ _ _ e)).
      + exact (nd_allE t (ne_down_nd _ _ _ e)).
  Defined. (* data: the natural deduction is the result *)

End NfNd.

(** * 2. Weakening *)

Section NfWeaken.

  Context {Sg : FolSig}.

  Fixpoint nf_weaken {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (d : nf_up Γ χ)
    {struct d} : forall Δ, ctx_incl Γ Δ -> nf_up Δ χ
  with ne_weaken {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (e : ne_down Γ χ)
    {struct e} : forall Δ, ctx_incl Γ Δ -> ne_down Δ χ.
  Proof.
    - destruct d as [n Γ P ts e | n Γ φ ψ d | n Γ φ ψ d1 d2 | n Γ φ ψ d | n Γ φ ψ d
                    | n Γ φ ψ χ e d1 d2 | n Γ χ e | n Γ φ d | n Γ φ t d | n Γ φ χ e d];
        intros Δ h.
      + exact (nfu_down P ts (ne_weaken _ _ _ e Δ h)).
      + exact (nfu_impI (nf_weaken _ _ _ d _ (ctx_incl_cons φ h))).
      + exact (nfu_andI (nf_weaken _ _ _ d1 Δ h) (nf_weaken _ _ _ d2 Δ h)).
      + exact (nfu_orI1 (nf_weaken _ _ _ d Δ h)).
      + exact (nfu_orI2 (nf_weaken _ _ _ d Δ h)).
      + exact (nfu_orE (ne_weaken _ _ _ e Δ h) (nf_weaken _ _ _ d1 _ (ctx_incl_cons φ h))
                 (nf_weaken _ _ _ d2 _ (ctx_incl_cons ψ h))).
      + exact (nfu_botE (ne_weaken _ _ _ e Δ h)).
      + exact (nfu_allI (nf_weaken _ _ _ d _ (ctx_incl_shift h))).
      + exact (nfu_exI t (nf_weaken _ _ _ d Δ h)).
      + exact (nfu_exE (ne_weaken _ _ _ e Δ h)
                 (nf_weaken _ _ _ d _ (ctx_incl_cons φ (ctx_incl_shift h)))).
    - destruct e as [n Γ φ i | n Γ φ ψ e d | n Γ φ ψ e | n Γ φ ψ e | n Γ φ t e];
        intros Δ h.
      + exact (ned_ax (h _ i)).
      + exact (ned_impE (ne_weaken _ _ _ e Δ h) (nf_weaken _ _ _ d Δ h)).
      + exact (ned_andE1 (ne_weaken _ _ _ e Δ h)).
      + exact (ned_andE2 (ne_weaken _ _ _ e Δ h)).
      + exact (ned_allE t (ne_weaken _ _ _ e Δ h)).
  Defined. (* data: the weakened verification is the result *)

End NfWeaken.

(** * 3. Substitution of terms *)

Section NfSubst.

  Context `{Funext} {Sg : FolSig}.

  Fixpoint nf_subst {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (d : nf_up Γ χ)
    {struct d} : forall {n'} (σ : Fin n -> term Sg n'), nf_up (ctx_subst Γ σ) (fsubst χ σ)
  with ne_subst {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (e : ne_down Γ χ)
    {struct e} : forall {n'} (σ : Fin n -> term Sg n'), ne_down (ctx_subst Γ σ) (fsubst χ σ).
  Proof.
    - destruct d as [n Γ P ts e | n Γ φ ψ d | n Γ φ ψ d1 d2 | n Γ φ ψ d | n Γ φ ψ d
                    | n Γ φ ψ χ e d1 d2 | n Γ χ e | n Γ φ d | n Γ φ t d | n Γ φ χ e d];
        intros n' σ; cbn.
      + exact (nfu_down _ _ (ne_subst _ _ _ e _ σ)).
      + exact (nfu_impI (nf_subst _ _ _ d _ σ)).
      + exact (nfu_andI (nf_subst _ _ _ d1 _ σ) (nf_subst _ _ _ d2 _ σ)).
      + exact (nfu_orI1 (nf_subst _ _ _ d _ σ)).
      + exact (nfu_orI2 (nf_subst _ _ _ d _ σ)).
      + exact (nfu_orE (ne_subst _ _ _ e _ σ) (nf_subst _ _ _ d1 _ σ) (nf_subst _ _ _ d2 _ σ)).
      + exact (nfu_botE (ne_subst _ _ _ e _ σ)).
      + apply nfu_allI.
        exact (transport (fun Δ => nf_up Δ _) (ctx_shift_fsubst Γ σ) (nf_subst _ _ _ d _ _)).
      + apply (nfu_exI (subst t σ)).
        exact (transport (nf_up _) (fsubst_finst φ t σ) (nf_subst _ _ _ d _ σ)).
      + apply (nfu_exE (ne_subst _ _ _ e _ σ)).
        refine (transport (fun Δ => nf_up (_ :: Δ) _) (ctx_shift_fsubst Γ σ) _).
        exact (transport (nf_up _) (fsubst_fshift χ σ) (nf_subst _ _ _ d _ (lift_sub 1 σ))).
    - destruct e as [n Γ φ i | n Γ φ ψ e d | n Γ φ ψ e | n Γ φ ψ e | n Γ φ t e];
        intros n' σ; cbn.
      + exact (ned_ax (inlist_map _ Γ _ i)).
      + exact (ned_impE (ne_subst _ _ _ e _ σ) (nf_subst _ _ _ d _ σ)).
      + exact (ned_andE1 (ne_subst _ _ _ e _ σ)).
      + exact (ned_andE2 (ne_subst _ _ _ e _ σ)).
      + exact (transport (ne_down _) (fsubst_finst φ t σ)^
                 (ned_allE (subst t σ) (ne_subst _ _ _ e _ σ))).
  Defined. (* data: the substituted verification is the result *)

  Corollary ne_shift {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (e : ne_down Γ χ)
    : ne_down (ctx_shift Γ) (fshift χ).
  Proof.
    exact (ne_subst e (fun x => tvar (fin_incl x))).
  Defined. (* data: the shifted use is the result *)

End NfSubst.

(** * 4. Substitution of uses for hypotheses *)

(** A use, over [Δ], of each hypothesis of [Γ]. *)
Definition ctx_uses {Sg : FolSig} {n : nat} (Γ Δ : list (form Sg n)) : Type
  := forall φ, InList φ Γ -> ne_down Δ φ.

(** The hypotheses of a list are uses over a wider list. *)
Example ctx_uses_incl {Sg : FolSig} {n : nat} {Γ Δ : list (form Sg n)} (h : ctx_incl Γ Δ)
  : ctx_uses Γ Δ
  := fun φ i => ned_ax (h φ i).

Section NfHsubst.

  Context `{Funext} {Sg : FolSig}.

  Lemma ctx_uses_cons {n : nat} (φ : form Sg n) {Γ Δ : list (form Sg n)}
    (h : ctx_uses Γ Δ) : ctx_uses (φ :: Γ) (φ :: Δ).
  Proof.
    intros ψ [p | i].
    - destruct p. exact (ned_ax (inlist_here φ Δ)).
    - exact (ne_weaken (h ψ i) _ (ctx_incl_tl φ Δ)).
  Defined. (* data: the uses are the result *)

  Lemma ctx_uses_shift {n : nat} {Γ Δ : list (form Sg n)} (h : ctx_uses Γ Δ)
    : ctx_uses (ctx_shift Γ) (ctx_shift Δ).
  Proof.
    intros ψ i. destruct (inlist_map' fshift Γ ψ i) as [φ [p j]].
    exact (transport (ne_down _) p (ne_shift (h φ j))).
  Defined. (* data: the uses are the result *)

  (** A use of [φ] for the head hypothesis. *)
  Lemma ctx_uses_head {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (e : ne_down Γ φ)
    : ctx_uses (φ :: Γ) Γ.
  Proof.
    intros ψ [p | i].
    - exact (transport (ne_down Γ) p e).
    - exact (ned_ax i).
  Defined. (* data: the uses are the result *)

  Fixpoint nf_hsubst {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (d : nf_up Γ χ)
    {struct d} : forall Δ, ctx_uses Γ Δ -> nf_up Δ χ
  with ne_hsubst {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (e : ne_down Γ χ)
    {struct e} : forall Δ, ctx_uses Γ Δ -> ne_down Δ χ.
  Proof.
    - destruct d as [n Γ P ts e | n Γ φ ψ d | n Γ φ ψ d1 d2 | n Γ φ ψ d | n Γ φ ψ d
                    | n Γ φ ψ χ e d1 d2 | n Γ χ e | n Γ φ d | n Γ φ t d | n Γ φ χ e d];
        intros Δ h.
      + exact (nfu_down P ts (ne_hsubst _ _ _ e Δ h)).
      + exact (nfu_impI (nf_hsubst _ _ _ d _ (ctx_uses_cons φ h))).
      + exact (nfu_andI (nf_hsubst _ _ _ d1 Δ h) (nf_hsubst _ _ _ d2 Δ h)).
      + exact (nfu_orI1 (nf_hsubst _ _ _ d Δ h)).
      + exact (nfu_orI2 (nf_hsubst _ _ _ d Δ h)).
      + exact (nfu_orE (ne_hsubst _ _ _ e Δ h) (nf_hsubst _ _ _ d1 _ (ctx_uses_cons φ h))
                 (nf_hsubst _ _ _ d2 _ (ctx_uses_cons ψ h))).
      + exact (nfu_botE (ne_hsubst _ _ _ e Δ h)).
      + exact (nfu_allI (nf_hsubst _ _ _ d _ (ctx_uses_shift h))).
      + exact (nfu_exI t (nf_hsubst _ _ _ d Δ h)).
      + exact (nfu_exE (ne_hsubst _ _ _ e Δ h)
                 (nf_hsubst _ _ _ d _ (ctx_uses_cons φ (ctx_uses_shift h)))).
    - destruct e as [n Γ φ i | n Γ φ ψ e d | n Γ φ ψ e | n Γ φ ψ e | n Γ φ t e];
        intros Δ h.
      + exact (h _ i).
      + exact (ned_impE (ne_hsubst _ _ _ e Δ h) (nf_hsubst _ _ _ d Δ h)).
      + exact (ned_andE1 (ne_hsubst _ _ _ e Δ h)).
      + exact (ned_andE2 (ne_hsubst _ _ _ e Δ h)).
      + exact (ned_allE t (ne_hsubst _ _ _ e Δ h)).
  Defined. (* data: the verification over [Δ] is the result *)

  (** A use of [φ] discharges the hypothesis [φ]. *)
  Corollary nf_up_use {n : nat} {Γ : list (form Sg n)} {φ χ : form Sg n}
    (e : ne_down Γ φ) (d : nf_up (φ :: Γ) χ) : nf_up Γ χ.
  Proof.
    exact (nf_hsubst d Γ (ctx_uses_head e)).
  Defined. (* data: the verification is the result *)

End NfHsubst.
