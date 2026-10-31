(** Completeness of classical natural deduction for Tarski semantics,
    in the [→, ∧, ∀, ⊥] fragment, for open formulas over a finite
    context. A sequent [Γ ⊢ φ] at scope [n] is closed as the formula
    [∀ⁿ (ψ₁ → ⋯ → ψₖ → φ)]; validity carries over to the closure, the
    closed completeness of [TarskiComplete] derives it, and the
    derivation is instantiated back at the variables. So a valid
    sequent at any scope is derivable one scope up, and at a scope
    [S n] outright.

    The paper closes a theory, possibly infinite, with fresh Henkin
    constants (Lemma 26); a finite context needs no new constants, its
    universal closure being a closed formula of the same signature.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory
    (extended version)", arXiv 2006.04399v2, section 3.2, Lemma 26
    (p. 13), for finite contexts.

    Contents:
    1. Closing a sequent
    2. Validity of the closure
    3. Derivations from the closure
    4. Completeness for open formulas

    Layer: Logic.
    Dependencies: Logic Syntax, ContextIncl, Fragments,
    NaturalDeduction, KripkeModel, KripkeComplete, KripkeStability,
    TarskiModel, TarskiSound, HenkinSig, FormEnum, SyntacticModel,
    TarskiComplete; Combinatorics Maybe; TypeTheory Binding,
    Substitution; Hierarchy FinSets, FinSnoc, List; HoTT Basics, Types,
    Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc List.
From Quince.Combinatorics Require Import Maybe.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax ContextIncl Fragments NaturalDeduction KripkeModel
  KripkeComplete KripkeStability TarskiModel TarskiSound HenkinSig FormEnum SyntacticModel
  TarskiComplete.

Local Open Scope list_scope.

(** * 1. Closing a sequent *)

(** [ψ₁ → ⋯ → ψₖ → φ] for the context [ψ₁, …, ψₖ]. *)
Fixpoint fimps {Sg : FolSig} {n : nat} (Γ : list (form Sg n)) (φ : form Sg n) : form Sg n
  := match Γ with
     | nil => φ
     | ψ :: Γ' => fimp ψ (fimps Γ' φ)
     end.

Example fimps_two {Sg : FolSig} {n : nat} (ψ χ φ : form Sg n)
  : fimps (ψ :: χ :: nil) φ = fimp ψ (fimp χ φ)
  := idpath.

(** The universal closure, binding the innermost variable first. *)
Fixpoint fall_close {Sg : FolSig} (n : nat) : form Sg n -> form Sg 0
  := match n with
     | O => fun φ => φ
     | S n' => fun φ => fall_close n' (fall φ)
     end.

Example fall_close_rel : fall_close 2 (rel_atom var1 var0) = fall (fall (rel_atom var1 var0))
  := idpath.

Lemma fimps_neg_fragment {Sg : FolSig} {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
  (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ)
  : neg_fragment (fimps Γ φ).
Proof.
  induction Γ as [|ψ Γ IH]; cbn.
  - exact hφ.
  - exact (hΓ ψ (inlist_here ψ Γ), IH (fun χ i => hΓ χ (inlist_there ψ i))).
Defined. (* data: a membership witness *)

Lemma fall_close_neg_fragment {Sg : FolSig} (n : nat) (φ : form Sg n) (h : neg_fragment φ)
  : neg_fragment (fall_close n φ).
Proof.
  revert φ h. induction n as [|n IH]; intros φ h.
  - exact h.
  - exact (IH (fall φ) h).
Defined. (* data: a membership witness *)

Section TarskiOpen.

  Context `{Funext} {Sg : FolSig}.

  (** * 2. Validity of the closure *)

  Lemma tsat_fimps {D : Type} (M : TarskiStructure Sg D) (A : HProp) {n : nat}
    (Γ : list (form Sg n)) (φ : form Sg n) (ρ : Fin n -> D)
    (h : (forall ψ, InList ψ Γ -> tsat M A ψ ρ) -> tsat M A φ ρ)
    : tsat M A (fimps Γ φ) ρ.
  Proof.
    induction Γ as [|ψ Γ IH]; cbn.
    - exact (h (fun χ i => Empty_rec i)).
    - intro s. apply IH. intro c. apply h. intros χ [p | i].
      + destruct p. exact s.
      + exact (c χ i).
  Qed.

  Lemma tsat_fall_close {D : Type} (M : TarskiStructure Sg D) (A : HProp) {n : nat}
    (φ : form Sg n) (h : forall ρ : Fin n -> D, tsat M A φ ρ) (ρ0 : Fin 0 -> D)
    : tsat M A (fall_close n φ) ρ0.
  Proof.
    revert φ h. induction n as [|n IH]; intros φ h.
    - exact (h ρ0).
    - apply IH. intros ρ d. exact (h (fin_snoc ρ d)).
  Qed.

  Lemma tvalide_close {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (v : TValidE Γ φ)
    : TValidE nil (fall_close n (fimps Γ φ)).
  Proof.
    intros D M A d hE hC ρ0 _. apply tsat_fall_close. intro ρ.
    apply tsat_fimps. exact (v D M A d hE hC ρ).
  Qed.

  Lemma tvalidsf_close {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (v : TValidSF Γ φ)
    : TValidSF nil (fall_close n (fimps Γ φ)).
  Proof.
    intros D M A d hS hC ρ0 _. apply tsat_fall_close. intro ρ.
    apply tsat_fimps. exact (v D M A d hS hC ρ).
  Qed.

  (** * 3. Derivations from the closure *)

  Lemma nd_fimps (mo : ndmode) {n : nat} {Δ : list (form Sg n)} (Γ : list (form Sg n))
    {φ : form Sg n} (d : nd mo Δ (fimps Γ φ)) (c : forall ψ, InList ψ Γ -> nd mo Δ ψ)
    : nd mo Δ φ.
  Proof.
    induction Γ as [|ψ Γ IH]; cbn in d.
    - exact d.
    - exact (IH (nd_impE d (c ψ (inlist_here ψ Γ))) (fun χ i => c χ (inlist_there ψ i))).
  Defined. (* data: a derivation *)

  Lemma fsubst_fimps {m n : nat} (Γ : list (form Sg m)) (φ : form Sg m)
    (σ : Fin m -> term Sg n)
    : fsubst (fimps Γ φ) σ = fimps (list_map (fun ψ => fsubst ψ σ) Γ) (fsubst φ σ).
  Proof.
    induction Γ as [|ψ Γ IH].
    - reflexivity.
    - exact (ap (fimp (fsubst ψ σ)) IH).
  Qed.

  (** The closure instantiated at any terms. *)
  Lemma nd_fall_close (mo : ndmode) {n m : nat} (φ : form Sg n) {Δ : list (form Sg m)}
    (τ : Fin 0 -> term Sg m) (d : nd mo Δ (fsubst (fall_close n φ) τ))
    (σ : Fin n -> term Sg m) : nd mo Δ (fsubst φ σ).
  Proof.
    revert φ d σ. induction n as [|n IH]; intros φ d σ.
    - refine (transport (nd mo Δ) (fsubst_ext φ τ σ _) d). intros [].
    - refine (transport (nd mo Δ) _
                (nd_allE (σ var0) (IH (fall φ) d (fun x => σ (fin_incl x))))).
      refine (fsubst_fsubst _ _ _ @ _). apply fsubst_ext. intros [y | []].
      + exact (subst_rename _ _ _ @ subst_var _).
      + reflexivity.
  Defined. (* data: a derivation *)

  (** A derivation of the closure one scope up gives one of the
      sequent one scope up. *)
  Lemma nd_close (mo : ndmode) {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
    (d : nd mo nil (fshift (fall_close n (fimps Γ φ)))) : nd mo (ctx_shift Γ) (fshift φ).
  Proof.
    pose proof (nd_subst mo d (fun _ => tvar var0 : term Sg (S n))) as d1.
    pose proof (transport (nd mo nil) (fsubst_fsubst _ _ _) d1) as d2.
    pose proof (nd_weaken mo d2 (ctx_shift Γ) (ctx_incl_nil _)) as d3.
    pose proof (nd_fall_close mo _ _ d3 (fun x => tvar (fin_incl x))) as d4.
    refine (nd_fimps mo (ctx_shift Γ) (transport (nd mo _) (fsubst_fimps _ _ _) d4) _).
    intros ψ i. exact (nd_ax i).
  Defined. (* data: a derivation *)

  (** At a scope [S n], the extra variable is instantiated at [var0]. *)
  Lemma nd_unshift (mo : ndmode) {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
    (t : term Sg n) (d : nd mo (ctx_shift Γ) (fshift φ)) : nd mo Γ φ.
  Proof.
    pose proof (nd_subst mo d (inst_sub t)) as d1.
    refine (transport (fun Θ => nd mo Θ φ) _ (transport (nd mo _) (finst_fshift φ t) d1)).
    clear d d1. induction Γ as [|ψ Γ IH].
    - reflexivity.
    - exact (ap011 cons (finst_fshift ψ t) IH).
  Defined. (* data: a derivation *)

  (** * 4. Completeness for open formulas *)

  Context (fe : nat -> maybe (fol_func Sg)) (pe : nat -> maybe (fol_pred Sg))
    (hfe : forall f, Hits fe f) (hpe : forall P, Hits pe P).

  (** Fact 19 for formulas at any scope, constructively. *)
  Theorem tarski_complete_exploding_open {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
    (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ) (v : TValidE Γ φ)
    : merely (nd clas (ctx_shift Γ) (fshift φ)).
  Proof.
    pose proof (tarski_complete_exploding fe pe hfe hpe (Γ := nil) (fun ψ i => Empty_rec i)
                  (fall_close_neg_fragment n _ (fimps_neg_fragment Γ φ hΓ hφ))
                  (tvalide_close v)) as d.
    strip_truncations. exact (tr (nd_close clas d)).
  Qed.

  Theorem tarski_complete_exploding_succ {n : nat} {Γ : list (form Sg (S n))}
    {φ : form Sg (S n)} (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ)
    (v : TValidE Γ φ) : merely (nd clas Γ φ).
  Proof.
    pose proof (tarski_complete_exploding_open hΓ hφ v) as d.
    strip_truncations. exact (tr (nd_unshift clas (tvar var0) d)).
  Qed.

  (** Fact 13 for formulas at any scope. *)
  Theorem tarski_complete_std_nn_open {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
    (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ) (v : TValidSF Γ φ)
    : ~ ~ merely (nd clas (ctx_shift Γ) (fshift φ)).
  Proof.
    intro nd0.
    refine (tarski_complete_std_nn fe pe hfe hpe (Γ := nil) (fun ψ i => Empty_rec i)
              (fall_close_neg_fragment n _ (fimps_neg_fragment Γ φ hΓ hφ))
              (tvalidsf_close v) _).
    intro d. strip_truncations. exact (nd0 (tr (nd_close clas d))).
  Qed.

  Theorem tarski_complete_std_stable_open (hs : StableClas (Sg := Sg)) {n : nat}
    {Γ : list (form Sg n)} {φ : form Sg n} (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ)
    (hφ : neg_fragment φ) (v : TValidSF Γ φ) : merely (nd clas (ctx_shift Γ) (fshift φ)).
  Proof.
    exact (hs _ _ _ (tarski_complete_std_nn_open hΓ hφ v)).
  Qed.

End TarskiOpen.
