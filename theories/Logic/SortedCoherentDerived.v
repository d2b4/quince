(** Derived rules of Jacobs's many-typed coherent calculus
    ([Logic/SortedCoherentCalculus]): weakening by a whole proposition
    context ([scd_weaken_list]), moving a proposition along the context
    by exchanges ([scd_shift]), the hypothesis rule [Γ | Θ, φ ⊢ φ]
    ([scd_hyp]), Jacobs's contraction for types as an instance of
    substitution ([scd_contract_ty]) and distributivity of [∧] over [∨]
    ([scd_distr]), which the elimination rule of [∨] gives because it
    keeps the proposition context. Two derivations in the pointed magma
    signature compute.

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999): contraction for types in Fig. 3.1, p. 172, and the
    rules of Fig. 4.1, p. 225. The hypothesis rule and distributivity
    are not stated there; the derivation of distributivity is Quince's.

    Contents:
    1. Structural rules
    2. Distributivity
    3. Examples

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import List ListLength.
From Quince.Logic Require Import SortedRegularSyntax SortedCoherentSyntax SortedCoherentCalculus.
Local Open Scope list_scope.

Section Derived.

  Context {Sg : SortedSig} (A : CTheory Sg).

  (** * 1. Structural rules *)

  (** Weakening by a whole well-formed context. *)
  Lemma scd_weaken_list {Γ : SortedCtx Sg} (Ξ : list (scform Sg)) {Θ ψ}
    : CtxFvIn Ξ Γ -> scderiv A Γ Θ ψ -> scderiv A Γ (Ξ ++ Θ) ψ.
  Proof.
    induction Ξ as [| φ Ξ IH]; cbn.
    - intros _ d. exact d.
    - intros [hφ hΞ] d. exact (scd_weaken A (IH hΞ d) hφ).
  Defined. (* data: a derivation *)

  (** Moving the leftmost proposition to the right end, by exchanges. *)
  Lemma scd_shift {Γ : SortedCtx Sg} (Ξ Θ : list (scform Sg)) (φ : scform Sg) {ψ}
    : scderiv A Γ (Ξ ++ Θ ++ [φ]) ψ -> scderiv A Γ (Ξ ++ φ :: Θ) ψ.
  Proof.
    revert Ξ. induction Θ as [| χ Θ IH]; intros Ξ d.
    - exact d.
    - cbn in d. rewrite (app_assoc Ξ [χ] (Θ ++ [φ])) in d.
      pose proof (IH (Ξ ++ [χ]) d) as d'.
      rewrite <- (app_assoc Ξ [χ] (φ :: Θ)) in d'.
      exact (scd_exchange A Ξ Θ χ φ d').
  Defined. (* data: a derivation *)

  (** [Γ | Θ, φ ⊢ φ]. *)
  Definition scd_hyp {Γ : SortedCtx Sg} {Θ : list (scform Sg)} {φ : scform Sg}
    (hΘ : CtxFvIn Θ Γ) (hφ : CFvIn φ Γ) : scderiv A Γ (φ :: Θ) φ
    := scd_shift nil Θ φ (scd_weaken_list Θ hΘ (scd_ident A hφ)).

  (** Jacobs's contraction for types, from substitution:
      [Γ, x : σ, y : σ | Θ ⊢ ψ] gives [Γ, x : σ | Θ[x/y] ⊢ ψ[x/y]]. *)
  Definition scd_contract_ty {Γ : SortedCtx Sg} (X : ss_sort Sg) (i j : nat) {Θ ψ}
    (d : scderiv A ((X, j) :: (X, i) :: Γ) Θ ψ)
    (hΘ : for_all (CSubstitutable j (stvar X i)) Θ) (hψ : CSubstitutable j (stvar X i) ψ)
    : scderiv A ((X, i) :: Γ) (list_map (scfsubst j (stvar X i)) Θ) (scfsubst j (stvar X i) ψ)
    := scd_subst A nil nil ((X, i) :: Γ) j (stvar X i) d hΘ hψ (fun x e => inl e).

  (** * 2. Distributivity *)

  (** Distributivity: [Γ | φ ∧ (ψ ∨ χ) ⊢ (φ ∧ ψ) ∨ (φ ∧ χ)]. *)
  Definition scd_distr {Γ : SortedCtx Sg} {φ ψ χ : scform Sg}
    (hφ : CFvIn φ Γ) (hψ : CFvIn ψ Γ) (hχ : CFvIn χ Γ)
    : scderiv A Γ [scfand φ (scfor ψ χ)] (scfor (scfand φ ψ) (scfand φ χ)).
  Proof.
    set (a := scfand φ (scfor ψ χ)).
    assert (ha : CFvIn a Γ).
    { intros x [h | [h | h]]; [exact (hφ x h) | exact (hψ x h) | exact (hχ x h)]. }
    assert (hφψ : CFvIn (scfand φ ψ) Γ).
    { intros x [h | h]; [exact (hφ x h) | exact (hψ x h)]. }
    assert (hφχ : CFvIn (scfand φ χ) Γ).
    { intros x [h | h]; [exact (hφ x h) | exact (hχ x h)]. }
    (* [φ] from [a], under one more hypothesis [θ] *)
    assert (fst_a : forall θ, CFvIn θ Γ -> scderiv A Γ [θ, a] φ).
    { intros θ hθ. exact (scd_weaken A (scd_and_l A (scd_ident A ha)) hθ). }
    apply (scd_contract A).
    refine (scd_cut A (Θ := [a]) (Θ' := [a]) (scd_and_r A (scd_ident A ha)) _).
    apply (scd_or_elim A).
    - apply (scd_or_l A); [| exact hφχ].
      exact (scd_and A (fst_a ψ hψ) (scd_hyp (Θ := [a]) (ha, tt) hψ)).
    - apply (scd_or_r A); [| exact hφψ].
      exact (scd_and A (fst_a χ hχ) (scd_hyp (Θ := [a]) (ha, tt) hχ)).
  Defined. (* data: a derivation *)

End Derived.

(** * 3. Examples *)

(** [x₀ | ⊢ ∃x₁. x₀ = x₁] in the pointed magma signature: [∃]
    introduction at the term [x₀], after reflexivity. *)
Example scd_exists_equal
  : scderiv (cempty_theory pointed_magma_rsig) [(pm_sort, 0%nat)] nil
      (scfex pm_sort 1 (scfeq pm_sort (stvar pm_sort 0) (stvar pm_sort 1)))
  := scd_ex_intro _ (Γ := [(pm_sort, 0%nat)]) pm_sort 1 (stvar pm_sort 0)
       (scfeq pm_sort (stvar pm_sort 0) (stvar pm_sort 1)) (fun x e => inl e) tt
       (scd_eq_refl _ (Γ := [(pm_sort, 0%nat)]) (Θ := nil) pm_sort (stvar pm_sort 0) (fun x e => inl e) tt).

(** [x₀ | x₀ = x₀ ∨ ⊥ ⊢ x₀ = x₀], by [∨] elimination. *)
Example scd_refl_or_bot
  : scderiv (cempty_theory pointed_magma_rsig) [(pm_sort, 0%nat)] [refl_or_bot]
      (scfeq pm_sort (stvar pm_sort 0) (stvar pm_sort 0)).
Proof.
  assert (h : CFvIn (scfeq pm_sort (stvar pm_sort 0) (stvar pm_sort 0)) [(pm_sort, 0%nat)]).
  { intros x [e | e]; exact (inl e). }
  exact (scd_or_elim _ (scd_ident _ h) (scd_bot _ (Θ := nil) tt h)).
Defined. (* data: a derivation *)
