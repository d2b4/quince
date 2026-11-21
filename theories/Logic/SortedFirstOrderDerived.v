(** Derived rules of Jacobs's many-typed first-order calculus
    ([Logic/SortedFirstOrderCalculus]): weakening by a whole proposition
    context ([sfd_weaken_list]), moving a proposition along the context
    ([sfd_shift]) and the hypothesis rule [Γ | Θ, φ ⊢ φ] ([sfd_hyp]), as
    in [Logic/SortedCoherentDerived]; the rules of negation [¬φ = φ ⊃ ⊥]
    and [φ ⊢ ¬¬φ] ([sfd_not_not]); and Lemma 4.1.8, the rules for [∃]
    and [∀] as double rules, the [∃]-mate
    [Γ | Θ, ∃x : σ. ψ ⊢ φ] over [Γ, x : σ | Θ, ψ ⊢ φ]
    ([sfd_ex_mate_down], [sfd_ex_mate_up]) and the [∀]-mate
    [Γ | Θ ⊢ ∀x : σ. ψ] over [Γ, x : σ | Θ ⊢ ψ]
    ([sfd_all_mate_down], [sfd_all_mate_up]). Derivations in the pointed
    magma signature compute.

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999): negation, p. 224, the rules of Fig. 4.1, p. 225,
    and Lemma 4.1.8 with its proof, p. 230. Differences: Jacobs's
    [∀]-mate has [Θ, φ] where here a context [Θ] stands, which may be
    [φ :: Θ]; the upward directions ask that [x] not be in [Γ] and that
    the sequent below the line be well formed in [Γ], which Jacobs's
    concatenated context [Γ, x : σ] and his well-formed sequents give.
    Lemma 4.1.8 also says the converse, that the mates give Fig. 4.1's
    rules for [∃] and [∀]; that needs a calculus with the mates as
    primitive rules, which is not built here.

    Contents:
    1. Structural rules
    2. Negation
    3. The mate rules: Lemma 4.1.8
    4. Examples

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List ListLength.
From Quince.Logic Require Import SortedRegularSyntax
  SortedFirstOrderSyntax SortedFirstOrderCalculus.
Local Open Scope list_scope.

Section Derived.

  Context {Sg : SortedSig} (A : SFoTheory Sg).

  (** * 1. Structural rules *)

  (** Weakening by a whole well-formed context. *)
  Lemma sfd_weaken_list {Γ : SortedCtx Sg} (Ξ : list (sfoform Sg)) {Θ ψ}
    : FoCtxFvIn Ξ Γ -> sfoderiv A Γ Θ ψ -> sfoderiv A Γ (Ξ ++ Θ) ψ.
  Proof.
    induction Ξ as [| φ Ξ IH]; cbn.
    - intros _ d. exact d.
    - intros [hφ hΞ] d. exact (sfd_weaken A (IH hΞ d) hφ).
  Defined. (* data: a derivation *)

  (** Moving the rightmost proposition to the left, by exchanges. *)
  Lemma sfd_shift {Γ : SortedCtx Sg} (Ξ Θ : list (sfoform Sg)) (φ : sfoform Sg) {ψ}
    : sfoderiv A Γ (Ξ ++ Θ ++ [φ]) ψ -> sfoderiv A Γ (Ξ ++ φ :: Θ) ψ.
  Proof.
    revert Ξ. induction Θ as [| χ Θ IH]; intros Ξ d.
    - exact d.
    - cbn in d. rewrite (app_assoc Ξ [χ] (Θ ++ [φ])) in d.
      pose proof (IH (Ξ ++ [χ]) d) as d'.
      rewrite <- (app_assoc Ξ [χ] (φ :: Θ)) in d'.
      exact (sfd_exchange A Ξ Θ χ φ d').
  Defined. (* data: a derivation *)

  (** [Γ | Θ, φ ⊢ φ]. *)
  Definition sfd_hyp {Γ : SortedCtx Sg} {Θ : list (sfoform Sg)} {φ : sfoform Sg}
    (hΘ : FoCtxFvIn Θ Γ) (hφ : FoFvIn φ Γ) : sfoderiv A Γ (φ :: Θ) φ
    := sfd_shift nil Θ φ (sfd_weaken_list Θ hΘ (sfd_ident A hφ)).

  (** * 2. Negation *)

  (** [¬] introduction: from [Γ | Θ, φ ⊢ ⊥] to [Γ | Θ ⊢ ¬φ]. *)
  Definition sfd_not_intro {Γ Θ φ} (d : sfoderiv A Γ (φ :: Θ) sfobot)
    : sfoderiv A Γ Θ (sfo_not φ)
    := sfd_imp_intro A d.

  (** [¬] elimination: [¬φ] and [φ] give [⊥]. *)
  Definition sfd_not_elim {Γ Θ φ} (d : sfoderiv A Γ Θ (sfo_not φ)) (e : sfoderiv A Γ Θ φ)
    : sfoderiv A Γ Θ sfobot
    := sfd_imp_elim A d e.

  (** [Γ | Θ, φ ⊢ ¬¬φ]. *)
  Definition sfd_not_not {Γ : SortedCtx Sg} {Θ : list (sfoform Sg)} {φ : sfoform Sg}
    (hΘ : FoCtxFvIn Θ Γ) (hφ : FoFvIn φ Γ) : sfoderiv A Γ (φ :: Θ) (sfo_not (sfo_not φ)).
  Proof.
    assert (hn : FoFvIn (sfo_not φ) Γ).
    { intros x [h | []]. exact (hφ x h). }
    apply sfd_not_intro. apply (sfd_not_elim (φ := φ)).
    - exact (sfd_hyp (Θ := φ :: Θ) (hφ, hΘ) hn).
    - exact (sfd_weaken A (sfd_hyp hΘ hφ) hn).
  Defined. (* data: a derivation *)

  (** * 3. The mate rules: Lemma 4.1.8 *)

  (** A formula well formed in [Γ, x] has its [∃x] and [∀x] well formed
      in [Γ]. *)
  Lemma fofvin_bind {Γ : SortedCtx Sg} {X : ss_sort Sg} {i : nat} {ψ : sfoform Sg}
    : FoFvIn ψ ((X, i) :: Γ) -> FoFvIn (sfoex X i ψ) Γ.
  Proof.
    intros h x [hx n]. destruct (h x hx) as [e | h']; [destruct (n e) | exact h'].
  Qed.

  (** And back. *)
  Lemma fofvin_unbind {Γ : SortedCtx Sg} {X : ss_sort Sg} {i : nat} {ψ : sfoform Sg}
    : FoFvIn (sfoex X i ψ) Γ -> FoFvIn ψ ((X, i) :: Γ).
  Proof.
    intros h x hx. destruct (dec_svar (X, i) x) as [e | n].
    - exact (inl e).
    - exact (inr (h x (hx, n))).
  Qed.

  Context `{Funext}.

  (** [∀]-mate, downward: from [Γ | Θ ⊢ ∀x. ψ] to [Γ, x | Θ ⊢ ψ], by
      weakening and [∀] elimination at [x]. *)
  Definition sfd_all_mate_down {Γ Θ} (X : ss_sort Sg) (i : nat) (ψ : sfoform Sg)
    (d : sfoderiv A Γ Θ (sfoall X i ψ)) : sfoderiv A ((X, i) :: Γ) Θ ψ.
  Proof.
    pose proof (sfd_all_elim A X i (stvar X i) ψ (sfd_weaken_ty A (X, i) d)
                  (fun x e => inl e) (fosubstitutable_self i ψ)) as d'.
    rewrite sfosubst_self in d'. exact d'.
  Defined. (* data: a derivation *)

  (** [∀]-mate, upward: [∀] introduction. *)
  Definition sfd_all_mate_up {Γ Θ} (X : ss_sort Sg) (i : nat) (ψ : sfoform Sg)
    (d : sfoderiv A ((X, i) :: Γ) Θ ψ) (n : ~ InList ((X, i) : SVar Sg) Γ)
    (hΘ : FoCtxFvIn Θ Γ) : sfoderiv A Γ Θ (sfoall X i ψ)
    := sfd_all_intro A X i ψ d n hΘ.

  (** [∃]-mate, downward: from [Γ | Θ, ∃x. ψ ⊢ φ] to [Γ, x | Θ, ψ ⊢ φ],
      by cutting [Γ, x | ψ ⊢ ∃x. ψ], [∃] introduction at [x]. *)
  Definition sfd_ex_mate_down {Γ Θ} (X : ss_sort Sg) (i : nat) (ψ φ : sfoform Sg)
    (d : sfoderiv A Γ (sfoex X i ψ :: Θ) φ) : sfoderiv A ((X, i) :: Γ) (ψ :: Θ) φ.
  Proof.
    destruct (sfoderiv_fv A d) as [[hex _] _].
    assert (hψ : FoFvIn ψ ((X, i) :: Γ)) by exact (fofvin_unbind hex).
    assert (intro : sfoderiv A ((X, i) :: Γ) [ψ] (sfoex X i ψ)).
    { refine (sfd_ex_intro A (Γ := (X, i) :: Γ) X i (stvar X i) ψ (fun x e => inl e)
                (fosubstitutable_self i ψ) _).
      rewrite sfosubst_self. exact (sfd_ident A hψ). }
    exact (sfd_shift nil Θ ψ (sfd_cut A intro (sfd_weaken_ty A (X, i) d))).
  Defined. (* data: a derivation *)

  (** [∃]-mate, upward: [∃] elimination against [Γ | ∃x. ψ ⊢ ∃x. ψ]. *)
  Definition sfd_ex_mate_up {Γ Θ} (X : ss_sort Sg) (i : nat) (ψ φ : sfoform Sg)
    (d : sfoderiv A ((X, i) :: Γ) (ψ :: Θ) φ) (n : ~ InList ((X, i) : SVar Sg) Γ)
    (hΘ : FoCtxFvIn Θ Γ) (hφ : FoFvIn φ Γ) : sfoderiv A Γ (sfoex X i ψ :: Θ) φ.
  Proof.
    destruct (sfoderiv_fv A d) as [[hψ _] _].
    exact (sfd_shift nil Θ (sfoex X i ψ)
             (sfd_ex_elim A (Θ := [sfoex X i ψ]) X i ψ φ
                (sfd_ident A (fofvin_bind hψ)) d n hΘ hφ)).
  Defined. (* data: a derivation *)

End Derived.

(** * 4. Examples *)

Local Notation x0 := (stvar pm_sort 0).

(** [ | ⊢ ∀x₀. ¬¬(x₀ = x₀)] in the pointed magma signature: [∀]
    introduction over [x₀ | x₀ = x₀ ⊢ ¬¬(x₀ = x₀)], cut against
    reflexivity. *)
Example sfd_all_not_not_refl
  : sfoderiv (sfo_empty_theory pointed_magma_rsig) nil nil all_not_not_refl.
Proof.
  assert (h : FoFvIn (sfoeq pm_sort x0 x0) [(pm_sort, 0%nat)]).
  { intros x [e | e]; exact (inl e). }
  refine (sfd_all_intro _ (Γ := nil) (Θ := nil) pm_sort 0 _ _ (fun e => e) tt).
  exact (sfd_cut _ (Θ := nil) (Θ' := nil)
           (sfd_eq_refl _ (Γ := [(pm_sort, 0%nat)]) (Θ := nil) pm_sort x0 (fun x e => inl e) tt)
           (sfd_not_not _ (Θ := nil) tt h)).
Defined. (* data: a derivation *)

(** [ | ⊢ ¬⊥], [⊃] introduction over the identity on [⊥]. *)
Example sfd_not_bot
  : sfoderiv (sfo_empty_theory pointed_magma_rsig) nil nil (sfo_not sfobot)
  := sfd_not_intro _ (sfd_ident _ (Γ := nil) (ψ := sfobot) (fun x h => Empty_rec h)).

(** The [∀]-mate turns [ | ⊢ ∀x₀. ¬¬(x₀ = x₀)] into
    [x₀ | ⊢ ¬¬(x₀ = x₀)]. *)
Example sfd_not_not_refl `{Funext}
  : sfoderiv (sfo_empty_theory pointed_magma_rsig) [(pm_sort, 0%nat)] nil
      (sfo_not (sfo_not (sfoeq pm_sort x0 x0)))
  := sfd_all_mate_down _ pm_sort 0 _ sfd_all_not_not_refl.
