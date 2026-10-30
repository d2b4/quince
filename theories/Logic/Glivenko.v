(** The Gödel-Gentzen translation is correct, and Glivenko's theorem
    for formulas without [∀]. Classically [φ] and [gg φ] are
    equivalent, so [φ] is classically derivable from [Γ] exactly when
    [gg φ] is intuitionistically derivable from the translated context.
    Without universal quantifiers [gg φ] and [¬¬φ] are intuitionistically
    equivalent, since [¬¬] passes through [→], [∧], [∨] and [∃] but not
    through [∀]; then [φ] is classically derivable from such a [Γ]
    exactly when [¬¬φ] is intuitionistically derivable.

    Original, following Ferreira and Oliva, "On various negative
    translations", Classical Logic and Computation 2010, EPTCS 47
    (2011), pp. 21-33 (arXiv 1101.5442v1), p. 22: [CL ⊢ A] iff
    [IL ⊢ A^GG], and, through Kuroda's translation, [CL ⊢ A] iff
    [IL ⊢ ¬¬A] for [A] without universal quantifiers; the paper omits
    the proofs. Here both hold from a context, and Glivenko's theorem
    goes through [gg] and Lemma 1 (1)-(4) (p. 23), not Kuroda's
    translation.

    Contents:
    1. Contexts of derivable formulas
    2. Correctness
    3. Formulas without universal quantifiers
    4. Glivenko's theorem

    Layer: Logic.
    Dependencies: Logic Syntax, ContextIncl, NaturalDeduction,
    NdNegation, NegativeTranslation; TypeTheory Binding, Substitution;
    Hierarchy FinSets, List, ListLength; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax ContextIncl NaturalDeduction NdNegation NegativeTranslation.

Local Open Scope list_scope.

(** Formulas built without [∀]. *)
Fixpoint forall_free {Sg : FolSig} {n : nat} (φ : form Sg n) : Type
  := match φ with
     | @fbot _ _ => Unit
     | @fatom _ _ _ _ => Unit
     | @fimp _ _ φ ψ => (forall_free φ * forall_free ψ)%type
     | @fand _ _ φ ψ => (forall_free φ * forall_free ψ)%type
     | @forr _ _ φ ψ => (forall_free φ * forall_free ψ)%type
     | @fall _ _ _ => Empty
     | @fex _ _ φ => forall_free φ
     end.

Example forall_free_rel_total : forall_free rel_total = Empty := idpath.

Section Glivenko.

  Context `{Funext} {Sg : FolSig}.

  (** * 1. Contexts of derivable formulas *)

  (** A context whose members are all derivable from [Γ] may be
      replaced by [Γ]. *)
  Theorem nd_ctx_cut (m : ndmode) {n : nat} (Γ Δ : list (form Sg n))
    (h : forall ψ, InList ψ Δ -> nd m Γ ψ) {φ : form Sg n} (d : nd m Δ φ) : nd m Γ φ.
  Proof.
    revert φ d h. induction Δ as [|δ Δ IH]; intros φ d h.
    - exact (nd_weaken m d Γ (ctx_incl_nil Γ)).
    - exact (nd_impE (IH _ (nd_impI d) (fun ψ i => h ψ (inr i))) (h δ (inl idpath))).
  Defined. (* data: the derivation is the result *)

  (** The members of a translated context, from the translations of
      their sources. *)
  Lemma nd_ctx_map (m : ndmode) {n : nat} (Γ : list (form Sg n)) (f : form Sg n -> form Sg n)
    (h : forall χ, nd m Γ (fimp χ (f χ))) (ψ : form Sg n) (i : InList ψ (list_map f Γ))
    : nd m Γ ψ.
  Proof.
    destruct (inlist_map' f Γ ψ i) as [χ [e j]]. destruct e.
    exact (nd_impE (h χ) (nd_ax j)).
  Defined. (* data: a derivation *)

  (** * 2. Correctness *)

  Lemma nd_dne_imp {n : nat} (Γ : list (form Sg n)) (A : form Sg n)
    : nd clas Γ (fimp (fneg (fneg A)) A).
  Proof.
    apply nd_impI, nd_dne. nd_hyp.
  Defined. (* data: a derivation *)

  Theorem gg_equiv_clas {n : nat} (φ : form Sg n) (Γ : list (form Sg n))
    : nd clas Γ (fimp φ (gg φ)) * nd clas Γ (fimp (gg φ) φ).
  Proof.
    revert Γ.
    induction φ as [n | n P ts | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ
                   | n φ IH | n φ IH]; intro Γ; cbn.
    - exact (nd_imp_refl _ Γ fbot, nd_imp_refl _ Γ fbot).
    - exact (nd_dn_intro _ Γ _, nd_dne_imp Γ _).
    - exact (nd_imp_mono _ (snd (IHφ Γ)) (fst (IHψ Γ)),
             nd_imp_mono _ (fst (IHφ Γ)) (snd (IHψ Γ))).
    - exact (nd_and_mono _ (fst (IHφ Γ)) (fst (IHψ Γ)),
             nd_and_mono _ (snd (IHφ Γ)) (snd (IHψ Γ))).
    - exact (nd_comp _ (nd_or_mono _ (fst (IHφ Γ)) (fst (IHψ Γ))) (nd_dn_intro _ Γ _),
             nd_comp _ (nd_dn_mono _ (nd_or_mono _ (snd (IHφ Γ)) (snd (IHψ Γ))))
               (nd_dne_imp Γ _)).
    - exact (nd_all_mono _ (fun Δ => fst (IH Δ)), nd_all_mono _ (fun Δ => snd (IH Δ))).
    - exact (nd_comp _ (nd_ex_mono _ (fun Δ => fst (IH Δ))) (nd_dn_intro _ Γ _),
             nd_comp _ (nd_dn_mono _ (nd_ex_mono _ (fun Δ => snd (IH Δ)))) (nd_dne_imp Γ _)).
  Defined. (* data: two derivations *)

  Theorem gg_correct {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
    : nd clas Γ φ <-> nd intu (list_map gg Γ) (gg φ).
  Proof.
    split.
    - exact gg_sound.
    - intro d. refine (nd_impE (snd (gg_equiv_clas φ Γ)) _).
      refine (nd_ctx_cut clas Γ _ _ (nd_intu_clas d)).
      exact (nd_ctx_map clas Γ gg (fun χ => fst (gg_equiv_clas χ Γ))).
  Qed.

  (** * 3. Formulas without universal quantifiers *)

  Theorem gg_forall_free_dneg {n : nat} (φ : form Sg n) (hφ : forall_free φ)
    (Γ : list (form Sg n))
    : nd intu Γ (fimp (gg φ) (fneg (fneg φ))) * nd intu Γ (fimp (fneg (fneg φ)) (gg φ)).
  Proof.
    revert Γ.
    induction φ as [n | n P ts | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ
                   | n φ IH | n φ IH]; intro Γ; cbn.
    - exact (nd_dn_intro _ Γ fbot, gg_stable fbot Γ).
    - exact (nd_imp_refl _ Γ _, nd_imp_refl _ Γ _).
    - pose proof (IHφ (fst hφ) Γ) as a. pose proof (IHψ (snd hφ) Γ) as b.
      exact (nd_comp _ (nd_imp_mono _ (snd a) (fst b)) (nd_dn_imp_in _ Γ φ ψ),
             nd_comp _ (nd_dn_imp_out _ Γ φ ψ) (nd_imp_mono _ (fst a) (snd b))).
    - pose proof (IHφ (fst hφ) Γ) as a. pose proof (IHψ (snd hφ) Γ) as b.
      exact (nd_comp _ (nd_and_mono _ (fst a) (fst b)) (nd_dn_and_in _ Γ φ ψ),
             nd_comp _ (nd_dn_and_out _ Γ φ ψ) (nd_and_mono _ (snd a) (snd b))).
    - pose proof (IHφ (fst hφ) Γ) as a. pose proof (IHψ (snd hφ) Γ) as b.
      exact (nd_comp _ (nd_dn_mono _ (nd_or_mono _ (fst a) (fst b))) (nd_dn_or _ Γ φ ψ),
             nd_dn_mono _ (nd_or_mono _ (nd_comp _ (nd_dn_intro _ Γ φ) (snd a))
                                        (nd_comp _ (nd_dn_intro _ Γ ψ) (snd b)))).
    - exact (Empty_rec hφ).
    - exact (nd_comp _ (nd_dn_mono _ (nd_ex_mono _ (fun Δ => fst (IH hφ Δ)))) (nd_dn_ex _ Γ φ),
             nd_dn_mono _ (nd_ex_mono _ (fun Δ =>
               nd_comp _ (nd_dn_intro _ Δ φ) (snd (IH hφ Δ))))).
  Defined. (* data: two derivations *)

  (** * 4. Glivenko's theorem *)

  Theorem glivenko {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
    (hΓ : forall ψ, InList ψ Γ -> forall_free ψ) (hφ : forall_free φ)
    : nd clas Γ φ <-> nd intu Γ (fneg (fneg φ)).
  Proof.
    split.
    - intro d. refine (nd_impE (fst (gg_forall_free_dneg φ hφ Γ)) _).
      refine (nd_ctx_cut intu Γ _ _ (gg_sound d)). intros ψ i.
      destruct (inlist_map' gg Γ ψ i) as [χ [e j]]. destruct e.
      refine (nd_impE (snd (gg_forall_free_dneg χ (hΓ χ j) Γ)) _).
      exact (nd_impE (nd_dn_intro _ Γ χ) (nd_ax j)).
    - intro d. exact (nd_dne (nd_intu_clas d)).
  Qed.

  (** Peirce's law is classically derivable, so its double negation is
      intuitionistically derivable. *)
  Example glivenko_peirce {n : nat} (A B : form Sg n) (hA : forall_free A)
    (hB : forall_free B)
    : nd intu nil (fneg (fneg (fimp (fimp (fimp A B) A) A)))
    := fst (glivenko nil (fimp (fimp (fimp A B) A) A) (fun _ e => Empty_rec e)
              (((hA, hB), hA), hA))
           (nd_peirce A B idpath).

End Glivenko.
