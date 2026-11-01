(** Classical natural deduction over [pa_sig] embedded in [PA_ω]. A
    derivation [nd clas Γ φ] in scope [n] gives a cut bound [ρ] and a
    finite height [h], chosen before any substitution, such that for
    every closing substitution [σ] each sequent holding [ntr φ[σ]] and
    the negations of the translated hypotheses under [σ] has a
    derivation [⊢^h_ρ] ([pw_embed]). By induction on the derivation,
    each rule through the derived rule of [Logic/PAOmegaRules]; [∀]
    introduction is the ω-rule over the instances by numerals, which
    the uniform bounds allow. For closed formulas this is
    [⊢ ntr φ, ¬ntr Γ] ([pw_embed_closed]), and with the consistency of
    [PA_ω] no classical derivation of [⊥] ([nd_consistent_pw]).

    Original, after Bryce and Goré, "A formally verified constructive
    proof of the consistency of Peano arithmetic using ordinal
    assignments", arXiv 2603.00487v1 (2026), section 2.6, pp. 20-21:
    Theorem 11, the embedding with the height and degree computed
    from the derivation, and Definition 19, generalisation over every
    closed instance, which here is the quantification over [σ] in the
    induction hypothesis. Their source calculus is a Hilbert calculus
    for PA with its axioms; here it is [nd] without axioms, which (f6)
    adds.

    Contents:
    1. Hypotheses under a substitution
    2. The embedding

    Layer: Logic.
    Dependencies: Syntax, NaturalDeduction, KripkeModel, TarskiModel,
    Robinson, RobinsonModel, RobinsonLeibniz, CantorNormalForm,
    CantorWellFounded, CantorArith, ArithNnf, PAOmega,
    PAOmegaInversion, PAOmegaCutElim, PAOmegaLem, PAOmegaRules;
    TypeTheory Binding, Substitution; Hierarchy Fin, List, ListLength;
    HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction KripkeModel TarskiModel Robinson.
From Quince.Logic Require Import RobinsonModel RobinsonLeibniz.
From Quince.Logic Require Import CantorNormalForm CantorWellFounded CantorArith.
From Quince.Logic Require Import ArithNnf PAOmega PAOmegaInversion PAOmegaCutElim.
From Quince.Logic Require Import PAOmegaLem PAOmegaRules.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Hypotheses under a substitution *)

(** The negation of every hypothesis of [Γ], translated and closed by
    [σ], is in [Δ]. *)
Definition hyps_in {n : nat} (σ : Fin n -> term pa_sig 0) (Γ : list (form pa_sig n))
  (Δ : list (nform 0)) : Type
  := forall ψ, InList ψ Γ -> InList (nneg (nsubst (ntr ψ) σ)) Δ.

Example hyps_in_nil {n : nat} (σ : Fin n -> term pa_sig 0) (Δ : list (nform 0))
  : hyps_in σ nil Δ
  := fun _ i => Empty_rec i.

Definition hyps_tl {n : nat} {σ : Fin n -> term pa_sig 0} {Γ : list (form pa_sig n)}
  {Δ : list (nform 0)} (A : nform 0) (h : hyps_in σ Γ Δ) : hyps_in σ Γ (A :: Δ)
  := fun ψ i => inr (h ψ i).

Definition hyps_cons {n : nat} {σ : Fin n -> term pa_sig 0} {Γ : list (form pa_sig n)}
  {Δ : list (nform 0)} {φ : form pa_sig n} (i : InList (nneg (nsubst (ntr φ) σ)) Δ)
  (h : hyps_in σ Γ Δ) : hyps_in σ (φ :: Γ) Δ
  := fun ψ j => match j with
                | inl p => transport (fun χ => InList (nneg (nsubst (ntr χ) σ)) Δ) p i
                | inr j => h ψ j
                end.

Section Embed.

  Context `{Funext}.

  (** A weakened formula, closed by [σ] extended with [u], is the
      formula closed by [σ]. *)
  Lemma ntr_shift_inst {n : nat} (ψ : form pa_sig n) (σ : Fin n -> term pa_sig 0)
    (u : term pa_sig 0)
    : nsubst (ntr (fshift ψ)) (fun x => subst (lift_sub 1 σ x) (inst_sub u))
      = nsubst (ntr ψ) σ.
  Proof.
    unfold fshift; rewrite ntr_fsubst, nsubst_nsubst.
    apply nsubst_ext; intro x; exact (subst_lift_inst σ u x).
  Qed.

  (** An instance [φ(t)] closed by [σ] is the body closed under the
      binder, instantiated by the closed term [t[σ]]. *)
  Lemma ntr_finst {n : nat} (φ : form pa_sig (S n)) (t : term pa_sig n)
    (σ : Fin n -> term pa_sig 0)
    : nsubst (ntr (finst φ t)) σ
      = nsubst (nsubst (ntr φ) (lift_sub 1 σ)) (inst_sub (subst t σ)).
  Proof.
    unfold finst; rewrite ntr_fsubst, !nsubst_nsubst.
    apply nsubst_ext; intros [j|[]].
    - exact (subst_lift_inst σ _ j)^.
    - reflexivity.
  Qed.

  Lemma hyps_shift {n : nat} {σ : Fin n -> term pa_sig 0} {Γ : list (form pa_sig n)}
    {Δ : list (nform 0)} (u : term pa_sig 0) (h : hyps_in σ Γ Δ)
    : hyps_in (fun x => subst (lift_sub 1 σ x) (inst_sub u)) (ctx_shift Γ) Δ.
  Proof.
    intros ψ' i.
    destruct (inlist_map' _ _ _ i) as [ψ [p j]]; destruct p.
    rewrite ntr_shift_inst; exact (h ψ j).
  Qed.

  (** * 2. The embedding *)

  Theorem pw_embed {n : nat} {Γ : list (form pa_sig n)} {φ : form pa_sig n}
    (d : nd clas Γ φ)
    : {ρ : nat & {h : nat & forall (σ : Fin n -> term pa_sig 0) (Δ : list (nform 0)),
        InList (nsubst (ntr φ) σ) Δ -> hyps_in σ Γ Δ -> pw ρ (fin_ht h) Δ}}.
  Proof.
    induction d as [n Γ φ i | n Γ φ ψ d IH | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ d IH
                   | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ ψ d IH | n Γ φ ψ d IH
                   | n Γ φ ψ d IH | n Γ φ ψ d IH | n Γ φ ψ χ d1 IH1 d2 IH2 d3 IH3
                   | n Γ φ d IH | n Γ φ t d IH | n Γ φ t d IH | n Γ φ ψ d1 IH1 d2 IH2
                   | n Γ φ ψ p].
    - (* hypothesis *)
      refine (0; (nrank (ntr φ) + nrank (ntr φ); _)); intros σ Δ iT hy.
      pose (d := pw_ax _ iT (hy φ i)); rewrite nrank_nsubst in d; exact d.
    - (* → introduction *)
      destruct IH as [ρ [h F]]; refine (ρ; (S (S h); _)); intros σ Δ iT hy.
      refine (pw_orl _ _ (fin_ht (S h)) iT (cnf_lt_succ _) _).
      refine (pw_orr (Γ := _ :: _) _ _ (fin_ht h) (inr iT) (cnf_lt_succ _) _).
      exact (F σ (_ :: _) (inl idpath)
               (hyps_cons (Δ := _ :: _ :: _) (φ := φ) (inr (inl (nsubst_nneg _ _))) (hyps_tl _ (hyps_tl _ hy)))).
    - (* → elimination *)
      destruct IH1 as [ρ1 [h1 F1]], IH2 as [ρ2 [h2 F2]].
      refine (nat_max (nat_max ρ1 ρ2) (S (nrank (ntr (fimp φ ψ))));
              (S (S (nat_max (nat_max h1 h2) (nrank (ntr ψ) + nrank (ntr ψ)))); _)).
      intros σ Δ iT hy.
      pose (e := ap011 nor (nsubst_nneg (ntr φ) σ) (idpath (nsubst (ntr ψ) σ))
                 : nsubst (ntr (fimp φ ψ)) σ = _).
      refine (pw_mp (nsubst (ntr φ) σ) _ iT _ _ _ _).
      + rewrite <- e, nrank_nsubst; exact (leq_nat_max_r _ _).
      + rewrite nrank_nsubst; exact (leq_nat_max_r _ _).
      + refine (transport (fun X => pw _ _ (X :: Δ)) e _).
        exact (pw_up (leq_trans (leq_nat_max_l ρ1 ρ2) (leq_nat_max_l _ _))
                 (leq_trans (leq_nat_max_l h1 h2) (leq_nat_max_l _ _))
                 (F1 σ (_ :: _) (inl idpath) (hyps_tl _ hy))).
      + exact (pw_up (leq_trans (leq_nat_max_r ρ1 ρ2) (leq_nat_max_l _ _))
                 (leq_trans (leq_nat_max_r h1 h2) (leq_nat_max_l _ _))
                 (F2 σ (_ :: _) (inl idpath) (hyps_tl _ hy))).
    - (* ⊥ elimination *)
      destruct IH as [ρ [h F]]; refine (ρ; (h; _)); intros σ Δ iT hy.
      exact (pw_inv_false (nfalse_neq _) (F σ (_ :: _) (inl idpath) (hyps_tl _ hy))).
    - (* ∧ introduction *)
      destruct IH1 as [ρ1 [h1 F1]], IH2 as [ρ2 [h2 F2]].
      refine (nat_max ρ1 ρ2; (S (nat_max h1 h2); _)); intros σ Δ iT hy.
      refine (pw_and _ _ (fin_ht (nat_max h1 h2)) (fin_ht (nat_max h1 h2)) iT
                (cnf_lt_succ _) _ (cnf_lt_succ _) _).
      + exact (pw_up (leq_nat_max_l _ _) (leq_nat_max_l _ _)
                 (F1 σ (_ :: _) (inl idpath) (hyps_tl _ hy))).
      + exact (pw_up (leq_nat_max_r _ _) (leq_nat_max_r _ _)
                 (F2 σ (_ :: _) (inl idpath) (hyps_tl _ hy))).
    - (* ∧ elimination, left *)
      destruct IH as [ρ [h F]]; refine (ρ; (h; _)); intros σ Δ iT hy.
      exact (pw_weaken (pw_inv_andl (F σ (_ :: _) (inl idpath) (hyps_tl _ hy)))
               (seq_incl_absorb iT)).
    - (* ∧ elimination, right *)
      destruct IH as [ρ [h F]]; refine (ρ; (h; _)); intros σ Δ iT hy.
      exact (pw_weaken (pw_inv_andr (F σ (_ :: _) (inl idpath) (hyps_tl _ hy)))
               (seq_incl_absorb iT)).
    - (* ∨ introduction, left *)
      destruct IH as [ρ [h F]]; refine (ρ; (S h; _)); intros σ Δ iT hy.
      exact (pw_orl _ _ (fin_ht h) iT (cnf_lt_succ _) (F σ (_ :: _) (inl idpath) (hyps_tl _ hy))).
    - (* ∨ introduction, right *)
      destruct IH as [ρ [h F]]; refine (ρ; (S h; _)); intros σ Δ iT hy.
      exact (pw_orr _ _ (fin_ht h) iT (cnf_lt_succ _) (F σ (_ :: _) (inl idpath) (hyps_tl _ hy))).
    - (* ∨ elimination *)
      destruct IH1 as [ρ1 [h1 F1]], IH2 as [ρ2 [h2 F2]], IH3 as [ρ3 [h3 F3]].
      refine (nat_max (nat_max ρ1 (nat_max ρ2 ρ3)) (S (nrank (ntr (forr φ ψ))));
              (S (S (nat_max h1 (nat_max h2 h3))); _)).
      intros σ Δ iT hy.
      refine (pw_or_elim (nsubst (ntr φ) σ) (nsubst (ntr ψ) σ) _ _ _ _).
      + exact (transport (fun k => k < _) (nrank_nsubst (ntr (forr φ ψ)) σ)^
                 (leq_nat_max_r _ _)).
      + exact (pw_up (leq_trans (leq_nat_max_l ρ1 _) (leq_nat_max_l _ _))
                 (leq_nat_max_l h1 _) (F1 σ (_ :: _) (inl idpath) (hyps_tl _ hy))).
      + exact (pw_up (leq_trans (leq_trans (leq_nat_max_l ρ2 ρ3) (leq_nat_max_r ρ1 _))
                        (leq_nat_max_l _ _))
                 (leq_trans (leq_nat_max_l h2 h3) (leq_nat_max_r h1 _))
                 (F2 σ (_ :: _) (inr iT) (hyps_cons (Δ := _ :: _) (inl idpath) (hyps_tl _ hy)))).
      + exact (pw_up (leq_trans (leq_trans (leq_nat_max_r ρ2 ρ3) (leq_nat_max_r ρ1 _))
                        (leq_nat_max_l _ _))
                 (leq_trans (leq_nat_max_r h2 h3) (leq_nat_max_r h1 _))
                 (F3 σ (_ :: _) (inr iT) (hyps_cons (Δ := _ :: _) (inl idpath) (hyps_tl _ hy)))).
    - (* ∀ introduction, by the ω-rule *)
      destruct IH as [ρ [h F]]; refine (ρ; (S h; _)); intros σ Δ iT hy.
      refine (pw_all _ (fun _ => fin_ht h) iT (fun _ => cnf_lt_succ _) _); intro k.
      exact (F (fun x => subst (lift_sub 1 σ x) (inst_sub (num k))) (_ :: _)
               (inl (nsubst_nsubst _ _ _)) (hyps_tl _ (hyps_shift (num k) hy))).
    - (* ∀ elimination *)
      destruct IH as [ρ [h F]].
      refine (nat_max ρ (S (nrank (ntr (fall φ))));
              (S (S (nat_max h (nrank (ntr φ) + nrank (ntr φ)))); _)).
      intros σ Δ iT hy.
      refine (pw_all_elim (nsubst (ntr φ) (lift_sub 1 σ)) (subst t σ) _ _ _ _).
      + exact (transport (fun X => InList X Δ) (ntr_finst φ t σ) iT).
      + exact (transport (fun k => k < _) (nrank_nsubst (ntr (fall φ)) σ)^
                 (leq_nat_max_r _ _)).
      + rewrite nrank_nsubst; exact (leq_nat_max_r _ _).
      + exact (pw_up (leq_nat_max_l _ _) (leq_nat_max_l _ _)
                 (F σ (_ :: _) (inl idpath) (hyps_tl _ hy))).
    - (* ∃ introduction *)
      destruct IH as [ρ [h F]].
      refine (nat_max ρ (S (nrank (ntr φ)));
              (S (S (nat_max h (nrank (ntr φ) + nrank (ntr φ)))); _)).
      intros σ Δ iT hy.
      refine (pw_ex_term (nsubst (ntr φ) (lift_sub 1 σ)) (subst t σ) iT _ _ _).
      + rewrite nrank_nsubst; exact (leq_nat_max_r _ _).
      + rewrite nrank_nsubst; exact (leq_nat_max_r _ _).
      + refine (transport (fun X => pw _ _ (X :: Δ)) (ntr_finst φ t σ) _).
        exact (pw_up (leq_nat_max_l _ _) (leq_nat_max_l _ _)
                 (F σ (_ :: _) (inl idpath) (hyps_tl _ hy))).
    - (* ∃ elimination *)
      destruct IH1 as [ρ1 [h1 F1]], IH2 as [ρ2 [h2 F2]].
      refine (nat_max (nat_max ρ1 ρ2) (S (nrank (ntr (fex φ)))); (S (S (nat_max h1 h2)); _)).
      intros σ Δ iT hy.
      refine (pw_ex_elim (nsubst (ntr φ) (lift_sub 1 σ)) _ _ _).
      + exact (transport (fun k => k < _) (nrank_nsubst (ntr (fex φ)) σ)^
                 (leq_nat_max_r _ _)).
      + exact (pw_up (leq_trans (leq_nat_max_l ρ1 ρ2) (leq_nat_max_l _ _))
                 (leq_nat_max_l _ _) (F1 σ (_ :: _) (inl idpath) (hyps_tl _ hy))).
      + intro k.
        refine (pw_up (leq_trans (leq_nat_max_r ρ1 ρ2) (leq_nat_max_l _ _))
                  (leq_nat_max_r _ _)
                  (F2 (fun x => subst (lift_sub 1 σ x) (inst_sub (num k))) (_ :: _) _ _)).
        * exact (inr (transport (fun X => InList X Δ) (ntr_shift_inst ψ σ (num k))^ iT)).
        * exact (hyps_cons (Δ := _ :: _) (φ := φ) (inl (ap nneg (nsubst_nsubst _ _ _)))
                   (hyps_tl _ (hyps_shift (num k) hy))).
    - (* Peirce's law *)
      refine (0; (S (S (S (S (nrank (ntr φ) + nrank (ntr φ))))); _)); intros σ Δ iT hy.
      pose (d := pw_peirce (ntr (fsubst φ σ)) (ntr (fsubst ψ σ))
                   (transport (fun X => InList X Δ)
                      (ntr_fsubst (fimp (fimp (fimp φ ψ) φ) φ) σ)^ iT)).
      rewrite ntr_fsubst, nrank_nsubst in d; exact d.
  Qed.

  (** For closed formulas: [⊢ ntr φ, ¬ntr ψ₁, …, ¬ntr ψₖ] at a finite
      height. *)
  Theorem pw_embed_closed {Γ : list (form pa_sig 0)} {φ : form pa_sig 0}
    (d : nd clas Γ φ)
    : {ρ : nat & {h : nat & pw ρ (fin_ht h) (ntr φ :: list_map (fun ψ => nneg (ntr ψ)) Γ)}}.
  Proof.
    destruct (pw_embed d) as [ρ [h F]]; refine (ρ; (h; _)).
    refine (F tvar (_ :: _) (inl (nsubst_var _)^) _).
    intros ψ i; rewrite nsubst_var; exact (inr (inlist_map _ _ _ i)).
  Qed.

  (** No classical derivation of [⊥] over [pa_sig], by cut elimination
      in [PA_ω]. *)
  Theorem nd_consistent_pw : nd clas nil (fbot : form pa_sig 0) -> Empty.
  Proof.
    intros d; destruct (pw_embed_closed d) as [ρ [h e]].
    exact (pw_consistent (pw_inv_false (nfalse_neq _) e)).
  Qed.

End Embed.
