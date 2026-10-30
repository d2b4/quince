(** The Gödel-Gentzen negative translation. [gg φ] double-negates
    atoms, disjunctions and existentials and commutes with [⊥], [→],
    [∧] and [∀]. It commutes with substitution, and every translated
    formula is stable in intuitionistic natural deduction ([¬¬gg φ]
    gives [gg φ]). A classical derivation of [φ] from [Γ] becomes an
    intuitionistic derivation of [gg φ] from the translated context:
    the cases that eliminate a disjunction or an existential, and
    Peirce's law, close through the stability of the conclusion.

    Original, following Ferreira and Oliva, "On various negative
    translations", Classical Logic and Computation 2010, EPTCS 47
    (2011), pp. 21-33 (arXiv 1101.5442v1), p. 22: the definition of
    [A^GG] and the statement [CL ⊢ A] iff [IL ⊢ A^GG], whose proofs the
    paper omits; [⊥] is kept, as a primitive of the language. The
    converse direction is [Logic/Glivenko]'s [gg_correct].

    Contents:
    1. The translation
    2. Substitution
    3. Stability
    4. Soundness

    Layer: Logic.
    Dependencies: Logic Syntax, NaturalDeduction, NdNegation;
    TypeTheory Binding, Substitution; Hierarchy FinSets, List,
    ListLength; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction NdNegation.

Local Open Scope list_scope.

(** * 1. The translation *)

Fixpoint gg {Sg : FolSig} {n : nat} (φ : form Sg n) : form Sg n
  := match φ with
     | @fbot _ _ => fbot
     | @fatom _ _ P ts => fneg (fneg (fatom P ts))
     | @fimp _ _ φ ψ => fimp (gg φ) (gg ψ)
     | @fand _ _ φ ψ => fand (gg φ) (gg ψ)
     | @forr _ _ φ ψ => fneg (fneg (forr (gg φ) (gg ψ)))
     | @fall _ _ φ => fall (gg φ)
     | @fex _ _ φ => fneg (fneg (fex (gg φ)))
     end.

(** [∀x. ∃y. R x y] becomes [∀x. ¬¬∃y. ¬¬R x y]. *)
Example gg_rel_total
  : gg rel_total = fall (fneg (fneg (fex (fneg (fneg (rel_atom (n := 2) var1 var0))))))
  := idpath.

Section Translation.

  Context `{Funext} {Sg : FolSig}.

  (** * 2. Substitution *)

  Lemma gg_fsubst {m : nat} (φ : form Sg m) {n : nat} (σ : Fin m -> term Sg n)
    : gg (fsubst φ σ) = fsubst (gg φ) σ.
  Proof.
    revert n σ.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; intros n σ; cbn.
    - reflexivity.
    - reflexivity.
    - exact (ap011 fimp (IHφ _ _) (IHψ _ _)).
    - exact (ap011 fand (IHφ _ _) (IHψ _ _)).
    - exact (ap (fun χ => fneg (fneg χ)) (ap011 forr (IHφ _ _) (IHψ _ _))).
    - exact (ap fall (IH _ _)).
    - exact (ap (fun χ => fneg (fneg (fex χ))) (IH _ _)).
  Qed.

  Lemma gg_finst {n : nat} (φ : form Sg (S n)) (t : term Sg n)
    : gg (finst φ t) = finst (gg φ) t.
  Proof.
    exact (gg_fsubst φ _).
  Qed.

  Lemma gg_ctx_shift {n : nat} (Γ : list (form Sg n))
    : list_map gg (ctx_shift Γ) = ctx_shift (list_map gg Γ).
  Proof.
    induction Γ as [|ψ Γ IH].
    - reflexivity.
    - exact (ap011 cons (gg_fsubst ψ _) IH).
  Qed.

  (** * 3. Stability *)

  (** [¬¬φ] gives [φ] intuitionistically, in every context. *)
  Definition NdStable {n : nat} (φ : form Sg n) : Type
    := forall Γ : list (form Sg n), nd intu Γ (fimp (fneg (fneg φ)) φ).

  Example ndstable_unfold {n : nat} (φ : form Sg n)
    : NdStable φ = forall Γ, nd intu Γ (fimp (fimp (fimp φ fbot) fbot) φ)
    := idpath.

  Lemma ndstable_dn {n : nat} (A : form Sg n) : NdStable (fneg (fneg A)).
  Proof.
    intro Γ. exact (nd_neg_stable intu Γ (fneg A)).
  Qed.

  Theorem gg_stable {n : nat} (φ : form Sg n) : NdStable (gg φ).
  Proof.
    induction φ as [n | n P ts | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ
                   | n φ IH | n φ IH]; intro Γ; cbn.
    - apply nd_impI. refine (nd_impE _ (nd_imp_refl _ _ _)). nd_hyp.
    - exact (ndstable_dn _ Γ).
    - apply nd_impI, nd_impI. refine (nd_impE (IHψ _) (nd_impI _)).
      refine (nd_impE nd_h2 (nd_impI _)).
      refine (nd_impE nd_h1 (nd_impE _ _)); [nd_hyp | exact nd_h2].
    - apply nd_impI, nd_andI.
      + refine (nd_impE (IHφ _) (nd_impI _)).
        refine (nd_impE nd_h1 (nd_impI _)).
        refine (nd_impE nd_h1 (nd_andE1 (ψ := gg ψ) _)). nd_hyp.
      + refine (nd_impE (IHψ _) (nd_impI _)).
        refine (nd_impE nd_h1 (nd_impI _)).
        refine (nd_impE nd_h1 (nd_andE2 (φ := gg φ) _)). nd_hyp.
    - exact (ndstable_dn _ Γ).
    - apply nd_impI, nd_allI. refine (nd_impE (IH _) (nd_impI _)).
      refine (nd_impE nd_h1 (nd_impI _)).
      refine (nd_impE nd_h1 _).
      refine (transport (nd intu _) (finst_lift_fshift (gg φ)) (nd_allE (tvar var0) _)).
      nd_hyp.
    - exact (ndstable_dn _ Γ).
  Qed.

  (** * 4. Soundness *)

  Theorem gg_sound {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (d : nd clas Γ φ)
    : nd intu (list_map gg Γ) (gg φ).
  Proof.
    induction d as [n Γ φ i | n Γ φ ψ d IH | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ d IH
                   | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ ψ d IH | n Γ φ ψ d IH
                   | n Γ φ ψ d IH | n Γ φ ψ d IH | n Γ φ ψ χ d1 IH1 d2 IH2 d3 IH3
                   | n Γ φ d IH | n Γ φ t d IH | n Γ φ t d IH | n Γ φ ψ d1 IH1 d2 IH2
                   | n Γ φ ψ p]; cbn.
    - exact (nd_ax (inlist_map gg Γ φ i)).
    - exact (nd_impI IH).
    - exact (nd_impE IH1 IH2).
    - exact (nd_botE IH).
    - exact (nd_andI IH1 IH2).
    - exact (nd_andE1 IH).
    - exact (nd_andE2 IH).
    - apply nd_impI. refine (nd_impE _ (nd_orI1 (nd_wk intu _ IH))). nd_hyp.
    - apply nd_impI. refine (nd_impE _ (nd_orI2 (nd_wk intu _ IH))). nd_hyp.
    - refine (nd_impE (gg_stable χ _) (nd_impI _)).
      refine (nd_impE (nd_wk intu _ IH1) (nd_impI _)).
      refine (nd_orE (φ := gg φ) (ψ := gg ψ) _ _ _); [nd_hyp | |].
      + refine (nd_impE nd_h2 (nd_weaken intu IH2 _ _)).
        intros θ [e | j]; [exact (inl e) | exact (inr (inr (inr j)))].
      + refine (nd_impE nd_h2 (nd_weaken intu IH3 _ _)).
        intros θ [e | j]; [exact (inl e) | exact (inr (inr (inr j)))].
    - exact (nd_allI (transport (fun Δ => nd intu Δ (gg φ)) (gg_ctx_shift Γ) IH)).
    - exact (transport (nd intu _) (gg_finst φ t)^ (nd_allE t IH)).
    - apply nd_impI. refine (nd_impE _ (nd_exI t _)); [nd_hyp |].
      exact (nd_wk intu _ (transport (nd intu _) (gg_finst φ t) IH)).
    - pose (IH2' := transport (fun Δ => nd intu (gg φ :: Δ) (gg (fshift ψ))) (gg_ctx_shift Γ) IH2).
      pose (IH2'' := transport (nd intu _) (gg_fsubst ψ _) IH2').
      refine (nd_impE (gg_stable ψ _) (nd_impI _)).
      refine (nd_impE (nd_wk intu _ IH1) (nd_impI _)).
      refine (nd_exE (φ := gg φ) _ _); [nd_hyp |].
      refine (nd_impE nd_h2 (nd_weaken intu IH2'' _ _)).
      intros θ [e | j]; [exact (inl e) | exact (inr (inr (inr j)))].
    - apply nd_impI. refine (nd_impE (gg_stable φ _) (nd_impI _)).
      refine (nd_impE (φ := gg φ) _ (nd_impE nd_h1 (nd_impI _))); [nd_hyp |].
      apply nd_botE. refine (nd_impE nd_h1 _). nd_hyp.
  Qed.

End Translation.
