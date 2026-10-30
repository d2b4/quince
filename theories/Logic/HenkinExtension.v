(** The extension lemma for a closed theory, with [⊥] as the falsity.
    Over the signature with Henkin constants, the theory [henkin_thy] of
    [Logic/HenkinStep] (a closed theory [T] embedded, with every Henkin
    axiom) is extended by taking the closed formulas in turn, each added
    when adding it keeps the theory consistent. The union [Ω] is
    consistent when [T] is, maximal, deductively closed, and respects
    [→], [∧] and [∀]: [φ → ψ ∈ Ω] iff [φ ∈ Ω] implies [ψ ∈ Ω], and
    [∀φ ∈ Ω] iff [φ[t] ∈ Ω] for every closed term [t]. Membership of
    [Ω] is a proposition, so the index of a formula in an enumeration,
    which exists merely, can be used to prove it; consistency is stated
    through [merely].

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory
    (extended version)", arXiv 2006.04399v2, Lemma 11 and its proof
    (pp. 7-9), for [ϕ⊥ := ⊥]. The exploding step a is then the rule
    [⊥E]; step b is [henkin_consistent]; step c is the chain [omega_n].
    Clauses (1) to (4) of the lemma are [omega_consistent],
    [omega_closed], [omega_imp] and [omega_all]; [omega_and] is the
    clause for [∧], which the paper's fragment lacks. There the theory
    extended is over the original signature with fresh variables; here
    it is over [hsig Sg], and (1) concludes the embedded theory's
    inconsistency.

    Contents:
    1. The maximal step
    2. The properties of the extension

    Layer: Logic.
    Dependencies: Logic Syntax, NaturalDeduction, NdNegation, TarskiSound,
    NdcTheoryLaws, HenkinSig, HenkinNd, FormEnum, HenkinEnum,
    HenkinStep; Combinatorics Maybe; Hierarchy FinSets, List; HoTT
    Basics, Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List.
From Quince.Combinatorics Require Import Maybe.
From Quince.Logic Require Import Syntax NaturalDeduction NdNegation TarskiSound NdcTheoryLaws
  HenkinSig HenkinNd FormEnum HenkinEnum HenkinStep.

Local Open Scope list_scope.

(** * 1. The maximal step *)

Section MaximalStep.

  Context `{Funext} {Sg : FolSig} (fe : nat -> maybe (fol_func Sg))
    (pe : nat -> maybe (fol_pred Sg)) (T : form Sg 0 -> Type).

  (** Adding [φ] to [A] keeps [A] consistent. *)
  Definition cons_keep (A : form (hsig Sg) 0 -> Type) (φ : form (hsig Sg) 0) : Type
    := merely (NdcTheory (thy_add A φ) fbot) -> merely (NdcTheory A fbot).

  Example cons_keep_mem (A : form (hsig Sg) 0 -> Type) {φ : form (hsig Sg) 0} (a : A φ)
    : cons_keep A φ
    := Trunc_functor (-1) (ndc_mono (fun χ w => match w with
                                                | inl b => b
                                                | inr p => transport A p^ a
                                                end)).

  (** [Ω₀] is [henkin_thy]; [Ωₖ₊₁] adds the [k]-th closed formula if
      adding it keeps [Ωₖ] consistent. *)
  Fixpoint omega_n (k : nat) : form (hsig Sg) 0 -> Type
    := match k with
       | O => henkin_thy fe pe T
       | S k => fun φ => omega_n k φ + ((φ = cenum fe pe k) * cons_keep (omega_n k) (cenum fe pe k))
       end.

  Definition omega_thy (φ : form (hsig Sg) 0) : Type := merely {k : nat & omega_n k φ}.

  Example omega_thy_theory {ψ : form Sg 0} (t : T ψ) : omega_thy (femb ψ)
    := tr (0%nat; inl (ψ; (t, idpath))).

  Lemma omega_n_mono {k l : nat} (le : (k <= l)%nat) {φ : form (hsig Sg) 0} (w : omega_n k φ)
    : omega_n l φ.
  Proof.
    induction le as [|l le IH].
    - exact w.
    - exact (inl IH).
  Defined. (* data: membership *)

  (** A finite context inside [Ω] lies inside some [Ωₖ]. *)
  Lemma omega_ctx (Γ : list (form (hsig Sg) 0)) (h : forall ψ, InList ψ Γ -> omega_thy ψ)
    : merely {k : nat & forall ψ, InList ψ Γ -> omega_n k ψ}.
  Proof.
    induction Γ as [|χ Γ IH].
    - exact (tr (0%nat; fun ψ i => Empty_rec i)).
    - pose proof (IH (fun ψ i => h ψ (inlist_there χ i))) as e.
      pose proof (h χ (inlist_here χ Γ)) as w.
      strip_truncations. destruct e as [k hk], w as [l w].
      apply tr. exists (k + l)%nat. intros ψ [p | i].
      + exact (transport (omega_n _) p (omega_n_mono (leq_add_l l k) w)).
      + exact (omega_n_mono (leq_add_r k l) (hk ψ i)).
  Qed.

  Lemma omega_ndc {φ : form (hsig Sg) 0} (d : merely (NdcTheory omega_thy φ))
    : merely {k : nat & NdcTheory (omega_n k) φ}.
  Proof.
    strip_truncations. destruct d as [Γ [h e]].
    pose proof (omega_ctx Γ h) as c. strip_truncations. destruct c as [k hk].
    exact (tr (k; (Γ; (hk, e)))).
  Qed.

  (** A context inside [Ωₖ₊₁] lies inside [Ωₖ], or adding the [k]-th
      formula keeps [Ωₖ] consistent. *)
  Lemma omega_step_split (k : nat) (Γ : list (form (hsig Sg) 0))
    (h : forall ψ, InList ψ Γ -> omega_n (S k) ψ)
    : cons_keep (omega_n k) (cenum fe pe k) + (forall ψ, InList ψ Γ -> omega_n k ψ).
  Proof.
    induction Γ as [|χ Γ IH].
    - exact (inr (fun ψ i => Empty_rec i)).
    - destruct (h χ (inlist_here χ Γ)) as [w | [_ c]].
      + destruct (IH (fun ψ i => h ψ (inlist_there χ i))) as [c | hk].
        * exact (inl c).
        * right. intros ψ [p | i].
          -- exact (transport (omega_n k) p w).
          -- exact (hk ψ i).
      + exact (inl c).
  Defined. (* data: a choice *)

  Lemma omega_step_consistent (k : nat) (d : merely (NdcTheory (omega_n (S k)) fbot))
    : merely (NdcTheory (omega_n k) fbot).
  Proof.
    strip_truncations. destruct d as [Γ [h e]].
    destruct (omega_step_split k Γ h) as [c | hk].
    - apply c, tr. refine (Γ; (_, e)).
      intros ψ i. destruct (h ψ i) as [w | [p _]].
      + exact (inl w).
      + exact (inr p).
    - exact (tr (Γ; (hk, e))).
  Qed.

  Lemma omega_n_consistent (k : nat) (d : merely (NdcTheory (omega_n k) fbot))
    : merely (NdcTheory (henkin_thy fe pe T) fbot).
  Proof.
    induction k as [|k IH].
    - exact d.
    - exact (IH (omega_step_consistent k d)).
  Qed.

  (** Clause (1): [Ω] is consistent when [T] is. *)
  Theorem omega_consistent (d : merely (NdcTheory omega_thy fbot))
    : merely (NdcTheory (thy_emb T) fbot).
  Proof.
    pose proof (omega_ndc d) as e. strip_truncations. destruct e as [k e].
    pose proof (omega_n_consistent k (tr e)) as f. strip_truncations.
    exact (tr (henkin_consistent fe pe T f)).
  Qed.

  (** [Ω] is consistent over each [Ωₖ]. *)
  Lemma omega_back (k : nat) (d : merely (NdcTheory omega_thy fbot))
    : merely (NdcTheory (omega_n k) fbot).
  Proof.
    pose proof (omega_ndc d) as e. strip_truncations. destruct e as [l e].
    pose proof (omega_n_consistent l (tr e)) as f. strip_truncations.
    exact (tr (ndc_mono (fun χ w => omega_n_mono (leq_zero_l k) (w : omega_n 0 χ)) f)).
  Qed.

End MaximalStep.

(** * 2. The properties of the extension *)


Section Properties.

  Context `{Funext} {Sg : FolSig} (fe : nat -> maybe (fol_func Sg))
    (pe : nat -> maybe (fol_pred Sg)) (T : form Sg 0 -> Type)
    (hfe : forall f, Hits fe f) (hpe : forall P, Hits pe P).

  Local Notation Ω := (omega_thy fe pe T).

  (** [Ω] is maximal: a formula whose addition keeps it consistent is in
      it. *)
  Theorem omega_maximal {φ : form (hsig Sg) 0} (h : cons_keep Ω φ) : Ω φ.
  Proof.
    pose proof (cenum_hits fe pe hfe hpe φ) as e. strip_truncations. destruct e as [k p]. destruct p.
    apply tr. exists (S k). right. split; [reflexivity|].
    intro c. apply (omega_back fe pe T k), h. strip_truncations. apply tr.
    refine (ndc_mono _ c). intros χ [w | p].
    - exact (inl (tr (k; w))).
    - exact (inr p).
  Qed.

  Theorem omega_theory {ψ : form Sg 0} (t : T ψ) : Ω (femb ψ).
  Proof.
    exact (tr (0%nat; inl (ψ; (t, idpath)))).
  Qed.

  Theorem omega_henkin (k : nat) : Ω (henkin_ax (henum fe pe k) k).
  Proof.
    exact (tr (0%nat; inr (k; idpath))).
  Qed.

  (** Clause (2): [Ω] is deductively closed. *)
  Theorem omega_closed {φ : form (hsig Sg) 0} (d : merely (NdcTheory Ω φ)) : Ω φ.
  Proof.
    apply omega_maximal. intro c. strip_truncations.
    exact (tr (ndc_mp (ndc_deduct c) d)).
  Qed.

  Theorem omega_bot (w : Ω fbot) : merely (NdcTheory (thy_emb T) fbot).
  Proof.
    exact (omega_consistent fe pe T (tr (ndc_ax w))).
  Qed.

  (** Clause (3): [Ω] respects implication. *)
  Theorem omega_imp {φ ψ : form (hsig Sg) 0} : Ω (fimp φ ψ) <-> (Ω φ -> Ω ψ).
  Proof.
    split.
    - intros h a. exact (omega_closed (tr (ndc_mp (ndc_ax h) (ndc_ax a)))).
    - intro h. apply omega_maximal. intro c. strip_truncations.
      pose proof (ndc_deduct c) as nimp.
      pose proof (h (omega_closed (tr (ndc_rule1 (fun Γ => nd_neg_imp_l) nimp)))) as b.
      exact (tr (ndc_mp nimp (ndc_rule1 (fun Γ e => nd_impI (nd_wk clas φ e)) (ndc_ax b)))).
  Qed.

  Theorem omega_and {φ ψ : form (hsig Sg) 0} : Ω (fand φ ψ) <-> Ω φ * Ω ψ.
  Proof.
    split.
    - intro h. split; apply omega_closed, tr.
      + exact (ndc_rule1 (fun Γ => nd_andE1) (ndc_ax h)).
      + exact (ndc_rule1 (fun Γ => nd_andE2) (ndc_ax h)).
    - intros [a b]. exact (omega_closed (tr (ndc_rule2 (fun Γ => nd_andI) (ndc_ax a) (ndc_ax b)))).
  Qed.

  (** Clause (4): [Ω] respects universal quantification. *)
  Theorem omega_all {φ : form (hsig Sg) 1}
    : Ω (fall φ) <-> (forall t : term (hsig Sg) 0, Ω (finst φ t)).
  Proof.
    split.
    - intros h t. exact (omega_closed (tr (ndc_rule1 (fun Γ => nd_allE t) (ndc_ax h)))).
    - intro h. pose proof (henum_hits fe pe hfe hpe φ) as e. strip_truncations.
      destruct e as [k p]. destruct p.
      exact (omega_closed (tr (ndc_mp (ndc_ax (omega_henkin k)) (ndc_ax (h (hconst k)))))).
  Qed.

End Properties.
