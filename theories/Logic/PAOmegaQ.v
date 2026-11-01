(** Robinson's [Q] in [PA_ω], and the consistency of a theory whose
    axioms are derivable there. Each axiom of [Q], translated, has a
    cut-free derivation at a finite height ([pw_q_axiom]): its
    universal quantifiers become ω-rules ([pw_nalls]) over every
    closing substitution, and each closed instance is a disjunction of
    literals one of which is true, found by deciding the equations
    between the values of its terms. A classical derivation of [⊥]
    from axioms [ψ₁, …, ψₖ] embeds as [⊢ ⊥, ¬ψ₁, …, ¬ψₖ]
    ([pw_embed_closed]); cutting each [¬ψᵢ] against a derivation of
    [ψᵢ] leaves [⊢ ⊥] ([pw_discharge]), which cut elimination refutes
    ([pw_theory_consistent]). So [Q] proves no contradiction
    ([robinson_consistent_pw]).

    Original, after Bryce and Goré, "A formally verified constructive
    proof of the consistency of Peano arithmetic using ordinal
    assignments", arXiv 2603.00487v1 (2026), section 3.5: Examples 14
    and 15, pp. 34-35, the arithmetic axioms with their quantifiers
    lifted to the meta level, each derived by cases on whether an
    equation holds, and Theorem 17, p. 38, consistency through the
    closure of every theorem. Their axioms are those of a Hilbert
    calculus for PA; here they are Quince's [q_axiom], with equality's
    own axioms among them, and the induction schema is left to (f6b).

    Contents:
    1. Universal closures
    2. The axioms of Q
    3. Discharging axioms by cuts

    Layer: Logic.
    Dependencies: Syntax, NaturalDeduction, TarskiSound, Robinson,
    RobinsonLeibniz,
    CantorNormalForm, CantorArith, ArithNnf, PAOmega,
    PAOmegaInversion, PAOmegaCutElim, PAOmegaLem, PAOmegaRules,
    PAOmegaEmbed; TypeTheory Binding, Substitution; Hierarchy Fin,
    List; HoTT Basics, Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin List.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction TarskiSound Robinson RobinsonLeibniz.
From Quince.Logic Require Import CantorNormalForm CantorArith.
From Quince.Logic Require Import ArithNnf PAOmega PAOmegaInversion PAOmegaCutElim.
From Quince.Logic Require Import PAOmegaLem PAOmegaRules PAOmegaEmbed.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Universal closures *)

(** [∀x₁ … ∀xₙ. A], innermost quantifier first. *)
Fixpoint nalls (n : nat) : nform n -> nform 0
  := match n with
     | 0 => fun A => A
     | S n => fun A => nalls n (nall A)
     end.

Example nalls_refl : ntr (q_axiom q_refl_ax) = nalls 1 (nlit true v0 v0) := idpath.

Section Q.

  Context `{Funext}.

  (** The ω-rule [n] times: every closed instance at a uniform height
      gives the closure [n] steps higher. *)
  Lemma pw_nalls {ρ n : nat} (B : nform n) (Δ : list (nform 0)) (h : nat)
    : (forall σ : Fin n -> term pa_sig 0, pw ρ (fin_ht h) (nsubst B σ :: Δ))
      -> pw ρ (fin_ht (h + n)) (nalls n B :: Δ).
  Proof.
    revert B h; induction n as [|n IH]; intros B h F.
    - rewrite nat_add_zero_r.
      exact (transport (fun X => pw ρ _ (X :: Δ)) (nsubst_var B) (F tvar)).
    - rewrite nat_add_succ_r; refine (IH (nall B) (S h) _); intro σ.
      refine (pw_all (Γ := _ :: Δ) (nsubst B (lift_sub 1 σ)) (fun _ => fin_ht h) (inl idpath)
                (fun _ => cnf_lt_succ _) _).
      intro k.
      refine (pw_weaken (transport (fun X => pw ρ _ (X :: Δ)) (nsubst_nsubst _ _ _)^ (F _))
                (seq_incl_cons _ (seq_incl_tl _ _))).
  Qed.

  (** * 2. The axioms of Q *)

  Lemma pw_lit_hd {h : nat} {Δ : list (nform 0)} (b : Bool) (s t : term pa_sig 0)
    : nlit_true b s t -> pw 0 (fin_ht h) (nlit b s t :: Δ).
  Proof.
    exact (pw_lit (Γ := _ :: _) b s t (inl idpath)).
  Qed.

  Lemma pw_orl_lit {h : nat} {Δ : list (nform 0)} (b : Bool) (s t : term pa_sig 0)
    (B : nform 0) : nlit_true b s t -> pw 0 (fin_ht (S h)) (nor (nlit b s t) B :: Δ).
  Proof.
    intro e.
    exact (pw_orl (Γ := _ :: _) _ _ (fin_ht h) (inl idpath) (cnf_lt_succ _) (pw_lit_hd b s t e)).
  Qed.

  Lemma pw_orr_hd {ρ h : nat} {Δ : list (nform 0)} (A B : nform 0)
    : pw ρ (fin_ht h) (B :: Δ) -> pw ρ (fin_ht (S h)) (nor A B :: Δ).
  Proof.
    intro d.
    exact (pw_orr (Γ := _ :: _) A B (fin_ht h) (inl idpath) (cnf_lt_succ _)
             (pw_weaken d (seq_incl_cons _ (seq_incl_tl _ _)))).
  Qed.

  (** A disjunction [L ∨ B] by its literal [L] when [L] is true, and
      otherwise by [B], keeping the truth of [L]'s negation. *)
  Local Ltac q_step := match goal with
    | |- pw 0 _ (nor (nlit ?b ?s ?t) ?B :: _) =>
        let e := fresh "e" in
        destruct (nlit_true_or b s t) as [e|e];
        [exact (pw_orl_lit _ _ _ _ e)|refine (pw_orr_hd _ _ _)]
    end.

  (** Every axiom of [Q], translated, without cuts. *)
  Lemma pw_q_axiom (a : q_ax) (Δ : list (nform 0))
    : {h : nat & pw 0 (fin_ht h) (ntr (q_axiom a) :: Δ)}.
  Proof.
    destruct a.
    - refine (_; pw_nalls (n := 1) _ Δ 0 _); intro σ.
      refine (pw_lit_hd _ _ _ _); exact idpath.
    - refine (_; pw_nalls (n := 2) _ Δ 1 _); intro σ; cbn -[fin_ht].
      q_step. refine (pw_lit_hd _ _ _ _); exact e^.
    - refine (_; pw_nalls (n := 3) _ Δ 2 _); intro σ; cbn -[fin_ht].
      q_step. q_step. refine (pw_lit_hd _ _ _ _); exact (e @ e0).
    - refine (_; pw_nalls (n := 2) _ Δ 1 _); intro σ; cbn -[fin_ht].
      q_step. refine (pw_lit_hd _ _ _ _); exact (ap S e).
    - refine (_; pw_nalls (n := 4) _ Δ 2 _); intro σ; cbn -[fin_ht].
      q_step. q_step. refine (pw_lit_hd _ _ _ _); exact (ap011 nat_add e e0).
    - refine (_; pw_nalls (n := 4) _ Δ 2 _); intro σ; cbn -[fin_ht].
      q_step. q_step. refine (pw_lit_hd _ _ _ _); exact (ap011 nat_mul e e0).
    - refine (_; pw_nalls (n := 2) _ Δ 1 _); intro σ; cbn -[fin_ht].
      q_step. refine (pw_lit_hd _ _ _ _); exact (path_nat_succ _ _ e).
    - refine (_; pw_nalls (n := 1) _ Δ 1 _); intro σ; cbn -[fin_ht].
      refine (pw_orl_lit _ _ _ _ _); exact (fun p => neq_nat_zero_succ _ p^).
    - refine (_; pw_nalls (n := 1) _ Δ 0 _); intro σ.
      refine (pw_lit_hd _ _ _ _); exact idpath.
    - refine (_; pw_nalls (n := 2) _ Δ 0 _); intro σ.
      refine (pw_lit_hd _ _ _ _); exact idpath.
    - refine (_; pw_nalls (n := 1) _ Δ 0 _); intro σ.
      refine (pw_lit_hd _ _ _ _); exact idpath.
    - refine (_; pw_nalls (n := 2) _ Δ 0 _); intro σ.
      refine (pw_lit_hd _ _ _ _); exact idpath.
    - (* [x = 0 ∨ ∃y. x = S y]: the witness is the predecessor *)
      refine (_; pw_nalls (n := 1) _ Δ 2 _); intro σ; cbn -[fin_ht].
      q_step.
      refine (pw_ex (Γ := _ :: _) _ (nat_pred (tval (σ var0))) (fin_ht 0) (inl idpath)
                (cnf_lt_succ _) _).
      refine (pw_lit_hd _ _ _ _).
      refine (ap tval (subst_lift_inst σ (num _) (inr tt)) @ _ @ (ap S (tval_num _))^).
      change (tval (σ var0) <> 0) in e.
      change (tval (σ var0) = (nat_pred (tval (σ var0))).+1).
      destruct (tval (σ var0)) as [|m]; [destruct (e idpath)|reflexivity].
  Qed.

  (** * 3. Discharging axioms by cuts *)

  (** A cut at any heights and cut bounds. *)
  Lemma pw_cut_max {ρ1 ρ2 : nat} {α1 α2 : cnf} {Γ : list (nform 0)} (C : nform 0)
    : pw ρ1 α1 (C :: Γ) -> pw ρ2 α2 (nneg C :: Γ)
      -> pw (nat_max (nat_max ρ1 ρ2) (S (nrank C))) (cnf_succ (cnf_max α1 α2)) Γ.
  Proof.
    intros d1 d2.
    refine (pw_cut C α1 α2 (leq_nat_max_r _ _)
              (cnf_le_lt_trans (cnf_le_max_l _ _) (cnf_lt_succ _)) _
              (cnf_le_lt_trans (cnf_le_max_r _ _) (cnf_lt_succ _)) _).
    - exact (pw_cut_bound (leq_trans (leq_nat_max_l ρ1 ρ2) (leq_nat_max_l _ _)) d1).
    - exact (pw_cut_bound (leq_trans (leq_nat_max_r ρ1 ρ2) (leq_nat_max_l _ _)) d2).
  Qed.

End Q.

(** A formula alone is derivable at some height and cut bound. *)
Definition pw_derivable (A : nform 0) : Type
  := {ρ : nat & {α : cnf & pw ρ α (A :: nil)}}.

Example pw_derivable_refl : pw_derivable (nlit true tzero tzero)
  := (0; (cnf_zero; pw_lit true tzero tzero (inlist_here _ _) idpath)).

Section Discharge.

  Context `{Funext}.

  (** The negated hypotheses of [⊢ L, ¬ψ₁, …, ¬ψₖ] cut away, one at a
      time, against derivations of the [ψᵢ]. *)
  Lemma pw_discharge (L : nform 0) (Γ : list (form pa_sig 0))
    : (forall ψ, InList ψ Γ -> merely (pw_derivable (ntr ψ)))
      -> forall ρ α, pw ρ α (L :: list_map (fun ψ => nneg (ntr ψ)) Γ)
      -> merely (pw_derivable L).
  Proof.
    induction Γ as [|ψ Γ IH]; intros D ρ α d; [exact (tr (ρ; (α; d)))|].
    pose proof (D ψ (inl idpath)) as Dψ; strip_truncations; destruct Dψ as [ρ' [α' e]].
    refine (IH (fun χ i => D χ (inr i)) _ _ (pw_cut_max (ntr ψ) _ _)).
    - refine (pw_weaken e _); intros B [p|[]]; exact (inl p).
    - refine (pw_weaken d _); intros B [p|[p|j]];
        [exact (inr (inl p))|exact (inl p)|exact (inr (inr j))].
  Qed.

  (** A theory whose axioms are derivable in [PA_ω] proves no
      contradiction. *)
  Theorem pw_theory_consistent (T : theory)
    : (forall φ, T φ -> merely (pw_derivable (ntr φ))) -> tprv T fbot -> Empty.
  Proof.
    intros hT t; strip_truncations; destruct t as [Γ [hΓ d]].
    destruct (pw_embed_closed d) as [ρ [h e]].
    pose proof (pw_discharge _ Γ (fun ψ i => hT ψ (hΓ ψ i)) _ _ e) as f.
    strip_truncations; destruct f as [ρ' [α' f]].
    exact (pw_consistent (pw_inv_false (nfalse_neq _) f)).
  Qed.

  (** Robinson's [Q] is consistent, by cut elimination in [PA_ω]. *)
  Theorem robinson_consistent_pw : tprv robinson fbot -> Empty.
  Proof.
    refine (pw_theory_consistent robinson _); intros φ r; strip_truncations.
    destruct r as [a p]; destruct p.
    destruct (pw_q_axiom a nil) as [h d]; exact (tr (0; (fin_ht h; d))).
  Qed.

End Discharge.
