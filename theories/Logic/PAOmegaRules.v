(** The translation of first-order arithmetic into [PA_ω]'s language,
    and the rules of natural deduction derived in [PA_ω] at finite
    heights. A formula of [pa_sig] goes to a formula in negation normal
    form ([ntr]): [⊥] to the false literal [0 ≠ 0], an implication
    [φ → ψ] to [¬φ ∨ ψ] with the negation pushed inward; the
    translation commutes with substitution ([ntr_fsubst]). Heights are
    the finite ordinals [fin_ht h]. Each rule below is stated for a
    sequent [Δ] that holds the rule's conclusion, its premises on [Δ]
    with one formula added, as the embedding of [nd] will use them: a
    hypothesis and its negation ([pw_ax]); [∨]-elimination and modus
    ponens by a cut ([pw_or_elim], [pw_mp]); [∀]-elimination and
    [∃]-introduction at a closed term, by a cut against excluded middle
    with the term's numeral ([pw_all_elim], [pw_ex_term]);
    [∃]-elimination by a cut and the ω-rule ([pw_ex_elim]); and
    Peirce's law without cuts ([pw_peirce]). Each rule raises the
    height by two at most, and the heights do not depend on the terms
    of the formulas, so they are uniform over the instances of a
    quantifier.

    Original, after Bryce and Goré, "A formally verified constructive
    proof of the consistency of Peano arithmetic using ordinal
    assignments", arXiv 2603.00487v1 (2026), section 2.6, pp. 20-21:
    Theorem 11, the embedding with heights and degrees computed from
    the derivation in place of Theorem 10's existential, and Definition
    19, generalisation over every closed instance. Their source
    calculus is a Hilbert calculus; here the rules are those of
    [Logic/NaturalDeduction]'s [nd].

    Contents:
    1. The translation
    2. Finite heights
    3. Derived rules

    Layer: Logic.
    Dependencies: Syntax, KripkeModel, TarskiModel, Robinson,
    RobinsonModel, RobinsonLeibniz, CantorNormalForm,
    CantorWellFounded, CantorArith, ArithNnf, PAOmega,
    PAOmegaInversion, PAOmegaLem; TypeTheory Binding, Substitution;
    Hierarchy Fin, List; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin List.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax KripkeModel TarskiModel Robinson RobinsonModel.
From Quince.Logic Require Import RobinsonLeibniz.
From Quince.Logic Require Import CantorNormalForm CantorWellFounded CantorArith.
From Quince.Logic Require Import ArithNnf PAOmega PAOmegaInversion PAOmegaLem.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. The translation *)

Fixpoint ntr {n : nat} (φ : form pa_sig n) : nform n
  := match φ with
     | @fbot _ _ => nlit false tzero tzero
     | @fatom _ _ P ts => nlit true (ts (inl (inr tt))) (ts (inr tt))
     | @fimp _ _ φ ψ => nor (nneg (ntr φ)) (ntr ψ)
     | @fand _ _ φ ψ => nand (ntr φ) (ntr ψ)
     | @forr _ _ φ ψ => nor (ntr φ) (ntr ψ)
     | @fall _ _ φ => nall (ntr φ)
     | @fex _ _ φ => nex (ntr φ)
     end.

(** [∀x. x = 0 → 0 = x] is [∀x. x ≠ 0 ∨ 0 = x]. *)
Example ntr_example
  : ntr (fall (fimp (feq v0 tzero) (feq tzero v0)) : form pa_sig 0)
    = nall (nor (nlit false v0 tzero) (nlit true tzero v0))
  := idpath.

Lemma tval_num (k : nat) : tval (num (n := 0) k) = k.
Proof.
  induction k as [|k IH]; [reflexivity|]. exact (ap S IH).
Qed.

(** The translation of [⊥] is false. *)
Definition nfalse_neq (s : term pa_sig 0) : nfalse (nlit false s s) := fun f => f idpath.

(** * 2. Finite heights *)

Fixpoint fin_ht (h : nat) : cnf
  := match h with
     | 0 => cnf_zero
     | S h => cnf_succ (fin_ht h)
     end.

Example fin_ht_two : fin_ht 2 = cnf_fin 1 := idpath.

Lemma fin_ht_le {h h' : nat} : h <= h' -> cnf_le (fin_ht h) (fin_ht h').
Proof.
  intro e; induction e as [|h' e IH]; [exact (cnf_le_refl _)|].
  exact (cnf_le_trans IH (inl (cnf_lt_succ _))).
Qed.

Lemma fin_ht_lt {h h' : nat} : h < h' -> cnf_lt (fin_ht h) (fin_ht h').
Proof.
  intro e; exact (cnf_lt_le_trans (cnf_lt_succ _) (fin_ht_le e)).
Qed.

Lemma lem_ht_fin (r : nat) : lem_ht r = fin_ht (r + r).
Proof.
  induction r as [|r IH]; [reflexivity|].
  simpl; rewrite IH, nat_add_succ_r; reflexivity.
Qed.

Lemma pw_up {ρ ρ' h h' : nat} {Γ : list (nform 0)}
  : ρ <= ρ' -> h <= h' -> pw ρ (fin_ht h) Γ -> pw ρ' (fin_ht h') Γ.
Proof.
  intros e e' d; exact (pw_cut_bound e (pw_raise (fin_ht_le e') d)).
Qed.

Lemma seq_incl_absorb {A : nform 0} {Δ : list (nform 0)}
  : InList A Δ -> seq_incl (A :: Δ) Δ.
Proof.
  intros i B [p|j]; [destruct p; exact i|exact j].
Qed.

Section Rules.

  Context `{Funext}.

  Lemma ntr_fsubst {m : nat} (φ : form pa_sig m) {n : nat} (σ : Fin m -> term pa_sig n)
    : ntr (fsubst φ σ) = nsubst (ntr φ) σ.
  Proof.
    revert n σ;
      induction φ as [m|m P ts|m φ IHφ ψ IHψ|m φ IHφ ψ IHψ|m φ IHφ ψ IHψ|m φ IHφ|m φ IHφ];
      intros n σ; cbn.
    - exact (ap011 (nlit false) (subst_tzero σ)^ (subst_tzero σ)^).
    - reflexivity.
    - rewrite IHφ, IHψ, nsubst_nneg; reflexivity.
    - rewrite IHφ, IHψ; reflexivity.
    - rewrite IHφ, IHψ; reflexivity.
    - rewrite IHφ; reflexivity.
    - rewrite IHφ; reflexivity.
  Qed.

  (** * 3. Derived rules *)

  (** A sequent holding a formula and its negation. *)
  Lemma pw_ax {Δ : list (nform 0)} (A : nform 0)
    : InList A Δ -> InList (nneg A) Δ -> pw 0 (fin_ht (nrank A + nrank A)) Δ.
  Proof.
    intros i j; rewrite <- lem_ht_fin.
    refine (pw_weaken (pw_lem A nil) _).
    intros B [p|[p|[]]]; destruct p; assumption.
  Qed.

  (** A cut on [A ∨ B], whose negation [¬A ∧ ¬B] comes from [¬A] and
      [¬B]. *)
  Lemma pw_or_elim {ρ h : nat} {Δ : list (nform 0)} (A B : nform 0)
    : nrank (nor A B) < ρ
      -> pw ρ (fin_ht h) (nor A B :: Δ) -> pw ρ (fin_ht h) (nneg A :: Δ)
      -> pw ρ (fin_ht h) (nneg B :: Δ) -> pw ρ (fin_ht (S (S h))) Δ.
  Proof.
    intros r d1 d2 d3.
    refine (pw_cut (α := fin_ht (S (S h))) (nor A B) (fin_ht h) (fin_ht (S h)) r
              (fin_ht_lt (leq_succ_r (leq_refl _))) d1 (cnf_lt_succ _) _).
    refine (pw_and (Γ := _ :: _) (nneg A) (nneg B) (fin_ht h) (fin_ht h) (inl idpath)
              (cnf_lt_succ _) _ (cnf_lt_succ _) _).
    - exact (pw_weaken d2 (seq_incl_cons _ (seq_incl_tl _ _))).
    - exact (pw_weaken d3 (seq_incl_cons _ (seq_incl_tl _ _))).
  Qed.

  (** Modus ponens: from [¬A ∨ B] and [A], the formula [B] of [Δ]. *)
  Lemma pw_mp {ρ h : nat} {Δ : list (nform 0)} (A B : nform 0)
    : InList B Δ -> nrank (nor (nneg A) B) < ρ -> nrank B + nrank B <= h
      -> pw ρ (fin_ht h) (nor (nneg A) B :: Δ) -> pw ρ (fin_ht h) (A :: Δ)
      -> pw ρ (fin_ht (S (S h))) Δ.
  Proof.
    intros i r e d1 d2.
    refine (pw_or_elim _ _ r d1 _ _).
    - rewrite nneg_nneg; exact d2.
    - refine (pw_up (leq_zero_l _) _ (pw_ax (Δ := _ :: _) (nneg B) (inl idpath) _)).
      + rewrite nrank_nneg; exact e.
      + rewrite nneg_nneg; exact (inr i).
  Qed.

  (** [∀]-elimination at a closed term [u]: a cut on [∀A], whose
      negation [∃¬A] takes the numeral of [u]'s value as its witness. *)
  Lemma pw_all_elim {ρ h : nat} {Δ : list (nform 0)} (A : nform 1) (u : term pa_sig 0)
    : InList (nsubst A (inst_sub u)) Δ -> nrank (nall A) < ρ -> nrank A + nrank A <= h
      -> pw ρ (fin_ht h) (nall A :: Δ) -> pw ρ (fin_ht (S (S h))) Δ.
  Proof.
    intros i r e d.
    refine (pw_cut (α := fin_ht (S (S h))) (nall A) (fin_ht h) (fin_ht (S h)) r
              (fin_ht_lt (leq_succ_r (leq_refl _))) d (cnf_lt_succ _) _).
    refine (pw_ex (Γ := _ :: _) (nneg A) (tval u) (fin_ht h) (inl idpath) (cnf_lt_succ _) _).
    rewrite ninst_nneg; unfold ninst.
    pose (d0 := pw_lem_term A (num (tval u)) u (tval_num _) nil).
    rewrite lem_ht_fin in d0.
    refine (pw_up (leq_zero_l _) e (pw_weaken d0 _)).
    intros B [p|[p|[]]]; destruct p; [exact (inl idpath)|exact (inr (inr i))].
  Qed.

  (** [∃]-introduction at a closed term [u]: the witness is the
      numeral of [u]'s value, reached by a cut on [A(u)]. *)
  Lemma pw_ex_term {ρ h : nat} {Δ : list (nform 0)} (A : nform 1) (u : term pa_sig 0)
    : InList (nex A) Δ -> nrank A < ρ -> nrank A + nrank A <= h
      -> pw ρ (fin_ht h) (nsubst A (inst_sub u) :: Δ) -> pw ρ (fin_ht (S (S h))) Δ.
  Proof.
    intros i r e d.
    refine (pw_ex (α := fin_ht (S (S h))) A (tval u) (fin_ht (S h)) i (cnf_lt_succ _) _).
    refine (pw_cut (α := fin_ht (S h)) (nsubst A (inst_sub u)) (fin_ht h) (fin_ht h) _
              (cnf_lt_succ _) _ (cnf_lt_succ _) _).
    - rewrite nrank_nsubst; exact r.
    - exact (pw_weaken d (seq_incl_cons _ (seq_incl_tl _ _))).
    - pose (d0 := pw_lem_term A u (num (tval u)) (tval_num _)^ Δ).
      rewrite lem_ht_fin in d0.
      exact (pw_up (leq_zero_l _) e d0).
  Qed.

  (** [∃]-elimination: a cut on [∃A], whose negation [∀¬A] comes by
      the ω-rule from every instance [¬A(k̄)]. *)
  Lemma pw_ex_elim {ρ h : nat} {Δ : list (nform 0)} (A : nform 1)
    : nrank (nex A) < ρ -> pw ρ (fin_ht h) (nex A :: Δ)
      -> (forall k, pw ρ (fin_ht h) (nneg (ninst A k) :: Δ)) -> pw ρ (fin_ht (S (S h))) Δ.
  Proof.
    intros r d1 d2.
    refine (pw_cut (α := fin_ht (S (S h))) (nex A) (fin_ht h) (fin_ht (S h)) r
              (fin_ht_lt (leq_succ_r (leq_refl _))) d1 (cnf_lt_succ _) _).
    refine (pw_all (Γ := _ :: _) (nneg A) (fun _ => fin_ht h) (inl idpath)
              (fun _ => cnf_lt_succ _) _).
    intro k; rewrite ninst_nneg.
    exact (pw_weaken (d2 k) (seq_incl_cons _ (seq_incl_tl _ _))).
  Qed.

  (** Peirce's law [((A → B) → A) → A], translated, without cuts. *)
  Lemma pw_peirce {Δ : list (nform 0)} (A B : nform 0)
    : InList (nor (nneg (nor (nneg (nor (nneg A) B)) A)) A) Δ
      -> pw 0 (fin_ht (S (S (S (S (nrank A + nrank A)))))) Δ.
  Proof.
    intros i.
    refine (pw_orl _ _ (fin_ht (S (S (S (nrank A + nrank A))))) i (cnf_lt_succ _) _).
    refine (pw_orr (Γ := _ :: _) _ _ (fin_ht (S (S (nrank A + nrank A)))) (inr i)
              (cnf_lt_succ _) _).
    refine (pw_and (Γ := _ :: _ :: _) (nneg (nneg (nor (nneg A) B))) (nneg A)
              (fin_ht (S (nrank A + nrank A))) (fin_ht (S (nrank A + nrank A)))
              (inr (inl idpath)) (cnf_lt_succ _) _ (cnf_lt_succ _) _).
    - refine (transport (fun X => pw 0 (fin_ht (S (nrank A + nrank A))) (X :: _))
                (nneg_nneg (nor (nneg A) B))^ _).
      refine (pw_orl (Γ := _ :: _ :: _ :: _) (nneg A) B (fin_ht (nrank A + nrank A))
                (inl idpath) (cnf_lt_succ _) _).
      exact (pw_ax (Δ := _ :: _ :: _ :: _ :: _) A (inr (inr (inl idpath))) (inl idpath)).
    - exact (pw_up (leq_refl 0) (leq_succ_r (leq_refl _))
               (pw_ax (Δ := _ :: _ :: _ :: _) A (inr (inl idpath)) (inl idpath))).
  Qed.

End Rules.
