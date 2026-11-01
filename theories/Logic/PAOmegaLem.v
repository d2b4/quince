(** Excluded middle in [PA_ω] with a bound on the height. For a formula
    [A] of rank at most [r] and two closing substitutions [σ], [τ]
    whose terms have equal values, the sequent [¬A[σ], A[τ], Γ] has a
    cut-free derivation of height [lem_ht r = 2r] ([pw_lem_gen]); by
    induction on [A], each connective spending two rules, one on each
    side. The bound depends on the rank only, so it is uniform over the
    instances of a quantifier, as the ω-rule needs. With [σ = τ] it is
    [⊢ ¬A, A] ([pw_lem]); with one variable it interchanges two closed
    terms of equal value ([pw_lem_term]). The induction goes through
    substitution, which composes ([nsubst_nsubst]), and the value of a
    closed term under a substitution, which depends on the values of
    the substituted terms only ([tval_subst_ext]).

    Original, after Bryce and Goré, "A formally verified constructive
    proof of the consistency of Peano arithmetic using ordinal
    assignments", arXiv 2603.00487v1 (2026), section 2.5, pp. 18-20:
    the construction of [¬A ∨ A] by induction on the connectives of
    [A] at height [2n + 1], and Theorem 9, [LEM_term], p. 20, for two
    formulas equal up to closed terms of equal value. Here a height
    bounds the premises' heights, so the bound is [2n], and the two
    forms are one lemma over substitutions.

    Contents:
    1. Substitution of formulas
    2. Values under substitution
    3. Excluded middle

    Layer: Logic.
    Dependencies: Syntax, KripkeModel, TarskiModel, RobinsonModel,
    RobinsonLeibniz, ArithNnf, CantorNormalForm, CantorWellFounded,
    CantorArith, PAOmega, PAOmegaInversion; TypeTheory Binding,
    Substitution; Hierarchy Fin, List; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin List.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax KripkeModel TarskiModel Robinson RobinsonModel.
From Quince.Logic Require Import RobinsonLeibniz.
From Quince.Logic Require Import CantorNormalForm CantorWellFounded CantorArith.
From Quince.Logic Require Import ArithNnf PAOmega PAOmegaInversion.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** The height of excluded middle at rank [r]: two rules per
    connective. *)
Fixpoint lem_ht (r : nat) : cnf
  := match r with
     | 0 => cnf_zero
     | S r => cnf_succ (cnf_succ (lem_ht r))
     end.

Example lem_ht_one : lem_ht 1 = cnf_fin 1 := idpath.

Section Lem.

  Context `{Funext}.

  (** * 1. Substitution of formulas *)

  Lemma nsubst_ext {m : nat} (A : nform m) {n : nat} (σ σ' : Fin m -> term pa_sig n)
    (h : forall x, σ x = σ' x) : nsubst A σ = nsubst A σ'.
  Proof.
    revert n σ σ' h;
      induction A as [m b s t|m A IHA B IHB|m A IHA B IHB|m A IHA|m A IHA];
      intros n σ σ' h; cbn.
    - exact (ap011 (nlit b) (subst_ext _ _ _ h) (subst_ext _ _ _ h)).
    - exact (ap011 nand (IHA _ _ _ h) (IHB _ _ _ h)).
    - exact (ap011 nor (IHA _ _ _ h) (IHB _ _ _ h)).
    - exact (ap nall (IHA _ _ _ (lift_sub_ext 1 σ σ' h))).
    - exact (ap nex (IHA _ _ _ (lift_sub_ext 1 σ σ' h))).
  Qed.

  Lemma nsubst_var {n : nat} (A : nform n) : nsubst A tvar = A.
  Proof.
    induction A as [n b s t|n A IHA B IHB|n A IHA B IHB|n A IHA|n A IHA]; cbn.
    - exact (ap011 (nlit b) (subst_var _) (subst_var _)).
    - exact (ap011 nand IHA IHB).
    - exact (ap011 nor IHA IHB).
    - exact (ap nall (nsubst_ext _ _ _ (lift_sub_var 1) @ IHA)).
    - exact (ap nex (nsubst_ext _ _ _ (lift_sub_var 1) @ IHA)).
  Qed.

  Lemma nsubst_nsubst {l : nat} (A : nform l) {m n : nat} (σ : Fin l -> term pa_sig m)
    (τ : Fin m -> term pa_sig n) : nsubst (nsubst A σ) τ = nsubst A (fun x => subst (σ x) τ).
  Proof.
    revert m n σ τ;
      induction A as [l b s t|l A IHA B IHB|l A IHA B IHB|l A IHA|l A IHA];
      intros m n σ τ; cbn.
    - exact (ap011 (nlit b) (subst_subst _ _ _) (subst_subst _ _ _)).
    - exact (ap011 nand (IHA _ _ _ _) (IHB _ _ _ _)).
    - exact (ap011 nor (IHA _ _ _ _) (IHB _ _ _ _)).
    - exact (ap nall (IHA _ _ _ _ @ nsubst_ext _ _ _ (lift_sub_comp 1 σ τ))).
    - exact (ap nex (IHA _ _ _ _ @ nsubst_ext _ _ _ (lift_sub_comp 1 σ τ))).
  Qed.

  (** A variable kept by the lift and instantiated again is the
      substituted term. *)
  Lemma subst_lift_inst {n : nat} (σ : Fin n -> term pa_sig 0) (u : term pa_sig 0)
    (j : Fin n) : subst (lift_sub 1 σ (inl j)) (inst_sub u) = σ j.
  Proof.
    refine (subst_rename _ _ _ @ _ @ subst_var _).
    apply subst_ext; intro x; reflexivity.
  Qed.

  (** * 2. Values under substitution *)

  Lemma tval_subst_ext {m : nat} (s : term pa_sig m) (σ τ : Fin m -> term pa_sig 0)
    (h : forall i, tval (σ i) = tval (τ i)) : tval (subst s σ) = tval (subst s τ).
  Proof.
    unfold tval, teval.
    rewrite !keval_subst; try exact _.
    exact (ap _ (path_forall _ _ h)).
  Qed.

  Lemma nlit_true_or (b : Bool) (s t : term pa_sig 0)
    : nlit_true b s t + nlit_true (negb b) s t.
  Proof.
    destruct (dec (nlit_true b s t)) as [x|x]; [left; exact x|right].
    destruct b; cbn in *; [exact x|exact (stable x)].
  Qed.

  (** Substitutions of equal values stay so under a quantifier
      instantiated by a numeral. *)
  Lemma tval_lift_inst {n : nat} (σ τ : Fin n -> term pa_sig 0)
    (h : forall i, tval (σ i) = tval (τ i)) (k : nat) (i : Fin (S n))
    : tval (subst (lift_sub 1 σ i) (inst_sub (num k)))
      = tval (subst (lift_sub 1 τ i) (inst_sub (num k))).
  Proof.
    destruct i as [j|[]]; [|reflexivity].
    rewrite !subst_lift_inst; exact (h j).
  Qed.

  (** * 3. Excluded middle *)

  Lemma pw_lem_gen {n : nat} (A : nform n)
    : forall (r : nat) (σ τ : Fin n -> term pa_sig 0),
      nrank A <= r -> (forall i, tval (σ i) = tval (τ i))
      -> forall Γ, pw 0 (lem_ht r) (nneg (nsubst A σ) :: nsubst A τ :: Γ).
  Proof.
    induction A as [n b s t|n A IHA B IHB|n A IHA B IHB|n A IHA|n A IHA];
      intros r σ τ hr h Γ.
    - cbn. destruct (nlit_true_or b (subst s τ) (subst t τ)) as [x|x].
      + exact (pw_lit (Γ := _ :: _ :: _) b _ _ (inr (inl idpath)) x).
      + refine (pw_lit (Γ := _ :: _ :: _) (negb b) _ _ (inl idpath) _).
        unfold nlit_true in *.
        rewrite (tval_subst_ext s σ τ h), (tval_subst_ext t σ τ h); exact x.
    - destruct r as [|r]; [exact (Empty_rec (not_lt_zero_r _ hr))|].
      pose (hA := leq_trans (leq_nat_max_l _ _) (leq_pred' hr)).
      pose (hB := leq_trans (leq_nat_max_r _ _) (leq_pred' hr)).
      cbn. refine (pw_and (Γ := _ :: _ :: _) _ _ (cnf_succ (lem_ht r)) (cnf_succ (lem_ht r))
                     (inr (inl idpath)) (cnf_lt_succ _) _ (cnf_lt_succ _) _).
      + refine (pw_orl (Γ := _ :: _ :: _ :: _) _ _ (lem_ht r) (inr (inl idpath))
                  (cnf_lt_succ _) _).
        exact (IHA r σ τ hA h _).
      + refine (pw_orr (Γ := _ :: _ :: _ :: _) _ _ (lem_ht r) (inr (inl idpath))
                  (cnf_lt_succ _) _).
        exact (IHB r σ τ hB h _).
    - destruct r as [|r]; [exact (Empty_rec (not_lt_zero_r _ hr))|].
      pose (hA := leq_trans (leq_nat_max_l _ _) (leq_pred' hr)).
      pose (hB := leq_trans (leq_nat_max_r _ _) (leq_pred' hr)).
      cbn. refine (pw_and (Γ := _ :: _ :: _) _ _ (cnf_succ (lem_ht r)) (cnf_succ (lem_ht r))
                     (inl idpath) (cnf_lt_succ _) _ (cnf_lt_succ _) _).
      + refine (pw_orl (Γ := _ :: _ :: _ :: _) _ _ (lem_ht r) (inr (inr (inl idpath)))
                  (cnf_lt_succ _) _).
        exact (pw_weaken (IHA r σ τ hA h _) (seq_incl_swap _ _ _)).
      + refine (pw_orr (Γ := _ :: _ :: _ :: _) _ _ (lem_ht r) (inr (inr (inl idpath)))
                  (cnf_lt_succ _) _).
        exact (pw_weaken (IHB r σ τ hB h _) (seq_incl_swap _ _ _)).
    - destruct r as [|r]; [exact (Empty_rec (not_lt_zero_r _ hr))|].
      cbn. refine (pw_all (Γ := _ :: _ :: _) _ (fun _ => cnf_succ (lem_ht r)) (inr (inl idpath))
                     (fun _ => cnf_lt_succ _) _); intro k.
      refine (pw_ex (Γ := _ :: _ :: _ :: _) _ k (lem_ht r) (inr (inl idpath))
                (cnf_lt_succ _) _).
      rewrite ninst_nneg; unfold ninst; rewrite !nsubst_nsubst.
      exact (IHA r _ _ (leq_pred' hr) (tval_lift_inst σ τ h k) _).
    - destruct r as [|r]; [exact (Empty_rec (not_lt_zero_r _ hr))|].
      cbn. refine (pw_all (Γ := _ :: _ :: _) _ (fun _ => cnf_succ (lem_ht r)) (inl idpath)
                     (fun _ => cnf_lt_succ _) _); intro k.
      refine (pw_ex (Γ := _ :: _ :: _ :: _) _ k (lem_ht r) (inr (inr (inl idpath)))
                (cnf_lt_succ _) _).
      refine (pw_weaken _ (seq_incl_swap _ _ _)).
      rewrite ninst_nneg; unfold ninst; rewrite !nsubst_nsubst.
      exact (IHA r _ _ (leq_pred' hr) (tval_lift_inst σ τ h k) _).
  Qed.

  (** [⊢ ¬A, A] without cuts, at a height from the rank of [A]. *)
  Theorem pw_lem (A : nform 0) (Γ : list (nform 0))
    : pw 0 (lem_ht (nrank A)) (nneg A :: A :: Γ).
  Proof.
    refine (transport (fun B => pw 0 (lem_ht (nrank A)) (nneg B :: B :: Γ)) (nsubst_var A) _).
    exact (pw_lem_gen A (nrank A) tvar tvar (leq_refl _) (fun _ => idpath) Γ).
  Qed.

  (** Theorem 9 of Bryce and Goré: [⊢ ¬A(s), A(t)] for closed terms
      [s], [t] of equal value. *)
  Theorem pw_lem_term (A : nform 1) (s t : term pa_sig 0) (e : tval s = tval t)
    (Γ : list (nform 0))
    : pw 0 (lem_ht (nrank A)) (nneg (nsubst A (inst_sub s)) :: nsubst A (inst_sub t) :: Γ).
  Proof.
    refine (pw_lem_gen A (nrank A) _ _ (leq_refl _) _ Γ).
    intros [[]|[]]; exact e.
  Qed.

End Lem.
