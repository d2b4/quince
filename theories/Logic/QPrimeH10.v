(** Hilbert's tenth problem reduced to every axiomatisation extending
    [Q′] ([Logic/RobinsonQPrime]) whose Friedman translation holds in
    ℕ. A solvable equation's formula [φ_{p,q}] is derived from [Q′]
    intuitionistically ([qprime_dio_iprv]), and so holds in every model
    of [Q′] ([qprime_dio_model]). For a theory [T] containing [Q′] whose
    axioms hold in ℕ under Friedman's translation, for every reading of
    [⊥] ([FriedmanSound]), [T] derives classically only positive
    sentences true in ℕ ([theory_sound_positive]), is consistent
    ([theory_consistent]), and derives [φ_{p,q}] exactly when [p = q]
    is solvable ([h10_theory_iff], [h10_reduction]): [H10] reduces to
    [T]. Completeness of such a [T] with a semi-decidable derivability
    then decides [H10] ([complete_decides_h10]). Q and [Q′] are such
    theories ([friedmansound_robinson], [friedmansound_qprime]).

    Original, following Kirst and Hermes, "Synthetic undecidability and
    incompleteness of first-order axiom systems in Coq", ITP 2021,
    LIPIcs 193, 23:1-23:20, section 4: Fact 19 (p. 23:8), Lemma 23,
    Fact 24 and Theorem 25 (p. 23:9), and Theorem 26 (p. 23:9) without
    its last step. The extended version, J. Autom. Reason. 67:13
    (2023), read later in its rendered pp. 10, 11 and 13, numbers these
    Fact 20 (p. 10), Lemma 24, Fact 25 and Theorems 26 and 27 (p. 11),
    and adds Theorem 34 (p. 13), which replaces Theorem 27's [LEM] by
    the Friedman translation holding in ℕ ([ℕ ⊨ A^F]), as here; the
    last step is [Logic/QPrimeHalting]. Differences: the models are Tarski structures with an
    exploding reading of [⊥] and equality a predicate, so Fact 19 is
    reached through Fact 24 and soundness rather than through the
    homomorphism [µ]; Theorem 25 carries parameters; the last step of
    Theorem 26, from deciding [H10] to deciding the halting problem of
    Turing machines, needs that problem's reduction to [H10] and is not
    here.

    Contents:
    1. Facts 24 and 19: solvable equations
    2. Theorems 25 and 26: H10 reduces to extensions of [Q′]

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks ListLength.
From Quince.Logic Require Import Syntax TarskiModel TarskiSound TarskiFull
  NegativeFragment Robinson RobinsonQPrime SigmaCompleteness SigmaCompletenessFull
  RobinsonFriedman Diophantine SyntheticComputability FormalSystem.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Facts 24 and 19: solvable equations *)

Section Solvable.

  Context `{Funext}.

  (** Lemma 23 and Fact 24: [Q′] derives [φ_{p,q}] at the numerals of
      the parameters of a solution, intuitionistically. *)
  Theorem qprime_dio_iprv {m n : nat} (p q : dpoly (m + n)) (v : Fin n -> nat)
    (s : dio_solvable p q v) : iprv qprime (fsubst (dio_form p q) (nums v)).
  Proof.
    strip_truncations. destruct s as [w e].
    refine (iprv_fexs qprime m _ (nums v) (nums w) _).
    apply iprv_of_qpd.
    pose (u := fin_app m n w v).
    assert (r : fin_app m n (nums w) (nums v) = fun x => num (u x)).
    { apply path_forall. intro x. unfold u.
      exact (fin_app_compose num m n w v x)^. }
    unfold dio_matrix. rewrite fsubst_feq, r.
    pose proof (qpd_teval (dp_term p) u) as dp.
    pose proof (qpd_teval (dp_term q) u) as dq.
    rewrite !teval_dp_term in dp, dq.
    refine (qpd_trans dp _). rewrite e. exact (qpd_sym dq).
  Qed.

  Corollary qprime_dio_tprv {m n : nat} (p q : dpoly (m + n)) (v : Fin n -> nat)
    (s : dio_solvable p q v) : tprv qprime (fsubst (dio_form p q) (nums v)).
  Proof.
    exact (iprv_tprv qprime (qprime_dio_iprv p q v s)).
  Qed.

  (** Fact 19: a solvable equation's formula holds in every model of
      [Q′], for any exploding reading of [⊥]. *)
  Theorem qprime_dio_model {m n : nat} (p q : dpoly (m + n)) (v : Fin n -> nat)
    (s : dio_solvable p q v) {D : Type} (M : TarskiStructure pa_sig D) (A : HProp)
    (hE : TExploding M A) (hM : forall (a : qp_ax) ρ, tsat M A (qp_axiom a) ρ)
    (ρ : Fin 0 -> D)
    : tsat M A (fsubst (dio_form p q) (nums v)) ρ.
  Proof.
    pose proof (ishprop_tsat M A (fsubst (dio_form p q) (nums v)) ρ).
    pose proof (qprime_dio_iprv p q v s) as d. strip_truncations.
    destruct d as [Γ [hΓ d]].
    refine (tarski_sound_intu M A hE d ρ _).
    intros ψ i. pose proof (ishprop_tsat M A ψ ρ).
    refine (Trunc_rec _ (hΓ ψ i)). intros [a e]. destruct e. exact (hM a ρ).
  Qed.

End Solvable.

(** * 2. Theorems 25 and 26: H10 reduces to extensions of [Q′] *)

(** A theory whose axioms hold in ℕ under Friedman's translation, for
    every reading [A] of [⊥]. *)
Definition FriedmanSound (T : theory) : Type
  := forall (A : HProp) (φ : form pa_sig 0) (ρ : Fin 0 -> nat),
       T φ -> tsat (nat_fmodel A) A (ggn φ) ρ.

(** [H10]: closed polynomial equations with a solution. *)
Definition h10_problem : Type := {m : nat & (dpoly (m + 0) * dpoly (m + 0))%type}.

Definition fin0_nat : Fin 0 -> nat := fun x => Empty_rec x.

Definition h10 (x : h10_problem) : Type
  := dio_solvable (fst x.2) (snd x.2) fin0_nat.

(** The formula [φ_{p,q}] of an instance. *)
Definition h10_form (x : h10_problem) : form pa_sig 0
  := fsubst (dio_form (fst x.2) (snd x.2)) (nums fin0_nat).

(** [2 = 1 + 1] has the empty solution. *)
Example h10_two
  : h10 (0; (dp_cst 2, dp_add (dp_cst 1) (dp_cst 1)))
  := tr (fin0_nat; idpath).

Section Reduction.

  Context `{Funext}.

  Lemma friedmansound_robinson : FriedmanSound robinson.
  Proof.
    intros A φ ρ h. pose proof (ishprop_tsat (nat_fmodel A) A (ggn φ) ρ).
    refine (Trunc_rec _ h). intros [a e]. destruct e.
    exact (tsat_fggn_q_axiom A a ρ).
  Qed.

  Lemma friedmansound_qprime : FriedmanSound qprime.
  Proof.
    intros A φ ρ h. exact (friedmansound_robinson A φ ρ (qprime_robinson φ h)).
  Qed.

  Context (T : theory) (hQ : forall φ, qprime φ -> T φ) (hF : FriedmanSound T).

  (** What [T] derives holds translated, for every reading of [⊥]. *)
  Theorem theory_sound_friedman (A : HProp) (φ : form pa_sig 0) (p : tprv T φ)
    (ρ : Fin 0 -> nat)
    : tsat (nat_fmodel A) A (ggn φ) ρ.
  Proof.
    pose proof (ishprop_tsat (nat_fmodel A) A (ggn φ) ρ).
    strip_truncations. destruct p as [Γ [hΓ d]].
    refine (tarski_sound_intu (nat_fmodel A) A (fmodel_texploding A)
              (fst (ggn_correct Γ φ) d) ρ _).
    intros ψ i. destruct (inlist_map' ggn Γ ψ i) as [χ [e j]]. destruct e.
    exact (hF A χ ρ (hΓ χ j)).
  Qed.

  (** A positive sentence [T] derives is true in ℕ. *)
  Theorem theory_sound_positive (φ : form pa_sig 0) (h : fpositive φ) (p : tprv T φ)
    (ρ : Fin 0 -> nat)
    : nsat φ ρ.
  Proof.
    pose (A := @Build_HProp (nsat φ ρ) (ishprop_tsat _ _ φ ρ)).
    exact (fggn_positive A φ h ρ (theory_sound_friedman A φ p ρ) idmap).
  Qed.

  Theorem theory_consistent : tprv T fbot -> Empty.
  Proof.
    intro p. exact (theory_sound_friedman (Build_HProp Empty) fbot p fin0_nat).
  Qed.

  (** Theorem 25 for [T]: [T] derives [φ_{p,q}] at the numerals of the
      parameters exactly when [p = q] is solvable. *)
  Theorem h10_theory_iff {m n : nat} (p q : dpoly (m + n)) (v : Fin n -> nat)
    : dio_solvable p q v <-> tprv T (fsubst (dio_form p q) (nums v)).
  Proof.
    pose (ρ := fin0_nat).
    split.
    - intro s. exact (tprv_mono qprime T hQ (qprime_dio_tprv p q v s)).
    - intro t.
      pose proof (theory_sound_positive _
                    (fpositive_fsubst _ (nums v) (fpositive_fexs m (dio_matrix p q) tt)) t ρ)
        as s.
      pose proof (fst (nsat_fsubst _ (nums v) ρ) s) as s'.
      rewrite (teval_nums _ v ρ) in s'.
      pose proof (nsat_fexs m (dio_matrix p q) v s') as h. strip_truncations.
      destruct h as [w h]. exact (tr (w; fst (nsat_dio_matrix p q w v) h)).
  Qed.

  Theorem h10_reduction : reduction h10 (fun φ => tprv T φ) h10_form.
  Proof.
    intro x. exact (h10_theory_iff (fst x.2) (snd x.2) fin0_nat).
  Qed.

  (** Theorem 26, its step to [H10]: if [T]'s derivability is
      semi-decidable and [T] is complete, [H10] is decidable. *)
  Theorem complete_decides_h10
    (hsemi : {f : form pa_sig 0 -> nat -> Bool & semi_decider (fun φ => tprv T φ) f})
    (hc : fs_complete fneg (tprv T))
    : {d : h10_problem -> Bool & decider h10 d}.
  Proof.
    pose (I := isformalsystem_theory T theory_consistent hsemi).
    exact (_; decider_reduction h10 _ h10_form h10_reduction _
                 (complete_decidable fneg (tprv T) hc)).
  Qed.

End Reduction.

Example h10_reduction_robinson `{Funext}
  : reduction h10 (fun φ => tprv robinson φ) h10_form
  := h10_reduction robinson qprime_robinson friedmansound_robinson.
