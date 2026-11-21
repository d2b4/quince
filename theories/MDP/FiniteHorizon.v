(** The finite-horizon value. In a Markov decision process with discount
    [γ], a finite list of decision rules [ρ₀, ..., ρₙ₋₁], one for each
    step, applied to a distribution [p] of the initial state, earns at
    step [k] the expected one-step reward of [ρₖ] under the distribution
    reached by the first [k] rules, discounted by [γᵏ]. The value of the
    list is the sum of these [n] terms; it is the reward of the first
    rule plus [γ] times the value of the rest from the next
    distribution, which is the recursion backward induction runs on. For
    a stationary rule from a fixed state the values of the lists of
    length [n] are the partial sums of Mdp's long-term value, so with
    finitely many states and [0 ≤ γ < 1] they converge to it. Example:
    with one state and one action paid [r], two steps are worth
    [r + γ r].

    Re-proved from FormalML CertRL/finite_time ([kliesli_iter_left],
    [kliesli_iter_left_vector], [ff_left], [kliesli_iter_left_cons0],
    [expt_reward_gen], [ltv_fin], [ltv_fin_cons_term1],
    [expt_reward_cons4], [ltv_fin_cons], [ltv_fin_pure]; lines 194-290;
    Koundinya Vajjha, Avraham Shinnar, Barry Trager, Vasily Pestun,
    Nathan Fulton; IBM's FormalML project).
    Changes: the value of a list is defined by its recursion, upstream's
    [ltv_fin_cons], and upstream's definition, a sum over the positions
    of the list, is a theorem, stated for the prefixes of a sequence of
    rules so that no default rule is needed; the iterated distribution
    is a recursion on the list rather than [fold_left] from [ret]. Added
    (original): the stationary case equal to the partial sums of the
    long-term value, and their limit.

    Contents:
    1. The distribution after a list of rules
    2. The value of a list of rules
    3. The sum form
    4. The stationary case
    5. Examples

    Layer: MDP.

    Provenance: FormalML-MDP; module CertRL/finite_time (`kliesli_iter_left`,
    `kliesli_iter_left_vector`, `ff_left`, `kliesli_iter_left_cons0`,
    `expt_reward_gen`, `ltv_fin`, `ltv_fin_cons_term1`, `expt_reward_cons4`,
    `ltv_fin_cons`, `ltv_fin_pure`, lines 194-290 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 406 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Monoid
  RangeSum CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Pow.
From Quince.Analysis Require Import Sequences.
From Quince.MDP Require Import Pmf PmfExpectation Mdp.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section FiniteHorizon.

  Context {X : Type} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R).

  Local Notation step_reward := (step_reward t reward).

  (** * 1. The distribution after a list of rules *)

  Definition step `{ua : Univalence}
      (ρ : DecRule (A := A)) (p : Pmf X) : Pmf X := pmf_bind p (fun s => t s (ρ s)).

  Fixpoint kleisli_iter `{ua : Univalence} (Π : list DecRule) (p : Pmf X) : Pmf X :=
    match Π with
    | nil => p
    | ρ :: Π' => kleisli_iter Π' (step ρ p)
    end.

  Lemma kleisli_iter_cons `{ua : Univalence} (ρ : DecRule) (Π : list DecRule) (p : Pmf X)
    : kleisli_iter (ρ :: Π) p = kleisli_iter Π (step ρ p).
  Proof. reflexivity. Qed.

  (** The expected one-step reward of [σ] after the rules [Π]. *)
  Definition expt_reward_gen `{ua : Univalence} (p : Pmf X) (Π : list DecRule) (σ : DecRule) : R
    := pmf_expect (kleisli_iter Π p) (step_reward σ).

  (** * 2. The value of a list of rules *)

  Fixpoint ltv_fin `{ua : Univalence} (p : Pmf X) (Π : list DecRule) : R :=
    match Π with
    | nil => 0
    | ρ :: Π' => pmf_expect p (step_reward ρ) + γ * ltv_fin (step ρ p) Π'
    end.

  Theorem ltv_fin_cons `{ua : Univalence} (ρ : DecRule) (Π : list DecRule) (p : Pmf X)
    : ltv_fin p (ρ :: Π) = pmf_expect p (step_reward ρ) + γ * ltv_fin (step ρ p) Π.
  Proof. reflexivity. Qed.

  Corollary ltv_fin_ret `{ua : Univalence} (ρ : DecRule) (Π : list DecRule) (s : X)
    : ltv_fin (pmf_ret s) (ρ :: Π) = step_reward ρ s + γ * ltv_fin (t s (ρ s)) Π.
  Proof. rewrite ltv_fin_cons, pmf_expect_ret. unfold step. rewrite pmf_bind_ret_l. reflexivity. Qed.

  (** * 3. The sum form *)

  (** The first [n] rules of a sequence. *)
  Fixpoint prefix (u : nat -> DecRule (A := A)) (n : nat) : list (DecRule (A := A)) :=
    match n with
    | O => nil
    | S n' => u O :: prefix (fun k => u (S k)) n'
    end.

  Theorem ltv_fin_sum `{ua : Univalence} (u : nat -> DecRule) (n : nat) (p : Pmf X)
    : ltv_fin p (prefix u n)
      = sum_range (fun k => pow γ k * expt_reward_gen p (prefix u k) (u k)) n.
  Proof.
    revert u p. induction n as [| n IH]; intros u p; [reflexivity |].
    change (ltv_fin p (prefix u (S n)))
      with (pmf_expect p (step_reward (u O)) + γ * ltv_fin (step (u O) p) (prefix (fun k => u (S k)) n)).
    rewrite IH. unfold sum_range. rewrite fold_range_shift, pow_0.
    refine (ap011 plus (Rmult_1_l _)^
              (sum_range_mult_l γ _ n @ fold_range_ext _ _ _ _ _ (fun k _ => _))).
    rewrite pow_S. unfold expt_reward_gen. cbn [prefix kleisli_iter]. cring_paths.
  Qed.

  (** * 4. The stationary case *)

  Lemma kleisli_iter_stationary `{ua : Univalence} (σ : DecRule) (k : nat) (p : Pmf X)
    : kleisli_iter (prefix (fun _ => σ) k) p = pmf_bind p (stoch_iter t σ k).
  Proof.
    revert p. induction k as [| k IH]; intros p.
    - exact (pmf_bind_ret_r p)^.
    - refine (IH (step σ p) @ _). exact (pmf_bind_assoc _ _ _).
  Qed.

  Theorem ltv_fin_stationary `{ua : Univalence} (σ : DecRule) (init : X) (n : nat)
    : ltv_fin (pmf_ret init) (prefix (fun _ => σ) n)
      = sum_range (fun k => pow γ k * expt_reward t reward σ init k) n.
  Proof.
    rewrite ltv_fin_sum. apply fold_range_ext. intros k _.
    unfold expt_reward_gen. rewrite kleisli_iter_stationary, pmf_bind_ret_l. reflexivity.
  Qed.

  Theorem ltv_fin_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      `{Finite X} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : DecRule) (init : X)
    : Un_cv (fun n => ltv_fin (pmf_ret init) (prefix (fun _ => σ) n))
        (ltv t reward σ γ hγ0 hγ1 init).
  Proof.
    apply Un_cv_unshift_S.
    refine (Un_cv_ext _ _ _ _ (ltv_spec t reward σ γ hγ0 hγ1 init)).
    intros n. exact (ltv_fin_stationary σ init (S n))^.
  Qed.

End FiniteHorizon.

(** * 5. Examples *)

Example prefix_constant {X : Type} {A : X -> Type} (σ : DecRule (A := A))
  : prefix (fun _ => σ) 2 = σ :: σ :: nil.
Proof. reflexivity. Qed.

Example kleisli_iter_one `{ua : Univalence} {X : Type} {A : X -> Type} (t : forall s, A s -> Pmf X)
  (ρ : DecRule (A := A)) (p : Pmf X)
  : kleisli_iter t (ρ :: nil) p = pmf_bind p (fun s => t s (ρ s)).
Proof. reflexivity. Qed.

Example expt_reward_gen_nil `{ua : Univalence}
    {X : Type} {A : X -> Type} (t : forall s, A s -> Pmf X)
  (reward : forall s, A s -> X -> R) (σ : DecRule (A := A)) (s : X)
  : expt_reward_gen t reward (pmf_ret s) nil σ = step_reward t reward σ s.
Proof. exact (pmf_expect_ret _ _). Qed.

(** One state, one action paid [r]: two steps are worth [r + γ r]. *)
Example ltv_fin_two `{ua : Univalence} (r γ : R)
  : ltv_fin (A := fun _ : Unit => Unit) (fun _ _ => pmf_ret tt) (fun _ _ _ => r) γ
      (pmf_ret tt) ((fun _ => tt) :: (fun _ => tt) :: nil)
    = r + γ * r.
Proof.
  rewrite ltv_fin_ret, ltv_fin_ret. unfold step_reward. rewrite !pmf_expect_ret.
  cbn [ltv_fin]. cring_paths.
Qed.
