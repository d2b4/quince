(** Markov decision processes with finitely supported transitions, and
    the discounted long-term value of a stationary policy. The states
    are a type [X], the actions available at [s] a type [A s], the
    transition [t s a] a mass function on the next state, and
    [reward s a s'] the reward for moving from [s] to [s'] under [a]. A
    decision rule picks an action at every state; followed at every
    step it is a stationary policy. Its [n]-step distribution from
    [init] takes one step and then [n - 1] more, and equals the
    [n - 1]-step distribution followed by one step. The expected reward
    at step [n] is the expected one-step reward under the [n]-step
    distribution; it is bounded by any bound on the one-step reward.
    On a finite state space with discount [0 ≤ γ < 1], the discounted
    series [Σ γⁿ (expected reward at step n)] converges absolutely by
    comparison with a geometric series; its sum is the long-term value
    [ltv], which satisfies the one-step recursion
    [ltv s = (expected one-step reward at s) + γ E[ltv]] under the
    transition from [s]. Example: one state paid [r] at every step has
    long-term value [r / (1 - γ)].

    Re-proved from FormalML CertRL/mdp ([MDP], [dec_rule],
    [bind_stoch_iter], [bind_stoch_iter_1], [step_expt_reward],
    [expt_reward], [expt_reward0_eq_reward], [expt_reward_succ],
    [expt_reward_le_max_Rabs], [ltv_part], [sum_mult_geom],
    [ex_series_ltv], [ltv], [Pmf_bind_comm_stoch_bind], [ltv_corec];
    lines 44-220 and 1087-1209; Koundinya Vajjha, Avraham Shinnar,
    Barry Trager, Vasily Pestun, Nathan Fulton; IBM's FormalML
    project).
    Changes: no record for an MDP: the states, actions, transition and
    reward are section variables, and only the value needs the states
    finite (FiniteTypes' [Finite]); the [n]-step distribution recurses
    on the first step, so its expected reward unfolds by one bind, with
    upstream's iteration recovered as [stoch_iter_succ_r]; the reward
    bound is Analysis/FiniteMax's maximum of the one-step reward rather
    than a bound over all decision rules; the value is the sum named by
    [sum_cv_compare], not Coquelicot's [Series].

    Contents:
    1. Decision rules and the n-step distribution
    2. Expected rewards
    3. The discounted long-term value
    4. Examples

    Layer: MDP.

    Provenance: FormalML-MDP; module CertRL/mdp (`MDP`, `dec_rule`,
    `bind_stoch_iter`, `bind_stoch_iter_1`, `step_expt_reward`, `expt_reward`,
    `expt_reward0_eq_reward`, `expt_reward_succ`, `expt_reward_le_max_Rabs`,
    `sum_mult_geom`, `ex_series_ltv`, `ltv`, `Pmf_bind_comm_stoch_bind`,
    `ltv_corec`, lines 1-220 and 1087-1209 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 1737 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Inequalities Abs AbsTriangle Pow
  Sum.
From Quince.Analysis Require Import Sequences Series AbsoluteSeries
  GeometricSeries FiniteMax.
From Quince.MDP Require Import Pmf PmfFunctor PmfExpectation PmfSeries.
Local Open Scope hierarchy_scope.

Section MDP.

  Context {X : Type} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R).

  (** * 1. Decision rules and the n-step distribution *)

  Definition DecRule : Type := forall s, A s.

  Context (σ : DecRule).

  Fixpoint stoch_iter `{ua : Univalence} (n : nat) (init : X) : Pmf X :=
    match n with
    | O => pmf_ret init
    | S n => pmf_bind (t init (σ init)) (stoch_iter n)
    end.

  Lemma stoch_iter_1 `{ua : Univalence} (init : X) : stoch_iter 1 init = t init (σ init).
  Proof. exact (pmf_bind_ret_r _). Qed.

  (** The [n + 1]-step distribution is the [n]-step one followed by one
      step: upstream's definition. *)
  Lemma stoch_iter_succ_r `{ua : Univalence} (n : nat) (init : X)
    : stoch_iter (S n) init = pmf_bind (stoch_iter n init) (fun s => t s (σ s)).
  Proof.
    revert init. induction n as [| n IH]; intros init.
    - exact (stoch_iter_1 init @ (pmf_bind_ret_l _ _)^).
    - change (pmf_bind (t init (σ init)) (stoch_iter (S n))
              = pmf_bind (pmf_bind (t init (σ init)) (stoch_iter n)) (fun s => t s (σ s))).
      refine (pmf_bind_ext _ _ _ IH @ _).
      exact (pmf_bind_assoc _ _ _)^.
  Qed.

  (** * 2. Expected rewards *)

  Definition step_reward (s : X) : R := pmf_expect (t s (σ s)) (reward s (σ s)).

  Definition expt_reward `{ua : Univalence}
      (init : X) (n : nat) : R := pmf_expect (stoch_iter n init) step_reward.

  Lemma expt_reward_0 `{ua : Univalence} (init : X) : expt_reward init 0 = step_reward init.
  Proof. exact (pmf_expect_ret _ _). Qed.

  Lemma expt_reward_succ `{ua : Univalence} (init : X) (n : nat)
    : expt_reward init (S n) = pmf_expect (t init (σ init)) (fun s => expt_reward s n).
  Proof. exact (pmf_expect_bind _ _ _). Qed.

  Lemma expt_reward_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (D : R) (h : forall s, Rabs (step_reward s) ≤ D) (init : X) (n : nat)
    : Rabs (expt_reward init n) ≤ D.
  Proof. exact (pmf_expect_abs_bound _ D _ h). Qed.

  (** * 3. The discounted long-term value *)

  Section Value.

    Context `{Finite X} (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

    Definition reward_bound `{lem : ExcludedMiddle} `{ua : Univalence}
        : R := fmax (fun s => Rabs (step_reward s)).

    Lemma expt_reward_le_bound `{lem : ExcludedMiddle} `{ua : Univalence}
        (init : X) (n : nat) : Rabs (expt_reward init n) ≤ reward_bound.
    Proof. exact (expt_reward_bound _ (fmax_ge (fun s => Rabs (step_reward s))) init n). Qed.

    Lemma ltv_term_bound `{lem : ExcludedMiddle} `{ua : Univalence} (init : X) (n : nat)
      : Rabs (pow γ n * expt_reward init n) ≤ reward_bound * pow γ n.
    Proof.
      pose proof (pow_le γ n hγ0) as hp.
      rewrite Rabs_mult, (Rabs_pos_eq _ hp), (Rmult_comm reward_bound).
      exact (Rmult_le_compat_l _ _ _ hp (expt_reward_le_bound init n)).
    Qed.

    Lemma geometric_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      : infinite_sum (fun n => reward_bound * pow γ n) (reward_bound * / (1 - γ)).
    Proof.
      refine (infinite_sum_scal reward_bound _ _ (GP_infinite γ _)).
      rewrite (Rabs_pos_eq _ hγ0). exact hγ1.
    Qed.

    Definition ltv_sum `{lem : ExcludedMiddle} `{ua : Univalence} (init : X)
      : {v : R & infinite_sum (fun n => pow γ n * expt_reward init n) v}
      := sum_cv_compare _ _ (ltv_term_bound init) _ geometric_bound.

    Definition ltv `{lem : ExcludedMiddle} `{ua : Univalence} (init : X) : R := (ltv_sum init).1.

    Lemma ltv_spec `{lem : ExcludedMiddle} `{ua : Univalence}
        (init : X) : infinite_sum (fun n => pow γ n * expt_reward init n) (ltv init).
    Proof. exact (ltv_sum init).2. Qed.

    Lemma ltv_unique `{lem : ExcludedMiddle} `{ua : Univalence} (init : X) (v : R)
      (h : infinite_sum (fun n => pow γ n * expt_reward init n) v)
      : ltv init = v.
    Proof. exact (infinite_sum_unique _ _ _ (ltv_spec init) h). Qed.

    Theorem ltv_corec `{lem : ExcludedMiddle} `{ua : Univalence} (init : X)
      : ltv init = step_reward init + γ * pmf_expect (t init (σ init)) ltv.
    Proof.
      pose proof (infinite_sum_tail _ _ (ltv_spec init) 1) as tail1.
      assert (tail : infinite_sum (fun n => pow γ (S n) * expt_reward init (S n))
                       (ltv init - RangeSum.sum_range (fun n => pow γ n * expt_reward init n) 1)).
      { refine (Un_cv_ext _ _ _ _ tail1). intros N. apply sum_eq. intros n _. cbn beta.
        rewrite nat_add_1. reflexivity. }
      assert (shifted : infinite_sum (fun n => pow γ (S n) * expt_reward init (S n))
                          (γ * pmf_expect (t init (σ init)) ltv)).
      { refine (Un_cv_ext _ _ _ _ (infinite_sum_scal γ _ _
                  (pmf_expect_series (t init (σ init)) (fun n s => pow γ n * expt_reward s n)
                     ltv ltv_spec))).
        intros N. apply sum_eq. intros n _. cbn beta.
        rewrite expt_reward_succ, pmf_expect_scal, pow_S. cring_paths. }
      pose proof (infinite_sum_unique _ _ _ tail shifted) as e.
      change (ltv init - (0 + pow γ 0 * expt_reward init 0) = γ * pmf_expect (t init (σ init)) ltv) in e.
      rewrite pow_0, expt_reward_0 in e.
      refine (_ @ ap (fun w => step_reward init + w) e). cring_paths.
    Qed.

  End Value.

End MDP.

(** * 4. Examples *)

Example expt_reward_example `{ua : Univalence}
    {X : Type} {A : X -> Type} (t : forall s, A s -> Pmf X)
  (reward : forall s, A s -> X -> R) (σ : DecRule) (init : X)
  : expt_reward t reward σ init 1
    = pmf_expect (t init (σ init)) (step_reward t reward σ).
Proof. exact (ap (fun p => pmf_expect p _) (stoch_iter_1 t σ init)). Qed.

(** One state, one action, reward [r] at every step: the long-term value
    is [r / (1 - γ)]. *)
Example ltv_constant `{lem : ExcludedMiddle} `{ua : Univalence}
    (r γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
  : ltv (A := fun _ : Unit => Unit) (fun _ _ => pmf_ret tt) (fun _ _ _ => r) (fun _ => tt)
      γ hγ0 hγ1 tt * (1 - γ) = r.
Proof.
  pose proof (ltv_corec (A := fun _ : Unit => Unit) (fun _ _ => pmf_ret tt) (fun _ _ _ => r)
                (fun _ => tt) γ hγ0 hγ1 tt) as e.
  rewrite pmf_expect_ret in e. unfold step_reward in e. rewrite pmf_expect_ret in e.
  set (v := ltv _ _ _ _ _ _ _) in *.
  clearbody v. pose proof (ap (fun w => w - γ * v) e) as q. cbn beta in q.
  refine (_ @ q @ _); cring_paths.
Qed.
