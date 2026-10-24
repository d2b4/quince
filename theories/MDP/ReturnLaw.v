(** The law of the discounted [n]-step return of a decision rule [σ],
    as a mass function on [R]: one transition step, then the map
    [g ↦ r + γ g] over the law from the next state. Its mean is the
    [n]-th partial sum of the series that defines the long-term value,
    and its variance obeys the finite-horizon recursion
    [Var_{n+1}(s) = σ_{m_n}(s) + γ² E_y Var_n(y)], from the law of total
    variance, where [σ_W] is the variance of the backup target with [W]
    in place of the value.

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1, section 4.1: [Σ^π] is defined as the
    variance of the discounted return (pp. 7–8). Differences: the
    return is truncated at [n] steps, since Quince has no law of the
    infinite return; the variances live on states, not state-action
    pairs. The recursion is docs/hints/15-mdp.md's step 9.

    Contents:
    1. The law of the n-step return
    2. Examples

    Layer: MDP.
    Dependencies: Mdp, Pmf, PmfFunctor, PmfExpectation, PmfSeries,
    PmfVariance; Reals Axioms, Derived, Ring, Pow; Hierarchy
    Operations, Notations, RangeSum; HoTT Basics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Pow.
From Quince.MDP Require Import Pmf PmfFunctor PmfExpectation PmfSeries PmfVariance Mdp.

Local Open Scope hierarchy_scope.

(** * 1. The law of the n-step return *)

Section ReturnLaw.

  Context {X : Type} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (σ : DecRule (A := A)).

  (** The law of [Σ_{k<n} γ^k r_k] from [s]. *)
  Fixpoint return_pmf (n : nat) (s : X) : Pmf R
    := match n with
       | O => pmf_ret 0
       | S n => pmf_bind (t s (σ s))
                  (fun y => pmf_map (fun g => reward s (σ s) y + γ * g) (return_pmf n y))
       end.

  Definition return_mean (n : nat) (s : X) : R := pmf_expect (return_pmf n s) idmap.

  Definition return_var (n : nat) (s : X) : R := pmf_variance (return_pmf n s) idmap.

  (** The variance of the backup target with [W] for the value. *)
  Definition step_var_of (W : X -> R) (s : X) : R
    := pmf_variance (t s (σ s)) (fun y => reward s (σ s) y + γ * W y).

  Lemma return_mean_0 (s : X) : return_mean 0 s = 0.
  Proof. unfold return_mean. cbn [return_pmf]. rewrite pmf_expect_ret. reflexivity. Qed.

  Lemma return_var_0 (s : X) : return_var 0 s = 0.
  Proof. exact (pmf_variance_ret _ _). Qed.

  Lemma return_mean_step (n : nat) (s y : X)
    : pmf_expect (pmf_map (fun g => reward s (σ s) y + γ * g) (return_pmf n y)) idmap
      = reward s (σ s) y + γ * return_mean n y.
  Proof.
    rewrite pmf_expect_map, pmf_expect_plus, pmf_expect_const, pmf_expect_scal. reflexivity.
  Qed.

  Lemma return_mean_succ (n : nat) (s : X)
    : return_mean (S n) s
      = pmf_expect (t s (σ s)) (fun y => reward s (σ s) y + γ * return_mean n y).
  Proof.
    unfold return_mean at 1. cbn [return_pmf]. rewrite pmf_expect_bind.
    apply pmf_expect_ext. intro y. exact (return_mean_step n s y).
  Qed.

  (** The finite-horizon recursion, from the law of total variance. *)
  Theorem return_var_succ (n : nat) (s : X)
    : return_var (S n) s
      = step_var_of (return_mean n) s + γ * γ * pmf_expect (t s (σ s)) (return_var n).
  Proof.
    unfold return_var at 1. cbn [return_pmf]. rewrite pmf_variance_bind.
    rewrite (pmf_expect_ext _ _ (fun y => γ * γ * return_var n y)).
    2:{ intro y. rewrite pmf_variance_map.
        rewrite (pmf_variance_ext _ (fun g => reward s (σ s) y + γ * g)
                   (fun g => γ * g + reward s (σ s) y) (fun g => ltac:(ring_paths))).
        rewrite pmf_variance_shift, pmf_variance_scal. reflexivity. }
    rewrite pmf_expect_scal, (pmf_variance_ext _ _ _ (return_mean_step n s)).
    exact (Rplus_comm _ _).
  Qed.

End ReturnLaw.

Lemma sum_range_scal_l (c : R) (f : nat -> R) (n : nat)
  : sum_range (fun k => c * f k) n = c * sum_range f n.
Proof.
  induction n as [| n IH]; [cbn; ring_paths |].
  unfold sum_range in *. rewrite !fold_range_succ, IH. ring_paths.
Qed.

Lemma sum_range_succ_l (f : nat -> R) (n : nat)
  : sum_range f (S n) = f 0%nat + sum_range (fun k => f (S k)) n.
Proof.
  induction n as [| n IH]; [cbn; ring_paths |].
  unfold sum_range in *. rewrite fold_range_succ, IH, fold_range_succ. ring_paths.
Qed.

(** The mean of the [n]-step return is the [n]-th partial sum of the
    series that defines [ltv]. *)
Lemma return_mean_sum {X : Type} {A : X -> Type} (t : forall s, A s -> Pmf X)
  (reward : forall s, A s -> X -> R) (γ : R) (σ : DecRule (A := A)) (n : nat) (s : X)
  : return_mean t reward γ σ n s = sum_range (fun k => pow γ k * expt_reward t reward σ s k) n.
Proof.
  revert s; induction n as [| n IH]; intro s.
  - rewrite return_mean_0. reflexivity.
  - rewrite return_mean_succ,
      (pmf_expect_ext _ _ _ (fun y => ap (fun v => reward s (σ s) y + γ * v) (IH y))).
    rewrite pmf_expect_plus, pmf_expect_scal, pmf_expect_sum_range, sum_range_succ_l.
    rewrite <- sum_range_scal_l, expt_reward_0, pow_0.
    refine (ap011 plus _ _).
    + unfold step_reward. ring_paths.
    + unfold sum_range. apply fold_range_ext. intros k _.
      rewrite pmf_expect_scal, <- expt_reward_succ, pow_S. ring_paths.
Qed.

(** * 2. Examples *)

Example return_pmf_0 {X : Type} {A : X -> Type} (t : forall s, A s -> Pmf X)
  (reward : forall s, A s -> X -> R) (γ : R) (σ : DecRule (A := A)) (s : X)
  : return_pmf t reward γ σ 0 s = pmf_ret 0
  := idpath.

Example return_mean_0_compute {X : Type} {A : X -> Type} (t : forall s, A s -> Pmf X)
  (reward : forall s, A s -> X -> R) (γ : R) (σ : DecRule (A := A)) (s : X)
  : return_mean t reward γ σ 0 s = 0 * 1 + 0
  := idpath.

Example return_var_0_compute {X : Type} {A : X -> Type} (t : forall s, A s -> Pmf X)
  (reward : forall s, A s -> X -> R) (γ : R) (σ : DecRule (A := A)) (s : X)
  : return_var t reward γ σ 0 s = (0 - (0 * 1 + 0)) * (0 - (0 * 1 + 0)) * 1 + 0
  := idpath.

(** With a deterministic transition the one-step variance computes to
    the variance under return. *)
Example step_var_of_ret_compute (reward : nat -> Unit -> nat -> R) (γ : R) (W : nat -> R)
  (s : nat)
  : step_var_of (fun s _ => pmf_ret s) reward γ (fun _ => tt) W s
    = (reward s tt s + γ * W s - ((reward s tt s + γ * W s) * 1 + 0))
      * (reward s tt s + γ * W s - ((reward s tt s + γ * W s) * 1 + 0)) * 1 + 0
  := idpath.
