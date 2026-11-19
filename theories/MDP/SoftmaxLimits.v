(** The limits of the values along exact softmax policy gradient. Take
    rewards in [[0, 1]], start weights [μ ≥ 0] summing to 1, and the
    iterates [θ_k] of SoftmaxRate from any [θ_1], at any step
    [0 < η ≤ (1 - γ)³ / 4], SoftmaxStep's. By SoftmaxImprove the value [V_k(x)] at every
    state and every Q-value [Q_k(x, a)] increase with [k], and they are
    at most [1/(1 - γ)], so they converge, to [V_∞(x)] and
    [Q_∞(x, a)], and stay below their limits. So the advantage
    [A_k(x, a) = Q_k(x, a) - V_k(x)] tends to
    [A_∞(x, a) = Q_∞(x, a) - V_∞(x)], and when [A_∞(x, a)] is not 0 the
    advantage eventually has its sign, beyond half its limit. This is
    stated pair by pair, where Agarwal et al. take one time for all
    pairs and the least nonzero [|A_∞|]; on finitely many listed pairs
    the largest of the times serves. Examples: the start's value is at
    most the limit; the limit advantage of a pair is the difference of
    the limits.

    Original, following Agarwal, Kakade, Lee and Mahajan, "On the theory
    of policy gradient methods: optimality, approximation, and
    distribution shift", arXiv 1908.00261v5, lemmas C.3 (page 61) and
    C.4 (page 62); nothing copied.

    Contents:
    1. The values and the Q-values increase
    2. Their limits
    3. The advantages keep the sign of their limits
    4. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder MonotoneConvergence.
From Quince.MDP Require Import Pmf StochasticPolicy SoftmaxPolicy
  SoftmaxDirection SoftmaxStep SoftmaxRate SoftmaxImprove.
Local Open Scope hierarchy_scope.

Section Limits.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (hr0 : forall s a y, 0 ≤ reward s a y)
    (hr1 : forall s a y, reward s a y ≤ 1) (acts : forall s, list (A s))
    (ne : forall s, acts s <> nil) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R)
    (hμ0 : forall s, 0 ≤ μ s) (η : R) (hη0 : 0 < η) (θ1 : forall s, A s -> R).

  Local Notation th k := (softmax_iter_at t reward acts ne γ hγ0 hγ1 μ η θ1 k).
  Local Notation V k := (pol_value t reward acts (softmax acts ne (th k)) γ hγ0 hγ1).
  Local Notation Q k := (pol_q t reward acts (softmax acts ne (th k)) γ hγ0 hγ1).

  (** * 1. The values and the Q-values increase *)

  Lemma iter_value_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (k : nat) (x : X) : V k x ≤ V (S k) x.
  Proof.
    destruct (step_admissible γ hγ0 hγ1 η hη0 hη1) as [h0 h1].
    exact (softmax_improve_value t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 _ h0 h1 (th k) hμ1 x).
  Qed.

  Lemma iter_q_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (k : nat) (x : X) (a : A x) : Q k x a ≤ Q (S k) x a.
  Proof.
    destruct (step_admissible γ hγ0 hγ1 η hη0 hη1) as [h0 h1].
    exact (softmax_improve_q t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 _ h0 h1 (th k) hμ1 x a).
  Qed.

  (** An increasing sequence below [c] converges. *)
  Local Definition growing_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : nat -> R) (g : forall k, u k ≤ u (S k)) (c : R)
    (hc : forall k, u k ≤ c) : {l : R & Un_cv u l}.
  Proof.
    refine (growing_cv u g (tr (c; _))). intros y hy. strip_truncations.
    destruct hy as [k e]. rewrite e. exact (hc k).
  Defined. (* data: its value is computed with *)

  (** * 2. Their limits *)

  Definition value_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (x : X) : R
    := (growing_lim (fun k => V k x) (fun k => (iter_value_step hμ1 hη1) k x) (/ (1 - γ))
          (fun k => snd (pol_value_bounds t reward hr0 hr1 acts γ hγ0 hγ1 _ x))).1.

  Definition q_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (x : X) (a : A x) : R
    := (growing_lim (fun k => Q k x a) (fun k => (iter_q_step hμ1 hη1) k x a) (/ (1 - γ))
          (fun k => snd (pol_q_bounds t reward hr0 hr1 acts γ hγ0 hγ1 _ x a))).1.

  Definition adv_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (x : X) (a : A x) : R := q_lim hμ1 hη1 x a - (value_lim hμ1 hη1) x.

  Lemma value_lim_spec `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (x : X) : Un_cv (fun k => V k x) (value_lim hμ1 hη1 x).
  Proof. exact (growing_lim _ _ _ _).2. Qed.

  Lemma q_lim_spec `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (x : X) (a : A x) : Un_cv (fun k => Q k x a) (q_lim hμ1 hη1 x a).
  Proof. exact (growing_lim _ _ _ _).2. Qed.

  (** An increasing sequence stays below its limit. *)
  Local Lemma growing_le_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : nat -> R) (l : R) (g : forall k, u k ≤ u (S k))
    (c : Un_cv u l) (k : nat) : u k ≤ l.
  Proof.
    refine (Un_cv_ge_const _ l (u k) (Un_cv_shift u l k c) _). intros n.
    exact (Un_growing_le u g k (n + k) (leq_add_l k n)).
  Qed.

  Lemma value_le_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (k : nat) (x : X) : V k x ≤ (value_lim hμ1 hη1) x.
  Proof. exact (growing_le_lim _ _ (fun k => (iter_value_step hμ1 hη1) k x) (value_lim_spec hμ1 hη1 x) k). Qed.

  Lemma q_le_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (k : nat) (x : X) (a : A x) : Q k x a ≤ (q_lim hμ1 hη1) x a.
  Proof. exact (growing_le_lim _ _ (fun k => (iter_q_step hμ1 hη1) k x a) (q_lim_spec hμ1 hη1 x a) k). Qed.

  (** * 3. The advantages keep the sign of their limits *)

  Lemma adv_lim_spec `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (x : X) (a : A x) : Un_cv (fun k => Q k x a - V k x) (adv_lim hμ1 hη1 x a).
  Proof. exact (CV_minus _ _ _ _ (q_lim_spec hμ1 hη1 x a) (value_lim_spec hμ1 hη1 x)). Qed.

  (** A positive limit advantage: eventually the advantage exceeds half of it. *)
  Theorem adv_eventually_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (x : X) (a : A x) (h : 0 < (adv_lim hμ1 hη1) x a)
    : merely {T : nat & forall k, (T <= k)%nat -> (adv_lim hμ1 hη1) x a / 2 < Q k x a - V k x}.
  Proof.
    refine (Trunc_functor (-1) _ (adv_lim_spec hμ1 hη1 x a _ (Rhalf_pos _ h))). intros [T hT].
    exists T. intros k hk. pose proof (fst (Rdist_lt_bounds _ _ _ (hT k hk))) as b.
    assert (e : adv_lim hμ1 hη1 x a - (adv_lim hμ1 hη1) x a / 2 = (adv_lim hμ1 hη1) x a / 2).
    { cfield_paths. repeat split; positivity. }
    rewrite e in b. exact b.
  Qed.

  (** A negative limit advantage: eventually the advantage is below half of it. *)
  Theorem adv_eventually_neg `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (x : X) (a : A x) (h : adv_lim hμ1 hη1 x a < 0)
    : merely {T : nat & forall k, (T <= k)%nat -> Q k x a - V k x < (adv_lim hμ1 hη1) x a / 2}.
  Proof.
    assert (h' : 0 < - (adv_lim hμ1 hη1) x a) by linarith.
    refine (Trunc_functor (-1) _ (adv_lim_spec hμ1 hη1 x a _ (Rhalf_pos _ h'))). intros [T hT].
    exists T. intros k hk. pose proof (snd (Rdist_lt_bounds _ _ _ (hT k hk))) as b.
    assert (e : adv_lim hμ1 hη1 x a + - (adv_lim hμ1 hη1) x a / 2 = (adv_lim hμ1 hη1) x a / 2).
    { cfield_paths. repeat split; positivity. }
    rewrite e in b. exact b.
  Qed.

  (** * 4. Examples *)

  Example value_start_le_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (x : X)
    : pol_value t reward acts (softmax acts ne θ1) γ hγ0 hγ1 x ≤ (value_lim hμ1 hη1) x.
  Proof. exact (value_le_lim hμ1 hη1 0 x). Qed.

  Example adv_lim_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (x : X) (a : A x) : adv_lim hμ1 hη1 x a = (q_lim hμ1 hη1) x a - (value_lim hμ1 hη1) x.
  Proof. reflexivity. Qed.

End Limits.
