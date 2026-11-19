(** The scores along exact softmax policy gradient. In the setting of
    SoftmaxVanish, the iterates are [θ_{k+1}(x, a) = θ_k(x, a) + η
    g_k(x, a)] with [g_k(x, a) = d_k(x) π_k(a | x) A_k(x, a)]. The
    advantages at a state average to 0 under the policy, so the
    gradient at a state sums to 0 over its listed actions and the
    summed score [Σ_a θ_k(x, a)] never changes. Where [μ(x) > 0], the
    visits [d_k(x)] and the weights are positive, so once the advantage
    has the sign of its limit [A_∞(x, a)] the score moves strictly with
    it: an action with positive limit advantage has a score eventually
    increasing, so bounded below, and one with negative limit advantage
    a score eventually decreasing, so bounded above. Examples: the
    summed score of the first iterate is that of the start; a softmax
    weight is positive.

    Original, following Agarwal, Kakade, Lee and Mahajan, "On the theory
    of policy gradient methods: optimality, approximation, and
    distribution shift", arXiv 1908.00261v5, lemma C.6 (page 63), and
    the sum of the gradient in the proof of lemma C.7 (page 64);
    nothing copied.

    Contents:
    1. One step, and the positive weights
    2. The gradient sums to 0, so the summed score is constant
    3. The scores move with the sign of the limit advantage
    4. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes ListSum ListSumMap
  FiniteSum.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences MonotoneConvergence Exp.
From Quince.MDP Require Import Pmf StochasticPolicy SoftmaxPolicy
  SoftmaxGradient SoftmaxStep SoftmaxRate SoftmaxLimits.
Local Open Scope hierarchy_scope.

(** Sign facts of products, which [linarith] does not prove. *)
Lemma mult_pos_neg' `{lem : ExcludedMiddle} `{ua : Univalence}
    (u q : R) (hu : 0 < u) (hq : q < 0) : u * q < 0.
Proof.
  pose proof (Rmult_lt_0_compat _ _ hu (Ropp_lt_0 _ hq)) as b.
  assert (e : u * - q = - (u * q)) by cring_paths. rewrite e in b. linarith.
Qed.

Lemma mult_pos_neg `{lem : ExcludedMiddle} `{ua : Univalence}
    (u v q : R) (hu : 0 < u) (hv : 0 < v) (hq : q < 0) : u * (v * q) < 0.
Proof. exact (mult_pos_neg' _ _ hu (mult_pos_neg' _ _ hv hq)). Qed.

Section Scores.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (hr0 : forall s a y, 0 ≤ reward s a y)
    (hr1 : forall s a y, reward s a y ≤ 1) (acts : forall s, list (A s))
    (ne : forall s, acts s <> nil) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R)
    (hμ0 : forall s, 0 ≤ μ s) (η : R) (hη0 : 0 < η) (θ1 : forall s, A s -> R).

  Local Notation th k := (softmax_iter_at t reward acts ne γ hγ0 hγ1 μ η θ1 k).
  Local Notation V k := (pol_value t reward acts (softmax acts ne (th k)) γ hγ0 hγ1).
  Local Notation Q k := (pol_q t reward acts (softmax acts ne (th k)) γ hγ0 hγ1).
  Local Notation p k := (softmax_weight acts (th k)).
  Local Notation g k := (softmax_grad t reward acts ne γ hγ0 hγ1 μ (th k)).
  Local Notation d k := (softmax_visits t acts ne γ hγ0 hγ1 μ (th k)).
  Local Notation Al hμ1 hη1 := (adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1).

  (** * 1. One step, and the positive weights *)

  Lemma iter_succ `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (x : X) (a : A x) : th (S k) x a = th k x a + η * g k x a.
  Proof. reflexivity. Qed.

  Lemma weight_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (x : X) (a : A x) : 0 < p k x a.
  Proof.
    exact (Rmult_lt_0_compat _ _ (exp_pos _) (Rinv_pos _ (softmax_Z_pos acts ne (th k) x))).
  Qed.

  (** * 2. The gradient sums to 0, so the summed score is constant *)

  Theorem grad_sum_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (x : X) : list_sum (list_map (g k x) (acts x)) = 0.
  Proof.
    unfold softmax_grad.
    rewrite (list_sum_map_mult_l (d k x) (fun a => p k x a * (Q k x a - V k x)) (acts x)).
    assert (e : list_sum (list_map (fun a => p k x a * (Q k x a - V k x)) (acts x)) = 0).
    { transitivity (list_sum (list_map (fun a => p k x a * Q k x a) (acts x))
                    - V k x * list_sum (list_map (p k x) (acts x))).
      - rewrite <- list_sum_map_mult_l, <- list_sum_map_minus.
        apply list_sum_map_ext. intros a _. cring_paths.
      - rewrite (softmax_sum acts ne (th k) x).
        rewrite <- (pol_value_bellman t reward acts (softmax acts ne (th k)) γ hγ0 hγ1 x).
        cring_paths. }
    rewrite e. cring_paths.
  Qed.

  Theorem score_sum_const `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (x : X)
    : list_sum (list_map (th k x) (acts x)) = list_sum (list_map (θ1 x) (acts x)).
  Proof.
    induction k as [| k IH]; [reflexivity |].
    transitivity (list_sum (list_map (th k x) (acts x))
                  + η * list_sum (list_map (g k x) (acts x))).
    - rewrite <- list_sum_map_mult_l, <- list_sum_map_plus. reflexivity.
    - rewrite grad_sum_zero, IH. cring_paths.
  Qed.

  (** * 3. The scores move with the sign of the limit advantage *)

  Context (x : X) (hμ : 0 < μ x) (a : A x).

  Lemma grad_sign `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat)
    : ((0 < Q k x a - V k x) -> 0 < g k x a) * ((Q k x a - V k x < 0) -> g k x a < 0).
  Proof.
    pose proof (Rlt_le_trans _ _ _ hμ (visits_ge_start t acts ne γ hγ0 hγ1 μ (th k) hμ0
                                         x)) as hd.
    pose proof (weight_pos k x a) as hp. unfold softmax_grad. split; intros h.
    - exact (Rmult_lt_0_compat _ _ hd (Rmult_lt_0_compat _ _ hp h)).
    - exact (mult_pos_neg _ _ _ hd hp h).
  Qed.

  Lemma eta_pos : 0 < η.
  Proof. exact hη0. Qed.

  Theorem score_up `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (h : 0 < (Al hμ1 hη1) x a)
    : merely {T : nat & forall k, (T <= k)%nat -> th k x a < th (S k) x a}.
  Proof.
    refine (Trunc_functor (-1) _ (adv_eventually_pos t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0
                                    η hη0 θ1 hμ1 hη1 x a h)).
    intros [T hT]. exists T. intros k hk.
    pose proof (fst (grad_sign k) (Rlt_trans _ _ _ (Rhalf_pos _ h) (hT k hk))) as b.
    rewrite iter_succ. pose proof (Rmult_lt_0_compat _ _ eta_pos b). linarith.
  Qed.

  Theorem score_down `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (h : (Al hμ1 hη1) x a < 0)
    : merely {T : nat & forall k, (T <= k)%nat -> th (S k) x a < th k x a}.
  Proof.
    refine (Trunc_functor (-1) _ (adv_eventually_neg t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0
                                    η hη0 θ1 hμ1 hη1 x a h)).
    intros [T hT]. exists T. intros k hk.
    pose proof (hT k hk) as hk'.
    pose proof (snd (grad_sign k) ltac:(linarith)) as b.
    rewrite iter_succ. pose proof (mult_pos_neg' _ _ eta_pos b). linarith.
  Qed.

  (** Increasing from [T] on, so bounded below by the score at [T]. *)
  Corollary score_up_from `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (h : 0 < (Al hμ1 hη1) x a)
    : merely {T : nat & forall k, (T <= k)%nat -> th T x a ≤ th k x a}.
  Proof.
    refine (Trunc_functor (-1) _ (score_up hμ1 hη1 h)). intros [T hT]. exists T.
    exact (growing_from (fun k => th k x a) T (fun k hk => Rlt_le_incl _ _ (hT k hk))).
  Qed.

  (** Decreasing from [T] on, so bounded above by the score at [T]. *)
  Corollary score_down_from `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (h : (Al hμ1 hη1) x a < 0)
    : merely {T : nat & forall k, (T <= k)%nat -> th k x a ≤ th T x a}.
  Proof.
    refine (Trunc_functor (-1) _ (score_down hμ1 hη1 h)). intros [T hT]. exists T.
    exact (shrinking_from (fun k => th k x a) T (fun k hk => Rlt_le_incl _ _ (hT k hk))).
  Qed.

End Scores.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R) (η : R)
    (θ1 : forall s, A s -> R).

  Example score_sum_first `{lem : ExcludedMiddle} `{ua : Univalence} (x : X)
    : list_sum (list_map (softmax_iter_at t reward acts ne γ hγ0 hγ1 μ η θ1 1 x) (acts x))
      = list_sum (list_map (θ1 x) (acts x)).
  Proof. exact (score_sum_const t reward acts ne γ hγ0 hγ1 μ η θ1 1 x). Qed.

  Example weight_start_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) (a : A x) : 0 < softmax_weight acts θ1 x a.
  Proof. exact (weight_pos t reward acts ne γ hγ0 hγ1 μ η θ1 0 x a). Qed.

End Examples.
