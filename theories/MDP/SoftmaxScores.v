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
    Dependencies: SoftmaxVanish, SoftmaxLimits, SoftmaxImprove,
    SoftmaxRate, SoftmaxStep, SoftmaxGradient, SoftmaxPolicy,
    StochasticPolicy, Mdp, Pmf; Analysis Sequences, Exp; Combinatorics ListSum,
    FiniteSum, FiniteSumRing; Reals Axioms, Ring, Order, Inequalities;
    Numbers Linarith; Hierarchy Operations, Notations, Orders, Ring,
    OrderedRing, OrderedField; HoTT Basics, Types, Truncations,
    Spaces.List, Spaces.Nat, Spaces.Finite, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.List.Core Spaces.Nat.Core
  Spaces.Finite.Fin Spaces.Finite.Finite ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing OrderedField.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Exp.
From Quince.MDP Require Import Pmf Mdp StochasticPolicy SoftmaxPolicy SoftmaxGradient
  SoftmaxStep SoftmaxRate SoftmaxImprove SoftmaxLimits SoftmaxVanish.
Local Open Scope hierarchy_scope.

#[local] Existing Instance iscommutativemonoid_plus_finitesumring.

(** Sign facts, proved apart from the section, whose terms carry
    proofs that [linarith] cannot read as atoms. *)
Lemma lt_plus_pos (u q : R) (h : 0 < q) : u < u + q.
Proof. linarith. Qed.

Lemma plus_neg_lt (u q : R) (h : q < 0) : u + q < u.
Proof. linarith. Qed.

Lemma lt_half_neg (q l : R) (h : q < l / 2) (hl : l < 0) : q < 0.
Proof. linarith. Qed.

Lemma mult_pos_neg' (u q : R) (hu : 0 < u) (hq : q < 0) : u * q < 0.
Proof.
  pose proof (Rmult_lt_0_compat _ _ hu (Ropp_lt_0 _ hq)) as b.
  assert (e : u * - q = - (u * q)) by ring_paths. rewrite e in b. linarith.
Qed.

Lemma mult_pos_neg (u v q : R) (hu : 0 < u) (hv : 0 < v) (hq : q < 0) : u * (v * q) < 0.
Proof. exact (mult_pos_neg' _ _ hu (mult_pos_neg' _ _ hv hq)). Qed.

Section Scores.

  Context `{Funext} `{ExcludedMiddle} {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (hr0 : forall s a y, 0 ≤ reward s a y) (hr1 : forall s a y, reward s a y ≤ 1)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R) (hμ0 : forall s, 0 ≤ μ s)
    (hμ1 : fsum μ = 1) (θ1 : forall s, A s -> R).

  Local Notation η := (step_size γ).
  Local Notation th k := (softmax_iter t reward acts ne γ hγ0 hγ1 μ θ1 k).
  Local Notation V k := (pol_value t reward acts (softmax acts ne (th k)) γ hγ0 hγ1).
  Local Notation Q k := (pol_q t reward acts (softmax acts ne (th k)) γ hγ0 hγ1).
  Local Notation p k := (softmax_weight acts (th k)).
  Local Notation g k := (softmax_grad t reward acts ne γ hγ0 hγ1 μ (th k)).
  Local Notation d k := (softmax_visits t acts ne γ hγ0 hγ1 μ (th k)).
  Local Notation Al := (adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 θ1).

  (** * 1. One step, and the positive weights *)

  Lemma iter_succ (k : nat) (x : X) (a : A x) : th (S k) x a = th k x a + η * g k x a.
  Proof. reflexivity. Qed.

  Lemma weight_pos (k : nat) (x : X) (a : A x) : 0 < p k x a.
  Proof.
    exact (Rmult_lt_0_compat _ _ (exp_pos _) (Rinv_pos _ (softmax_Z_pos acts ne (th k) x))).
  Qed.

  (** * 2. The gradient sums to 0, so the summed score is constant *)

  Theorem grad_sum_zero (k : nat) (x : X) : list_sum (list_map (g k x) (acts x)) = 0.
  Proof.
    unfold softmax_grad.
    rewrite (list_sum_map_scal (acts x) (d k x) (fun a => p k x a * (Q k x a - V k x))).
    assert (e : list_sum (list_map (fun a => p k x a * (Q k x a - V k x)) (acts x)) = 0).
    { transitivity (list_sum (list_map (fun a => p k x a * Q k x a) (acts x))
                    - V k x * list_sum (list_map (p k x) (acts x))).
      - rewrite <- list_sum_map_scal, <- list_sum_map_minus.
        apply list_sum_map_ext'. intros a. ring_paths.
      - rewrite (softmax_sum acts ne (th k) x).
        rewrite <- (pol_value_bellman t reward acts (softmax acts ne (th k)) γ hγ0 hγ1 x).
        ring_paths. }
    rewrite e. ring_paths.
  Qed.

  Theorem score_sum_const (k : nat) (x : X)
    : list_sum (list_map (th k x) (acts x)) = list_sum (list_map (θ1 x) (acts x)).
  Proof.
    induction k as [| k IH]; [reflexivity |].
    transitivity (list_sum (list_map (th k x) (acts x))
                  + η * list_sum (list_map (g k x) (acts x))).
    - rewrite <- list_sum_map_scal, <- list_sum_map_add. reflexivity.
    - rewrite grad_sum_zero, IH. ring_paths.
  Qed.

  (** * 3. The scores move with the sign of the limit advantage *)

  Context (x : X) (hμ : 0 < μ x) (a : A x).

  Lemma grad_sign (k : nat)
    : ((0 < Q k x a - V k x) -> 0 < g k x a) * ((Q k x a - V k x < 0) -> g k x a < 0).
  Proof.
    pose proof (Rlt_le_trans _ _ _ hμ (visits_ge_start t reward acts ne γ hγ0 hγ1 μ hμ0
                                         θ1 k x)) as hd.
    pose proof (weight_pos k x a) as hp. unfold softmax_grad. split; intros h.
    - exact (Rmult_lt_0_compat _ _ hd (Rmult_lt_0_compat _ _ hp h)).
    - exact (mult_pos_neg _ _ _ hd hp h).
  Qed.

  Lemma eta_pos : 0 < η.
  Proof. exact (step_size_pos γ hγ0 hγ1). Qed.

  Theorem score_up (h : 0 < Al x a)
    : merely {T : nat & forall k, (T <= k)%nat -> th k x a < th (S k) x a}.
  Proof.
    refine (Trunc_functor (-1) _ (adv_eventually_pos t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0
                                    hμ1 θ1 x a h)).
    intros [T hT]. exists T. intros k hk.
    pose proof (fst (grad_sign k) (Rlt_trans _ _ _ (Rhalf_pos _ h) (hT k hk))) as b.
    rewrite iter_succ. exact (lt_plus_pos _ _ (Rmult_lt_0_compat _ _ eta_pos b)).
  Qed.

  Theorem score_down (h : Al x a < 0)
    : merely {T : nat & forall k, (T <= k)%nat -> th (S k) x a < th k x a}.
  Proof.
    refine (Trunc_functor (-1) _ (adv_eventually_neg t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0
                                    hμ1 θ1 x a h)).
    intros [T hT]. exists T. intros k hk.
    pose proof (snd (grad_sign k) (lt_half_neg _ _ (hT k hk) h)) as b.
    rewrite iter_succ. exact (plus_neg_lt _ _ (mult_pos_neg' _ _ eta_pos b)).
  Qed.

  (** Increasing from [T] on, so bounded below by the score at [T]. *)
  Corollary score_up_from (h : 0 < Al x a)
    : merely {T : nat & forall n, th T x a ≤ th (n + T) x a}.
  Proof.
    refine (Trunc_functor (-1) _ (score_up h)). intros [T hT]. exists T. intros n.
    induction n as [| n IH]; [exact (Rle_refl _) |].
    exact (Rle_trans _ _ _ IH (Rlt_le_incl _ _ (hT (n + T)%nat (leq_add_l T n)))).
  Qed.

  (** Decreasing from [T] on, so bounded above by the score at [T]. *)
  Corollary score_down_from (h : Al x a < 0)
    : merely {T : nat & forall n, th (n + T) x a ≤ th T x a}.
  Proof.
    refine (Trunc_functor (-1) _ (score_down h)). intros [T hT]. exists T. intros n.
    induction n as [| n IH]; [exact (Rle_refl _) |].
    exact (Rle_trans _ _ _ (Rlt_le_incl _ _ (hT (n + T)%nat (leq_add_l T n))) IH).
  Qed.

End Scores.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} `{ExcludedMiddle} {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R)
    (θ1 : forall s, A s -> R).

  Example score_sum_first (x : X)
    : list_sum (list_map (softmax_iter t reward acts ne γ hγ0 hγ1 μ θ1 1 x) (acts x))
      = list_sum (list_map (θ1 x) (acts x)).
  Proof. exact (score_sum_const t reward acts ne γ hγ0 hγ1 μ θ1 1 x). Qed.

  Example weight_start_pos (x : X) (a : A x) : 0 < softmax_weight acts θ1 x a.
  Proof. exact (weight_pos t reward acts ne γ hγ0 hγ1 μ θ1 0 x a). Qed.

End Examples.
