(** No action keeps a positive limit advantage. Along exact softmax
    policy gradient on an MDP (SoftmaxRate's iterates), at a state [x]
    with [μ(x) > 0], every listed action [a] has [A_∞(x, a) ≤ 0]. This
    is the heart of Agarwal et al.'s theorem 5.1.

    Suppose a listed [ap] has [A_∞(x, ap) > 0], take a lead time [T]
    (SoftmaxOrder) and the marked actions [w] of SoftmaxLead. From some
    time on [Σ_a (1 - w(a)) π_k(a) A_k(a)] is non-negative
    (SoftmaxRestTerms). The gradient sums to 0 at [x], so the gradient
    summed over the marked actions is at most 0, and their summed score
    never rises; SoftmaxLead makes it exceed every bound, a
    contradiction. The paper bounds the marked gradient sum strictly
    below 0 and contradicts its divergence; that the sum does not rise
    suffices. Example: the first listed action at a state of positive
    weight has limit advantage at most 0.

    Original, following Agarwal, Kakade, Lee and Mahajan, "On the theory
    of policy gradient methods: optimality, approximation, and
    distribution shift", arXiv 1908.00261v5, the proof of theorem 5.1
    (pages 67 and 68); nothing copied.

    Contents:
    1. The marked actions' summed score does not rise
    2. The contradiction
    3. Examples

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
From Quince.Analysis Require Import MonotoneConvergence.
From Quince.MDP Require Import Pmf StochasticPolicy SoftmaxPolicy
  SoftmaxGradient SoftmaxStep SoftmaxRate SoftmaxImprove SoftmaxLimits
  SoftmaxScores SoftmaxOrder SoftmaxLead SoftmaxRestTerms.
Local Open Scope hierarchy_scope.

Section NoGain.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (hr0 : forall s a y, 0 ≤ reward s a y)
    (hr1 : forall s a y, reward s a y ≤ 1) (acts : forall s, list (A s))
    (ne : forall s, acts s <> nil) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R)
    (hμ0 : forall s, 0 ≤ μ s) (η : R) (hη0 : 0 < η) (θ1 : forall s, A s -> R) (x : X) (hμ : 0 < μ x)
    (ap : A x) (ip : InList ap (acts x)) (T : nat).

  Local Notation th k := (softmax_iter_at t reward acts ne γ hγ0 hγ1 μ η θ1 k).
  Local Notation V k := (pol_value t reward acts (softmax acts ne (th k)) γ hγ0 hγ1).
  Local Notation Q k := (pol_q t reward acts (softmax acts ne (th k)) γ hγ0 hγ1).
  Local Notation p k := (softmax_weight acts (th k)).
  Local Notation g k := (SoftmaxGradient.softmax_grad t reward acts ne γ hγ0 hγ1 μ (th k)).
  Local Notation d k := (softmax_visits t acts ne γ hγ0 hγ1 μ (th k)).
  Local Notation w := (lead_ind t reward acts ne γ hγ0 hγ1 μ η θ1 x ap T).

  (** * 1. The marked actions' summed score does not rise *)

  Theorem lead_sum_falls `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (hp : 0 < adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 x ap)
      (hT : IsLeadTime t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 η hη0 hη1 θ1 x ap T)
    : merely {K : nat & forall k, (K <= k)%nat
                         -> list_sum (list_map (fun b => w b * th (S k) x b) (acts x))
                            ≤ list_sum (list_map (fun b => w b * th k x b) (acts x))}.
  Proof.
    refine (Trunc_functor (-1) _ (rest_sum_nonneg t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 η
        hη0 hη1 θ1
                                    x hμ ap ip hp T hT)).
    intros [K hK]. exists K. intros k hk.
    set (Sr := list_sum (list_map (fun b => (1 - w b) * (p k x b * (Q k x b - V k x))) (acts x))).
    assert (e1 : list_sum (list_map (fun b => w b * th (S k) x b) (acts x))
                 = list_sum (list_map (fun b => w b * th k x b) (acts x))
                   + η * list_sum (list_map (fun b => w b * g k x b) (acts x))).
    { rewrite <- list_sum_map_mult_l, <- list_sum_map_plus. apply list_sum_map_ext. intros b _.
      rewrite (iter_succ t reward acts ne γ hγ0 hγ1 μ η θ1 k x b). cring_paths. }
    assert (e2 : list_sum (list_map (fun b => w b * g k x b) (acts x)) = 0 - d k x * Sr).
    { rewrite <- (grad_sum_zero t reward acts ne γ hγ0 hγ1 μ η θ1 k x).
      unfold Sr. rewrite <- list_sum_map_mult_l, <- list_sum_map_minus.
      apply list_sum_map_ext. intros b _. unfold SoftmaxGradient.softmax_grad. cring_paths. }
    rewrite e1, e2.
    pose proof (Rmult_le_pos _ _ (fst (visits_bounds t acts ne γ hγ0 hγ1 μ hμ0 (th k) hμ1 x))
                  (hK k hk)) as h1.
    change (0 ≤ d k x * Sr) in h1.
    assert (h2 : 0 - d k x * Sr ≤ 0) by linarith.
    pose proof (mult_nonneg_nonpos _ _ (Rlt_le_incl _ _ hη0) h2).
    linarith.
  Qed.

  (** * 2. The contradiction *)

  Theorem no_gain `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (hp : 0 < adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 x ap)
      (hT : IsLeadTime t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 η hη0 hη1 θ1 x ap T) : Empty.
  Proof.
    pose proof (lead_sum_falls hμ1 hη1 hp hT) as hf. strip_truncations. destruct hf as [K1 hf].
    set (u := fun k => list_sum (list_map (fun b => w b * th k x b) (acts x))).
    pose proof (lead_scores_unbounded t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 x hμ
        ap ip T hμ1
                  hη1 hp hT (u K1)) as hK.
    strip_truncations. destruct hK as [K2 hK].
    pose proof (hK (nat_max K1 K2) (leq_nat_max_r K1 K2)) as b.
    exact (Rlt_not_le _ _ b (shrinking_from u K1 hf _ (leq_nat_max_l K1 K2))).
  Qed.

End NoGain.

Section Nonpositive.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (hr0 : forall s a y, 0 ≤ reward s a y)
    (hr1 : forall s a y, reward s a y ≤ 1) (acts : forall s, list (A s))
    (ne : forall s, acts s <> nil) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R)
    (hμ0 : forall s, 0 ≤ μ s) (η : R) (hη0 : 0 < η) (θ1 : forall s, A s -> R).

  Local Notation Al hμ1 hη1 := (adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1).

  Theorem adv_lim_nonpos `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (x : X) (hμ : 0 < μ x) (a : A x) (i : InList a (acts x))
    : (Al hμ1 hη1) x a ≤ 0.
  Proof.
    destruct (Rle_lt_dec ((Al hμ1 hη1) x a) 0) as [h | hp]; [exact h |].
    pose proof (lead_time t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 η hη0 hη1 θ1 x a hp) as hT.
    refine (Empty_rec _). strip_truncations. destruct hT as [T hT].
    exact (no_gain t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 x hμ a i T hμ1 hη1 hp
             hT).
  Qed.

  (** * 3. Examples *)

  (** The first listed action at a state of positive weight. *)
  Example adv_lim_nonpos_head `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (x : X) (hμ : 0 < μ x) (a : A x) (l : list (A x))
    (e : acts x = (a :: l)%list) : (Al hμ1 hη1) x a ≤ 0.
  Proof. refine (adv_lim_nonpos hμ1 hη1 x hμ a _). rewrite e. exact (inl idpath). Qed.

End Nonpositive.
