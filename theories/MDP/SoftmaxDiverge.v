(** Scores of actions with negative limit advantage tend to [-∞]. In
    the setting of SoftmaxUnbounded, take a state [x] with [μ(x) > 0]
    and a listed action of positive limit advantage, and an action [a]
    with [A_∞(x, a) < 0]. From some time [T] on the advantage of [a] is
    below [-c], [c = -A_∞(x, a)/2], so its score only falls. Were it to
    stay at or above [L], every listed score would stay above one bound,
    by SoftmaxTrail; that contradicts SoftmaxUnbounded, so the score of
    [a] passes below every [L], and stays there. The case split on
    whether it does is excluded middle. Example: the score passes below
    its start.

    Original, following Agarwal, Kakade, Lee and Mahajan, "On the theory
    of policy gradient methods: optimality, approximation, and
    distribution shift", arXiv 1908.00261v5, the second claim of lemma
    C.11 (page 65, proved on pages 65 and 66); its first claim is
    SoftmaxScores' [score_up_from]; nothing copied.

    Contents:
    1. The score of [a] tends to [-∞]
    2. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import MonotoneConvergence.
From Quince.MDP Require Import Pmf SoftmaxStep SoftmaxRate SoftmaxLimits SoftmaxUnbounded
  SoftmaxTrail.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The score of [a] tends to [-∞] *)

Lemma half_opp_pos (l : R) (h : l < 0) : 0 < - l / 2.
Proof. linarith. Qed.

Lemma lt_half_opp (q l : R) (h : q < l / 2) : q < - (- l / 2).
Proof. linarith. Qed.

Section Tends.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (hr0 : forall s a y, 0 ≤ reward s a y) (hr1 : forall s a y, reward s a y ≤ 1)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R) (hμ0 : forall s, 0 ≤ μ s)
    (hμ1 : fsum μ = 1) (η : R) (hη0 : 0 < η) (hη1 : η ≤ step_size γ)
    (θ1 : forall s, A s -> R) (x : X) (hμ : 0 < μ x)
    (ap : A x) (ip : InList ap (acts x)).

  Local Notation th k := (softmax_iter_at t reward acts ne γ hγ0 hγ1 μ η θ1 k).
  Local Notation Al := (adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 η hη0 hη1 θ1).

  Context (hp : 0 < Al x ap) (a : A x) (hn : Al x a < 0).

  Theorem score_tends_down (L : R)
    : merely {K : nat & forall k, (K <= k)%nat -> th k x a < L}.
  Proof.
    set (c := - Al x a / 2). pose proof (half_opp_pos _ hn) as hc.
    pose proof (adv_eventually_neg t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 η hη0 hη1 θ1 x a
        hn) as hT.
    strip_truncations. destruct hT as [T hT].
    pose proof (fun k hk => lt_half_opp _ _ (hT k hk)) as hA.
    pose proof (score_falls t reward acts ne γ hγ0 hγ1 μ hμ0 hμ1 η hη0 hη1 θ1 x a c hc T hA)
      as hf.
    destruct (LEM (merely {K : nat & forall k, (K <= k)%nat -> th k x a < L}) _) as [y | no];
      [exact y |].
    (** Otherwise the score stays at or above [L], as it only falls. *)
    assert (hL : forall k, (T <= k)%nat -> L ≤ th k x a).
    { intros k hk. destruct (Rle_lt_dec L (th k x a)) as [h | h]; [exact h |].
      refine (Empty_rec (no (tr (k; fun j hj => Rle_lt_trans _ _ _ _ h)))).
      exact (shrinking_from (fun k => th k x a) k (fun i hi => hf i (leq_trans hk hi)) j hj). }
    destruct (scores_bounded t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 η hη0 hη1 θ1 x hμ a c
        hc T hA L
                hL) as [B hB].
    pose proof (scores_unbounded_below t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 η hη0 hη1 θ1
        x hμ ap
                  ip hp B) as hK.
    strip_truncations. destruct hK as [K hK].
    destruct (hK (nat_max K T) (leq_nat_max_l K T)) as [b [i hb]].
    destruct (Rlt_not_le _ _ hb (hB b _ i (leq_nat_max_r K T))).
  Qed.

End Tends.

(** * 2. Examples *)

Section Examples.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (hr0 : forall s a y, 0 ≤ reward s a y) (hr1 : forall s a y, reward s a y ≤ 1)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R) (hμ0 : forall s, 0 ≤ μ s)
    (hμ1 : fsum μ = 1) (η : R) (hη0 : 0 < η) (hη1 : η ≤ step_size γ)
    (θ1 : forall s, A s -> R) (x : X) (hμ : 0 < μ x)
    (ap : A x) (ip : InList ap (acts x))
    (hp : 0 < adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 η hη0 hη1 θ1 x ap) (a : A x)
    (hn : adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 η hη0 hη1 θ1 x a < 0).

  Example score_passes_start
    : merely {K : nat & forall k, (K <= k)%nat
                         -> softmax_iter_at t reward acts ne γ hγ0 hγ1 μ η θ1 k x a < θ1 x a}.
  Proof.
    exact (score_tends_down t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 η hη0 hη1 θ1 x hμ ap ip
        hp a hn
             _).
  Qed.

End Examples.

End Classical.
