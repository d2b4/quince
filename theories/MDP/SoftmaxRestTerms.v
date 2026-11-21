(** Each action other than those ahead of an improving action
    contributes little to the advantage-weighted sum. Along exact
    softmax policy gradient on an MDP (SoftmaxRate's iterates), at a
    state [x] with [μ(x) > 0], take a listed action [ap] with
    [A_∞(x, ap) > 0], a lead time [T] (SoftmaxOrder) and the marked
    actions [w] of SoftmaxLead. From some time on, each unmarked listed
    action [a] contributes to [Σ_a (1 - w(a)) π_k(a) A_k(a)] at least
    [-π_k(ap) ε], with [ε = A_∞(x, ap) / (2n)] for [n] listed actions:
    nothing negative where [A_∞(x, a) > 0]; where [A_∞(x, a) = 0], a
    weight at most [π_k(ap)] times an advantage above [-ε]; where
    [A_∞(x, a) < 0], a weight at most [π_k(ap) ε (1 - γ)] (its score
    tends to [-∞] while that of [ap] is bounded below, and
    [exp (- / c) ≤ c]) times an advantage at least [-1/(1 - γ)]. The
    term of [ap] is at least [π_k(ap) A_∞(x, ap)/2], so the sum is
    eventually non-negative. Example: an action of negative limit
    advantage eventually weighs at most [ap].

    Original, following Agarwal, Kakade, Lee and Mahajan, "On the theory
    of policy gradient methods: optimality, approximation, and
    distribution shift", arXiv 1908.00261v5, the proof of theorem 5.1
    (equations (46) and (47), pages 67 and 68); nothing copied. The
    constants and the conclusion differ: (46) bounds the sum over the
    actions of negative limit advantage, and (47) that over [B̄₀], each
    by [π(a₊) Δ/16], with [Δ] the least nonzero [|A_∞|] over all states
    (Lemma C.3, page 61), and steps (a) to (c) then make the sum over
    [B₀] negative. Here each unmarked term is bounded apart, by
    [π_k(ap) ε] with [ε] from [A_∞(x, ap)] and [n], and the conclusion
    is that the unmarked sum is non-negative, not positive.

    Contents:
    1. Each unmarked action's term is eventually small
    2. Examples

    Layer: MDP.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes ListSum ListSumMap
  FiniteSum.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Exp.
From Quince.MDP Require Import Pmf StochasticPolicy SoftmaxPolicy SoftmaxStep SoftmaxRate
  SoftmaxDirection SoftmaxLimits SoftmaxScores SoftmaxUnbounded SoftmaxDiverge
  SoftmaxOrder SoftmaxLead BanditLists.
Local Open Scope hierarchy_scope.

(** A fact about products, which [linarith] does not prove. *)
Lemma term_low `{lem : ExcludedMiddle} `{ua : Univalence} (pa pp A e f : R) (hpa : 0 ≤ pa) (hA : - e ≤ A) (h : pa * e ≤ pp * f)
  : - (pp * f) ≤ pa * A.
Proof.
  pose proof (Rmult_le_compat_l _ _ _ hpa hA) as h1.
  assert (e1 : pa * - e = - (pa * e)) by cring_paths. rewrite e1 in h1. linarith.
Qed.

Section Terms.

  Context {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (hr0 : forall s a y, 0 ≤ reward s a y) (hr1 : forall s a y, reward s a y ≤ 1)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R) (hμ0 : forall s, 0 ≤ μ s)
    (η : R) (hη0 : 0 < η) (θ1 : forall s, A s -> R) (x : X) (hμ : 0 < μ x)
    (ap : A x) (ip : InList ap (acts x)) (T : nat).

  Local Notation ι := (/ (1 - γ)).
  Local Notation th k := (softmax_iter_at t reward acts ne γ hγ0 hγ1 μ η θ1 k).
  Local Notation V k := (pol_value t reward acts (softmax acts ne (th k)) γ hγ0 hγ1).
  Local Notation Q k := (pol_q t reward acts (softmax acts ne (th k)) γ hγ0 hγ1).
  Local Notation p k := (softmax_weight acts (th k)).
  Local Notation Al hμ1 hη1 := (adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1).
  Local Notation w := (lead_ind t reward acts ne γ hγ0 hγ1 μ η θ1 x ap T).
  Local Notation n := (INR (length (acts x))).

  (** * 1. Each unmarked action's term is eventually small *)

  Local Definition ε `{lem : ExcludedMiddle} `{ua : Univalence} (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) : R
    := Al hμ1 hη1 x ap / (2 * n).

  Lemma n_pos `{lem : ExcludedMiddle} `{ua : Univalence} (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (hp : 0 < Al hμ1 hη1 x ap)
    : 0 < n.
  Proof. pose proof (list_length_ge_one (acts x) (ne x)). linarith. Qed.

  Lemma eps_pos `{lem : ExcludedMiddle} `{ua : Univalence} (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (hp : 0 < Al hμ1 hη1 x ap)
    : 0 < ε hμ1 hη1.
  Proof.
    pose proof (n_pos hμ1 hη1 hp) as h. unfold ε.
    exact (Rmult_lt_0_compat _ _ hp (Rinv_pos _ (Rmult_lt_0_compat _ _ Rlt_0_2 h))).
  Qed.

  (** Where [A_∞(x, a) < 0], the weight of [a] falls below any multiple
      of that of [ap]. *)
  Lemma weight_ratio_small `{lem : ExcludedMiddle} `{ua : Univalence} (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (hp : 0 < Al hμ1 hη1 x ap)
    (a : A x) (ha : Al hμ1 hη1 x a < 0) (c : R) (hc : 0 < c)
    : merely {K : nat & forall k, (K <= k)%nat -> p k x a ≤ p k x ap * c}.
  Proof.
    pose proof (score_up_from t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 x hμ ap hμ1 hη1
        hp) as hL.
    strip_truncations. destruct hL as [T1 hL]. set (L := th T1 x ap) in hL.
    pose proof (score_tends_down t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 x hμ ap ip
        a hμ1 hη1
                  hp ha (L + - / c)) as hK.
    strip_truncations. destruct hK as [K hK]. apply tr.
    exists (nat_max K T1). intros k hk.
    pose proof (exp_le _ _ (Rlt_le_incl _ _ (hK k (leq_trans (leq_nat_max_l K T1) hk)))) as b1.
    rewrite exp_plus in b1.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos L)) (exp_lower c hc)) as b2.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hc)
                  (exp_le _ _ (hL k (leq_trans (leq_nat_max_r K T1) hk)))) as b3.
    pose proof (Rle_trans _ _ _ b1 (Rle_trans _ _ _ b2 b3)) as b.
    rewrite !(exp_weight t reward acts ne γ hγ0 hγ1 μ η θ1 x k) in b.
    refine (Rmult_le_reg_r _ _ _ (softmax_Z_pos acts ne (th k) x) (Rle_rewrite_r _ b)).
    cring_paths.
  Qed.

  Lemma term_eventually `{lem : ExcludedMiddle} `{ua : Univalence} (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (hp : 0 < Al hμ1 hη1 x ap)
    (hT : IsLeadTime t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 x ap hμ1 hη1 T)
    (a : A x) (i : InList a (acts x))
    : merely {K : nat & forall k, (K <= k)%nat
                         -> - (p k x ap * ε hμ1 hη1) ≤ (1 - w a) * (p k x a * (Q k x a - V k x))}.
  Proof.
    pose proof (eps_pos hμ1 hη1 hp) as he.
    destruct (lead_ind_cases t reward acts ne γ hγ0 hγ1 μ η θ1 x ap T a) as [[e _] | [e hn]].
    { apply tr. exists O. intros k _. rewrite e.
      pose proof (Rmult_le_pos _ _ (softmax_nonneg acts ne (th k) x ap) (Rlt_le_incl _ _ he)).
      assert (e0 : (1 - 1) * (p k x a * (Q k x a - V k x)) = 0) by cring_paths.
      rewrite e0. linarith. }
    rewrite e.
    assert (e1 : forall y, (1 - 0) * y = y) by (intros y; cring_paths).
    destruct (Rle_lt_dec (Al hμ1 hη1 x a) 0) as [ha | ha].
    - destruct (Rle_lt_dec 0 (Al hμ1 hη1 x a)) as [h0 | h0].
      + (** Limit advantage 0: a weight below [ap]'s, an advantage above [-ε]. *)
        pose proof (weight_below_lead t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1
            x ap T hμ1 hη1 hT
                      a ha hn) as hK.
        pose proof (adv_lim_spec t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 x a (ε hμ1 hη1) he)
          as hN.
        strip_truncations. destruct hK as [K hK], hN as [N hN]. apply tr.
        exists (nat_max K N). intros k hk. rewrite e1.
        pose proof (fst (Rdist_lt_bounds _ _ _ (hN k (leq_trans (leq_nat_max_r K N) hk)))) as b.
        assert (hA : - ε hμ1 hη1 ≤ Q k x a - V k x) by linarith.
        exact (term_low _ _ _ _ _ (softmax_nonneg acts ne (th k) x a) hA
                 (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ he)
                    (hK k (leq_trans (leq_nat_max_l K N) hk)))).
      + (** Negative limit advantage: a weight below [π(ap) ε (1 - γ)]. *)
        assert (hc : 0 < ε hμ1 hη1 * (1 - γ)) by exact (Rmult_lt_0_compat _ _ he (Rlt_minus_pos _ _ hγ1)).
        refine (Trunc_functor (-1) _ (weight_ratio_small hμ1 hη1 hp a h0 _ hc)). intros [K hK].
        exists K. intros k hk. rewrite e1.
        pose proof (fst (pol_q_bounds t reward hr0 hr1 acts γ hγ0 hγ1 (softmax acts ne (th k))
                                x a)).
        pose proof (snd (pol_value_bounds t reward hr0 hr1 acts γ hγ0 hγ1 (softmax acts ne (th k))
                           x)).
        assert (hA : - ι ≤ Q k x a - V k x) by linarith.
        refine (term_low _ _ _ _ _ (softmax_nonneg acts ne (th k) x a) hA _).
        refine (Rle_rewrite_r _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _
                  (Rlt_minus_pos _ _ hγ1))) (hK k hk))).
        cfield_paths. apply Rlt_neq. linarith.
    - (** Positive limit advantage: eventually a positive advantage. *)
      refine (Trunc_functor (-1) _ (adv_eventually_pos t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0
                                      η hη0 θ1 hμ1 hη1 x a ha)).
      intros [K hK]. exists K. intros k hk. rewrite e1.
      pose proof (Rhalf_pos _ ha). pose proof (hK k hk).
      assert (hq : 0 ≤ Q k x a - V k x) by linarith.
      pose proof (Rmult_le_pos _ _ (softmax_nonneg acts ne (th k) x ap) (Rlt_le_incl _ _ he)).
      pose proof (Rmult_le_pos _ _ (softmax_nonneg acts ne (th k) x a) hq).
      linarith.
  Qed.

  Theorem rest_sum_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (hp : 0 < Al hμ1 hη1 x ap)
    (hT : IsLeadTime t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 x ap hμ1 hη1 T)
    : merely {K : nat & forall k, (K <= k)%nat
                         -> 0 ≤ list_sum (list_map (fun b => (1 - w b)
                                                      * (p k x b * (Q k x b - V k x))) (acts x))}.
  Proof.
    pose proof (eps_pos hμ1 hη1 hp) as he. pose proof (n_pos hμ1 hη1 hp) as hn.
    pose proof (list_common_time (acts x) (fun b K => forall k, (K <= k)%nat
                  -> - (p k x ap * ε hμ1 hη1) ≤ (1 - w b) * (p k x b * (Q k x b - V k x)))
                  (fun b s u hsu P k hk => P k (leq_trans hsu hk)) (term_eventually hμ1 hη1 hp hT)) as hK.
    pose proof (adv_eventually_pos t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 x
        ap hp) as hA.
    strip_truncations. destruct hK as [K hK], hA as [N hA]. apply tr.
    exists (nat_max K N). intros k hk.
    set (δ := p k x ap * ε hμ1 hη1).
    set (h := fun b => (1 - w b) * (p k x b * (Q k x b - V k x))).
    assert (hδ : 0 ≤ δ) by exact (Rmult_le_pos _ _ (softmax_nonneg acts ne (th k) x ap)
                                     (Rlt_le_incl _ _ he)).
    assert (hb : forall b, InList b (acts x) -> 0 ≤ h b + δ).
    { intros b i. pose proof (hK b i k (leq_trans (leq_nat_max_l K N) hk)). unfold h, δ.
      linarith. }
    pose proof (list_sum_map_inlist_le _ (acts x) hb ap ip) as hs. cbn beta in hs.
    rewrite list_sum_map_plus, list_sum_map_const, <- INR_of_nat in hs.
    assert (e0 : h ap = p k x ap * (Q k x ap - V k x)).
    { unfold h. rewrite (lead_ind_ap t reward acts ne γ hγ0 hγ1 μ η θ1 x ap T). cring_paths. }
    pose proof (Rmult_le_compat_l _ _ _ (softmax_nonneg acts ne (th k) x ap)
                  (Rlt_le_incl _ _ (hA k (leq_trans (leq_nat_max_r K N) hk)))) as b.
    assert (e1 : n * δ = p k x ap * (Al hμ1 hη1 x ap / 2)).
    { unfold δ, ε. cfield_paths. repeat split; positivity. }
    rewrite e0, e1 in hs. change (list_map (fun b => h b) (acts x)) with (list_map h (acts x))
      in hs.
    linarith.
  Qed.

End Terms.

(** * 2. Examples *)

Section Examples.

  Context {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (hr0 : forall s a y, 0 ≤ reward s a y) (hr1 : forall s a y, reward s a y ≤ 1)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R) (hμ0 : forall s, 0 ≤ μ s)
    (η : R) (hη0 : 0 < η) (θ1 : forall s, A s -> R) (x : X) (hμ : 0 < μ x)
    (ap : A x) (ip : InList ap (acts x)) (a : A x).

  Example weight_eventually_below `{lem : ExcludedMiddle} `{ua : Univalence}
    (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
    (hp : 0 < adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 x ap)
    (ha : adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 x a < 0)
    : merely {K : nat & forall k, (K <= k)%nat
                         -> softmax_weight acts
                              (softmax_iter_at t reward acts ne γ hγ0 hγ1 μ η θ1 k) x a
                            ≤ softmax_weight acts
                                (softmax_iter_at t reward acts ne γ hγ0 hγ1 μ η θ1 k) x ap}.
  Proof.
    refine (Trunc_functor (-1) _ (weight_ratio_small t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0
                                    η hη0 θ1 x hμ ap ip hμ1 hη1 hp a ha 1 Rlt_0_1)).
    intros [K hK]. exists K. intros k hk. refine (Rle_rewrite_r _ (hK k hk)). cring_paths.
  Qed.

End Examples.
