(** The scores at a state with an improving action are unbounded. In
    the setting of SoftmaxScores, take a state [x] with [μ(x) > 0] and
    a listed action [a₊] of positive limit advantage. Its weight
    [π_k(a₊ | x) = exp θ_k(x, a₊) / Z_k(x)] tends to 0 while its score
    eventually increases, so the normaliser [Z_k(x) = Σ_a exp θ_k(x, a)]
    exceeds every bound from some time on. So any listed actions,
    weighted by [w] in [[0, 1]], that carry weight [Σ_a w(a) π_k(a | x)]
    tending to 1 hold a score beyond any bound from some time on, for
    the sum [Σ_a w(a) exp θ_k(x, a)] is that weight times [Z_k(x)]; the
    actions of limit advantage 0 are such. And as the summed score never
    changes, some score falls below any bound from some time on.
    Agarwal et al. state these as limits of the largest and least
    scores. Examples: every weight is at most 1; the start's
    normaliser is positive.

    Original, following Agarwal, Kakade, Lee and Mahajan, "On the theory
    of policy gradient methods: optimality, approximation, and
    distribution shift", arXiv 1908.00261v5, lemma C.7 (pages 63 and
    64); nothing copied.

    Contents:
    1. Weights and the normaliser
    2. The normaliser is unbounded
    3. Scores beyond any bound
    4. Examples

    Layer: MDP.
    Dependencies: SoftmaxScores, SoftmaxVanish, SoftmaxLimits,
    SoftmaxRate, SoftmaxStep, SoftmaxPolicy, BanditLists,
    StochasticPolicy, Mdp, Pmf; Analysis Sequences, Exp; Combinatorics
    ListSum, FiniteSum, FiniteSumRing; Reals Axioms, Ring, Order,
    Inequalities, Abs, Dist, MinMax; Numbers Linarith; Hierarchy
    Operations, Notations, Orders, Ring, OrderedRing, OrderedField;
    HoTT Basics, Types, Truncations, Spaces.List, Spaces.Nat,
    Spaces.Finite, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.List.Core Spaces.Nat.Core
  Spaces.Finite.Fin Spaces.Finite.Finite ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing OrderedField.
From Quince.Combinatorics Require Import ListSum ListSumMap FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Exp.
From Quince.MDP Require Import Pmf Mdp StochasticPolicy SoftmaxPolicy SoftmaxStep SoftmaxRate
  SoftmaxLimits SoftmaxVanish SoftmaxScores BanditLists.
Local Open Scope hierarchy_scope.

#[local] Existing Instance iscommutativemonoid_plus_finitesumring.

(** Order facts, proved apart from the section, whose terms carry
    proofs that [linarith] cannot read as atoms. *)
Lemma sub_nonneg_of_opp_le (u L : R) (h : - u ≤ - L) : 0 ≤ u - L.
Proof. linarith. Qed.

Lemma le_add_of_sub_le (u L c : R) (h : u - L ≤ c) : u ≤ c + L.
Proof. linarith. Qed.

Lemma lt_of_opp_lt (u L : R) (h : - L < - u) : u < L.
Proof. linarith. Qed.

Section Unbounded.

  Context `{Funext} `{ExcludedMiddle} {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (hr0 : forall s a y, 0 ≤ reward s a y) (hr1 : forall s a y, reward s a y ≤ 1)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R) (hμ0 : forall s, 0 ≤ μ s)
    (hμ1 : fsum μ = 1) (θ1 : forall s, A s -> R) (x : X) (hμ : 0 < μ x).

  Local Notation th k := (softmax_iter t reward acts ne γ hγ0 hγ1 μ θ1 k).
  Local Notation p k := (softmax_weight acts (th k)).
  Local Notation Z k := (softmax_Z acts (th k) x).
  Local Notation Al := (adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 θ1).
  Local Notation n := (INR (length (acts x))).

  (** * 1. Weights and the normaliser *)

  Lemma weight_le_one (k : nat) (b : A x) (i : InList b (acts x)) : p k x b ≤ 1.
  Proof.
    rewrite <- (softmax_sum acts ne (th k) x).
    exact (list_sum_map_inlist_le (acts x) (p k x) (fun c _ => softmax_nonneg acts ne (th k) x c)
             b i).
  Qed.

  Lemma exp_weight (k : nat) (b : A x) : exp (th k x b) = p k x b * Z k.
  Proof.
    unfold softmax_weight. rewrite <- Rmult_assoc.
    rewrite (Rinv_l_left _ (Rlt_neq _ (softmax_Z_pos acts ne (th k) x))). ring_paths.
  Qed.

  (** * 2. The normaliser is unbounded *)

  Context (ap : A x) (ip : InList ap (acts x)) (hp : 0 < Al x ap).

  Theorem Z_unbounded (M : R) : merely {K : nat & forall k, (K <= k)%nat -> M < Z k}.
  Proof.
    pose proof (score_up_from t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 θ1 x hμ ap hp) as hT.
    set (c := Rmax M 1).
    assert (hc : 0 < c) by exact (Rlt_le_trans _ _ _ Rlt_0_1 (Rmax_r M 1)).
    strip_truncations. destruct hT as [T hT].
    pose proof (exp_pos (th T x ap)) as he.
    refine (Trunc_functor (-1) _ (weight_vanish t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 θ1
                                    x hμ ap ip (Rlt_neq _ hp) (exp (th T x ap) / c)
                                    (Rmult_lt_0_compat _ _ he (Rinv_pos _ hc)))).
    intros [N hN]. exists (nat_max N T). intros k hk.
    pose proof (hN k (leq_trans (leq_nat_max_l N T) hk)) as b.
    rewrite Rdist_0_r, (Rabs_pos_eq _ (softmax_nonneg acts ne (th k) x ap)) in b.
    pose proof (exp_le _ _ (hT k (leq_trans (leq_nat_max_r N T) hk))) as b2.
    rewrite (exp_weight k ap) in b2.
    pose proof (Rmult_lt_compat_r _ _ _ (softmax_Z_pos acts ne (th k) x) b) as b3.
    pose proof (Rmult_lt_compat_r _ _ _ hc (Rle_lt_trans _ _ _ b2 b3)) as b4.
    assert (e4 : exp (th T x ap) / c * Z k * c = exp (th T x ap) * Z k).
    { transitivity (exp (th T x ap) * Z k * (/ c * c)); [ring_paths |].
      rewrite (Rinv_l_left _ (Rlt_neq _ hc)). ring_paths. }
    rewrite e4 in b4.
    exact (Rle_lt_trans _ _ _ (Rmax_l M 1) (Rmult_lt_reg_l _ _ _ he b4)).
  Qed.

  (** * 3. Scores beyond any bound *)

  Theorem share_scores_unbounded (w : A x -> R) (hw0 : forall b, 0 ≤ w b)
    (hw1 : forall b, w b ≤ 1)
    (hw : Un_cv (fun k => list_sum (list_map (fun b => w b * p k x b) (acts x))) 1) (M : R)
    : merely {K : nat & forall k, (K <= k)%nat
                         -> {b : A x & (InList b (acts x) * (0 < w b) * (M < th k x b))%type}}.
  Proof.
    pose proof (Rhalf_pos _ Rlt_0_1) as h2.
    assert (h2' : 0 < 1 - 1 / 2) by linarith.
    pose proof (exp_pos M) as hE.
    assert (hB : 0 ≤ 2 * (n * exp M)).
    { apply Rmult_le_pos; [linarith |].
      exact (Rmult_le_pos _ _ (INR_nonneg _) (Rlt_le_incl _ _ hE)). }
    pose proof (hw _ h2) as hN1. pose proof (Z_unbounded (2 * (n * exp M))) as hN2.
    strip_truncations. destruct hN1 as [N1 hN1], hN2 as [N2 hN2]. apply tr.
    exists (nat_max N1 N2). intros k hk.
    pose proof (fst (Rdist_lt_bounds _ _ _ (hN1 k (leq_trans (leq_nat_max_l N1 N2) hk)))) as hS.
    pose proof (hN2 k (leq_trans (leq_nat_max_r N1 N2) hk)) as hZ.
    set (S := list_sum (list_map (fun b => w b * p k x b) (acts x))) in hS.
    (** The sum [Σ_b w(b) exp θ_k(x, b)] is [Z_k(x)] times the weight. *)
    assert (eS : list_sum (list_map (fun b => w b * exp (th k x b)) (acts x)) = Z k * S).
    { unfold S. rewrite <- list_sum_map_mult_l. apply list_sum_map_ext'. intros b.
      rewrite exp_weight. ring_paths. }
    assert (hlt : n * exp M < list_sum (list_map (fun b => w b * exp (th k x b)) (acts x))).
    { rewrite eS. refine (Rle_lt_trans _ (2 * (n * exp M) * S) _ _ _).
      - refine (Rle_rewrite_l _ (Rmult_le_compat_l _ _ _ hB (Rlt_le_incl _ _ hS))).
        field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
      - exact (Rmult_lt_compat_r _ _ _ (Rlt_trans _ _ _ h2' hS) hZ). }
    destruct (list_find_gt (acts x) (fun b => w b * exp (th k x b)) (exp M))
      as [hl | [b [i hb]]].
    { destruct (Rlt_not_le _ _ hlt (list_sum_map_le_const _ _ _ hl)). }
    exists b. refine ((i, _), _).
    - destruct (Rle_lt_dec (w b) 0) as [h0 | h0]; [| exact h0].
      assert (e0 : w b = 0) by exact (Rle_antisym _ _ h0 (hw0 b)).
      cbn beta in hb. rewrite e0 in hb.
      assert (e1 : 0 * exp (th k x b) = 0) by ring_paths. rewrite e1 in hb.
      destruct (Rlt_not_le _ _ hE (Rlt_le_incl _ _ hb)).
    - apply exp_lt_inv. refine (Rlt_le_trans _ _ _ hb _). cbn beta.
      refine (Rle_rewrite_r _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (exp_pos _)) (hw1 b))).
      ring_paths.
  Qed.

  (** The actions of limit advantage 0 hold scores beyond any bound. *)
  Corollary zero_scores_unbounded (M : R)
    : merely {K : nat & forall k, (K <= k)%nat
                         -> {b : A x & (InList b (acts x) * (Al x b = 0) * (M < th k x b))%type}}.
  Proof.
    set (w := adv_zero_ind t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 θ1 x).
    pose proof (adv_zero_cases t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 θ1 x) as hc.
    assert (hw0 : forall b, 0 ≤ w b).
    { intros b. destruct (hc b) as [[e _] | [e _]]; unfold w; rewrite e; linarith. }
    assert (hw1 : forall b, w b ≤ 1).
    { intros b. destruct (hc b) as [[e _] | [e _]]; unfold w; rewrite e; linarith. }
    refine (Trunc_functor (-1) _ (share_scores_unbounded w hw0 hw1
              (zero_share_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 θ1 x hμ) M)).
    intros [K hK]. exists K. intros k hk. destruct (hK k hk) as [b [[i hb0] hb]].
    exists b. refine ((i, _), hb). destruct (hc b) as [[_ e] | [e _]]; [exact e |].
    unfold w in hb0. rewrite e in hb0. destruct (Rlt_not_le _ _ hb0 (Rle_refl 0)).
  Qed.

  (** Some score falls below any bound. *)
  Theorem scores_unbounded_below (L : R)
    : merely {K : nat & forall k, (K <= k)%nat
                         -> {b : A x & (InList b (acts x) * (th k x b < L))%type}}.
  Proof.
    set (c0 := list_sum (list_map (θ1 x) (acts x))).
    refine (Trunc_functor (-1) _ (zero_scores_unbounded (c0 - n * L + L))). intros [K hK].
    exists K. intros k hk. destruct (hK k hk) as [a0 [[i0 _] h0]].
    destruct (list_find_gt (acts x) (fun b => - th k x b) (- L)) as [hl | [b [i hb]]].
    - (** Were every score at least [L], the summed score would exceed [c0]. *)
      assert (hn : forall b, InList b (acts x) -> 0 ≤ th k x b - L).
      { intros b i. exact (sub_nonneg_of_opp_le _ _ (hl b i)). }
      pose proof (list_sum_map_inlist_le (acts x) (fun b => th k x b - L) hn a0 i0) as hs.
      rewrite list_sum_map_minus, list_sum_map_const_R in hs.
      rewrite (score_sum_const t reward acts ne γ hγ0 hγ1 μ θ1 k x) in hs.
      destruct (Rlt_not_le _ _ h0 (le_add_of_sub_le _ _ _ hs)).
    - exists b. exact (i, lt_of_opp_lt _ _ hb).
  Qed.

End Unbounded.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} {X : Type} {A : X -> Type} (acts : forall s, list (A s))
    (ne : forall s, acts s <> nil) (θ : forall s, A s -> R) (x : X).

  Example start_Z_pos : 0 < softmax_Z acts θ x.
  Proof. exact (softmax_Z_pos acts ne θ x). Qed.

  Example weight_start_le_one (b : A x) (i : InList b (acts x)) : softmax_weight acts θ x b ≤ 1.
  Proof.
    rewrite <- (softmax_sum acts ne θ x).
    exact (list_sum_map_inlist_le (acts x) _ (fun c _ => softmax_nonneg acts ne θ x c) b i).
  Qed.

End Examples.
