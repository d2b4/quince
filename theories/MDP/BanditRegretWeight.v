(** The summed gaps of exact softmax policy gradient on a bandit, for
    any lower bound [c > 0] on the optimal arm's weight along the
    iterates. Where [π_s(a⋆) ≥ c], BanditAscent's step gives
    [a c² δ_s² ≤ δ_s - δ_{s+1}], [a = η (1 - η/2)]; summing and
    telescoping gives [a c² Σ_{s<T} δ_s² ≤ 1], and Cauchy–Schwarz
    [a c² (Σ_{s<T} δ_s)² ≤ T]. At [η = 2/5], [a = 8/25], so
    [Σ_{s<T} δ_s ≤ √(5T) / c] ([bandit_regret_sqrt_weight]);
    BanditAscent's pseudo-rate [δ_t (1 + a c² t) ≤ 1] gives
    [δ_{s+1} ≤ 5 / (c² (s + 2))], and with the harmonic sums at most
    [ln] ([Analysis/HarmonicSeries.harmonic_ln_upper]),
    [Σ_{s≤T} δ_s ≤ 5 ln (T + 1) / c² + 1]
    ([bandit_regret_log_weight]). Their minimum is Mei et al.'s lemma 4's
    bound on the sum of the gaps ([bandit_regret_lemma4]). BanditRegret
    has the case [c = 1/K] for scores ranking an optimal arm first.
    Under [ExcludedMiddle], as BanditAscent is. No new definitions, so
    no examples.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, lemma 4 (page 4, proved on pages 14-15), its second
    bound, [Σ_{t=1}^T (π⋆ - π_{θ_t})ᵀ r ≤ min {√(5T)/c_T,
    (5 log T)/c_T² + 1}] with [c_T = min_{1≤s≤T} π_{θ_s}(a⋆)]; nothing
    copied. Their [t] is [s + 1]. Here [c] is any positive lower bound
    of the weights, of which [c_T] is the largest; the [√] bound needs
    it over the summed terms and the [log] bound over all but the last,
    and their [T] terms are [S T] here in the [log] bound. With
    smoothness constant [1] in place of their [5/2], the constants come
    out at most theirs: [25/8 ≤ 5] in the [√] bound.

    Contents:
    1. The summed squared gaps
    2. At Mei et al.'s step

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Monoid
  RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Ln Sqrt SquareSums AbelSummation HarmonicSeries.
From Quince.MDP Require Import BanditSoftmax BanditAscent.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The summed squared gaps *)

Section Weight.

  Context `{Funext} {B : Type} (l : list B) (ne : l <> nil) (r : B -> R)
    (hr0 : forall b, InList b l -> 0 ≤ r b) (hr1 : forall b, InList b l -> r b ≤ 1)
    (η : R) (hη0 : 0 ≤ η) (hη2 : η ≤ 2)
    (astar : B) (ia : InList astar l) (hopt : forall b, InList b l -> r b ≤ r astar)
    (θ1 : B -> R) (c : R) (hc : 0 < c).

  Local Notation δ s := (bandit_gap l r astar (bandit_iter l r η θ1 s)).
  Local Notation pw s := (bandit_pi l (bandit_iter l r η θ1 s) astar).

  (** One step: [a c² δ_s² ≤ δ_s - δ_{s+1}] where [π_s(a⋆) ≥ c]. *)
  Lemma bandit_gap_step_weight `{lem : ExcludedMiddle} `{ua : Univalence} (s : nat) (hs : c ≤ pw s)
    : ascent_coef η * (c * c) * (δ s * δ s) ≤ δ s - δ (S s).
  Proof.
    pose proof (bandit_gap_step l ne r hr0 hr1 η hη0 hη2 astar ia (bandit_iter l r η θ1 s)) as h.
    change (bandit_update l r η (bandit_iter l r η θ1 s)) with (bandit_iter l r η θ1 (S s)) in h.
    pose proof (fst (ascent_coef_bounds η hη0 hη2)) as ha.
    pose proof (fst (bandit_gap_bounds l ne r hr0 hr1 astar ia hopt (bandit_iter l r η θ1 s))) as hd.
    set (p := pw s) in *. set (d := δ s) in *. set (d' := δ (S s)) in *. set (a := ascent_coef η) in *.
    assert (q : (c * d) * (c * d) ≤ (p * d) * (p * d)).
    { assert (h1 : 0 ≤ c * d) by exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ hc) hd).
      assert (h2 : c * d ≤ p * d) by exact (Rmult_le_compat_r _ _ _ hd hs).
      pose proof (Rmult_le_compat_l _ _ _ h1 h2) as k1.
      pose proof (Rmult_le_compat_r _ _ _ (Rle_trans _ _ _ h1 h2) h2) as k2.
      linarith. }
    pose proof (Rmult_le_compat_l _ _ _ ha q) as k.
    refine (Rle_trans _ _ _ (Rle_rewrite_l _ k) _); [cring_paths |]. clearbody p d d' a. linarith.
  Qed.

  Context (T : nat).

  (** Summed and telescoped, with [δ_0 ≤ 1] and [δ_T ≥ 0]. *)
  Theorem bandit_gap_sq_sum_weight `{lem : ExcludedMiddle} `{ua : Univalence}
      (hT : forall s, (s < T)%nat -> c ≤ pw s)
    : ascent_coef η * (c * c) * sum_range (fun s => δ s * δ s) T ≤ 1.
  Proof.
    rewrite sum_range_mult_l.
    refine (Rle_trans _ _ _ (sum_range_le _ _ T (fun s i => bandit_gap_step_weight s (hT s i))) _).
    rewrite (sum_range_telescope (fun s => δ s) T).
    pose proof (bandit_gap_bounds l ne r hr0 hr1 astar ia hopt (bandit_iter l r η θ1 O)) as h0.
    pose proof (fst (bandit_gap_bounds l ne r hr0 hr1 astar ia hopt (bandit_iter l r η θ1 T))) as hT'.
    destruct h0. linarith.
  Qed.

  (** Cauchy–Schwarz: [a c² (Σ_{s<T} δ_s)² ≤ T]. *)
  Theorem bandit_regret_sq_weight `{lem : ExcludedMiddle} `{ua : Univalence}
      (hT : forall s, (s < T)%nat -> c ≤ pw s)
    : ascent_coef η * (c * c) * (sum_range (fun s => δ s) T * sum_range (fun s => δ s) T)
      ≤ INR T.
  Proof.
    pose proof (fst (ascent_coef_bounds η hη0 hη2)) as ha.
    assert (hac : 0 ≤ ascent_coef η * (c * c)) by exact (Rmult_le_pos _ _ ha (Rle_0_sqr c)).
    pose proof (Rmult_le_compat_l _ _ _ hac (sum_square_le (fun s => δ s) T)) as q1.
    pose proof (Rmult_le_compat_l _ _ _ (INR_nonneg T) (bandit_gap_sq_sum_weight hT)) as q2.
    refine (Rle_trans _ _ _ q1 (Rle_rewrite_l _ (Rle_rewrite_r _ q2))); cring_paths.
  Qed.

End Weight.

(** * 2. At Mei et al.'s step *)

Section Mei.

  Context `{Funext} {B : Type} (l : list B) (ne : l <> nil) (r : B -> R)
    (hr0 : forall b, InList b l -> 0 ≤ r b) (hr1 : forall b, InList b l -> r b ≤ 1)
    (astar : B) (ia : InList astar l) (hopt : forall b, InList b l -> r b ≤ r astar)
    (θ1 : B -> R) (c : R) (hc : 0 < c).

  Local Notation δ s := (bandit_gap l r astar (bandit_iter l r (2 / 5) θ1 s)).
  Local Notation pw s := (bandit_pi l (bandit_iter l r (2 / 5) θ1 s) astar).

  Let hη0 `{lem : ExcludedMiddle} `{ua : Univalence} : (0 : R) ≤ 2 / 5. Proof. linarith. Qed.
  Let hη2 `{lem : ExcludedMiddle} `{ua : Univalence} : (2 / 5 : R) ≤ 2. Proof. linarith. Qed.
  Let ha `{lem : ExcludedMiddle} `{ua : Univalence} : ascent_coef (2 / 5) = 8 / 25.
  Proof.
    unfold ascent_coef. cfield_paths.
    split; [| split]; apply Rlt_neq;
      repeat first [exact Rlt_0_1 | apply Rplus_lt_0_compat | apply Rmult_lt_0_compat].
  Qed.

  (** [Σ_{s<T} δ_s ≤ √(5T) / c]. *)
  Theorem bandit_regret_sqrt_weight `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : nat) (hT : forall s, (s < T)%nat -> c ≤ pw s)
    : sum_range (fun s => δ s) T ≤ sqrt (5 * INR T) * / c.
  Proof.
    pose proof (bandit_regret_sq_weight l ne r hr0 hr1 _ hη0 hη2 astar ia hopt θ1 c hc T hT) as h.
    rewrite ha in h.
    pose proof (INR_nonneg T) as hT0.
    set (S := sum_range (fun s => δ s) T) in *.
    assert (q : (c * S) * (c * S) ≤ 5 * INR T).
    { assert (e : 8 / 25 * (c * c) * (S * S) = 8 / 25 * ((c * S) * (c * S))) by cring_paths.
      rewrite e in h. pose proof (Rle_0_sqr (c * S)). clearbody S. linarith. }
    pose proof (Rle_trans _ _ _ (Rle_abs (c * S)) (abs_le_sqrt _ _ q)) as k.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hc)) k) as k'.
    refine (Rle_rewrite_l _ k'). cfield_paths. repeat split; positivity.
  Qed.

  (** [δ_{s+1} ≤ 5 / (c² (s + 2))] where [c ≤ π_j] for [j ≤ s]. *)
  Lemma bandit_gap_succ_weight `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : nat) (hs : forall j, (j < S s)%nat -> c ≤ pw j)
    : δ (S s) ≤ 5 * / (c * c) * / INR (S (S s)).
  Proof.
    pose proof (Rle_trans _ _ _ (hs O _) (bandit_pi_le_one l ne (bandit_iter l r (2 / 5) θ1 O) astar ia))
      as hc1.
    pose proof (bandit_pseudo_rate l ne r hr0 hr1 _ hη0 hη2 astar ia hopt θ1 c
                  (Rlt_le_incl _ _ hc) hc1 (S s) hs) as k.
    rewrite ha in k.
    pose proof (fst (bandit_gap_bounds l ne r hr0 hr1 astar ia hopt (bandit_iter l r (2 / 5) θ1 (S s))))
      as hd.
    pose proof (INR_S_pos s) as hn0.
    change (INR (S (S s))) with (1 + INR (S s)).
    set (d := δ (S s)) in *. set (n := INR (S s)) in *.
    assert (hn : 1 ≤ n) by (unfold n; change (INR (S s)) with (1 + INR s); pose proof (INR_nonneg s); linarith).
    assert (hcc : 0 < c * c) by exact (Rmult_lt_0_compat _ _ hc hc).
    assert (hq1 : c * c ≤ 1).
    { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hc) hc1). linarith. }
    set (q := c * c) in *.
    assert (hP : 0 ≤ d * q) by exact (Rmult_le_pos _ _ hd (Rlt_le_incl _ _ hcc)).
    assert (hPd : d * q ≤ d) by (pose proof (Rmult_le_compat_l _ _ _ hd hq1); linarith).
    assert (hPn : d * q ≤ d * q * n) by (pose proof (Rmult_le_compat_l _ _ _ hP hn); linarith).
    assert (e : d * (1 + 8 / 25 * q * n) = d + 8 / 25 * (d * q * n)) by cring_paths.
    rewrite e in k.
    assert (g : d * (q * (1 + n)) ≤ 5).
    { assert (e2 : d * (q * (1 + n)) = d * q + d * q * n) by cring_paths. rewrite e2.
      clearbody d q n. set (P := d * q) in *. set (Pn := P * n) in *. linarith. }
    assert (h1n : 0 < 1 + n) by linarith.
    assert (hm : 0 < q * (1 + n)) by exact (Rmult_lt_0_compat _ _ hcc h1n).
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hm)) g) as g'.
    refine (Rle_rewrite_l _ (Rle_rewrite_r _ g')).
    - clearbody d n q. cfield_paths. split; apply Rlt_neq; assumption.
    - clearbody d n q. cfield_paths. split; apply Rlt_neq; assumption.
  Qed.

  (** [Σ_{s≤T} δ_s ≤ 5 ln (T + 1) / c² + 1]. *)
  Theorem bandit_regret_log_weight `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : nat) (hT : forall s, (s < T)%nat -> c ≤ pw s)
    : sum_range (fun s => δ s) (S T) ≤ 5 * / (c * c) * ln (INR (S T)) + 1.
  Proof.
    unfold sum_range. rewrite fold_range_shift.
    change (fold_range plus 0 (fun i => δ (S i)) T) with (sum_range (fun s => δ (S s)) T).
    pose proof (snd (bandit_gap_bounds l ne r hr0 hr1 astar ia hopt
                       (bandit_iter l r (2 / 5) θ1 O))) as h0.
    assert (hs : forall s, (s < T)%nat -> δ (S s) ≤ 5 * / (c * c) * / INR (S (S s))).
    { intros s i. apply bandit_gap_succ_weight. intros j j1. apply hT.
      exact (leq_trans j1 i). }
    pose proof (sum_range_le _ _ T hs) as q1.
    rewrite <- sum_range_mult_l in q1.
    assert (h5 : 0 ≤ 5 * / (c * c)).
    { assert (h5' : 0 ≤ 5) by linarith.
      exact (Rmult_le_pos _ _ h5' (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ hc hc)))). }
    pose proof (Rmult_le_compat_l _ _ _ h5 (harmonic_ln_upper T)) as q2.
    linarith.
  Qed.

  (** Mei et al.'s lemma 4, the bound on the sum of the gaps, for any
      lower bound [c] on the weights before [T + 1]. *)
  Corollary bandit_regret_lemma4 `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : nat) (hT : forall s, (s < S T)%nat -> c ≤ pw s)
    : sum_range (fun s => δ s) (S T)
      ≤ Rmin (sqrt (5 * INR (S T)) * / c) (5 * / (c * c) * ln (INR (S T)) + 1).
  Proof.
    exact (Rmin_glb _ _ _ (bandit_regret_sqrt_weight (S T) hT)
             (bandit_regret_log_weight T (fun s i => hT s (leq_succ_r i)))).
  Qed.

End Mei.
