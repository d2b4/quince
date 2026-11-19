(** Prediction with expert advice: the regret of Hedge. Against a fixed
    table of rewards [x_t ∈ [0, 1]^k], Hedge plays the weights
    [P_ti = e^{η S_{t-1,i}} / Σ_j e^{η S_{t-1,j}}], [S] the cumulative
    rewards, and its total expected reward falls short of the best
    expert's by at most [ln k / η + η n / 8], so by [√(n ln k / 2)] for
    [η = √(8 ln k / n)].

    Original, following Lattimore and Szepesvári, Bandit Algorithms
    (Cambridge University Press, 2020), authors' free online edition:
    the weights of Algorithm 9 and (11.7), pp. 152-153, the telescoping
    of [ln W_t] in the proof of Theorem 11.2, p. 156, and section 11.5,
    note 3, pp. 157-158, which states the full-information bound with
    Hoeffding's lemma in place of the polynomial bound on [exp]. The book
    states no separate Hedge theorem; the statements are the note's.
    Everything is deterministic: the adversary is oblivious, and the
    expected reward of Hedge is [Σ_t Σ_i P_ti x_ti]. Hoeffding's lemma
    for weights is the chord bound [HoeffdingBound.exp_chord] on [[0, 1]]
    followed by [HoeffdingBound.hoeffding_chord] on [[-μ, 1 - μ]].

    Contents:
    1. Hoeffding's lemma for finite weights
    2. Hedge: cumulative rewards, the potential, the weights
    3. The potential telescopes
    4. The regret bound

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets RangeSum Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Sqrt HoeffdingBound.
From Quince.Combinatorics Require Import FiniteSum FiniteSumRing ListSum.

Local Open Scope hierarchy_scope.

(** * 1. Hoeffding's lemma for finite weights *)

(** For weights [p] summing to [1] and values [y] in [[0, 1]],
    [Σ p_i e^{η y_i} ≤ e^{η Σ p_i y_i + η² / 8}]. *)
Lemma hoeffding_weights `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (p y : Fin k -> R)
  (hp : forall i, 0 ≤ p i) (hs : sum_fin k p = 1)
  (hy : forall i, (0 ≤ y i) * (y i ≤ 1)) (eta : R)
  : sum_fin k (fun i => p i * exp (eta * y i))
    ≤ exp (eta * sum_fin k (fun i => p i * y i) + eta * eta / (2 * 4)).
Proof.
  set (mu := sum_fin k (fun i => p i * y i)).
  assert (hmu0 : 0 ≤ mu).
  { apply sum_fin_nonneg. intro i. exact (Rmult_le_pos _ _ (hp i) (fst (hy i))). }
  assert (hmu1 : mu ≤ 1).
  { rewrite <- hs. apply sum_fin_le. intro i.
    refine (Rle_rewrite_r (y := p i * 1) _ _); [cring_paths |].
    exact (Rmult_le_compat_l _ _ _ (hp i) (snd (hy i))). }
  (* The chord on [[0, 1]]: [e^{η y} ≤ 1 + y (e^η - 1)], averaged. *)
  assert (hc : forall i, p i * exp (eta * y i) ≤ p i + (p i * y i) * (exp eta - 1)).
  { intro i. pose proof (exp_chord eta 0 1 (y i) Rlt_0_1 (fst (hy i)) (snd (hy i))) as c.
    assert (e0 : exp (eta * 0) = 1) by (refine (ap exp _ @ exp_0); cring_paths).
    assert (e1 : exp (eta * 1) = exp eta) by (apply ap; cring_paths).
    rewrite e0, e1 in c.
    assert (z : ((1 - y i) * 1 + (y i - 0) * exp eta) / (1 - 0) = 1 + y i * (exp eta - 1)).
    { cfield_paths. apply Rlt_neq. refine (Rlt_rewrite_r _ Rlt_0_1). cring_paths. }
    rewrite z in c.
    refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ (hp i) c)). cring_paths. }
  assert (h1 : sum_fin k (fun i => p i * exp (eta * y i)) ≤ 1 + mu * (exp eta - 1)).
  { refine (Rle_trans _ _ _ (sum_fin_le _ _ _ hc) _).
    rewrite sum_fin_plus, <- sum_fin_mult_r, hs. exact (Rle_refl _). }
  refine (Rle_trans _ _ _ h1 _).
  (* Hoeffding's chord bound on [[-μ, 1 - μ]], times [e^{η μ}]. *)
  assert (hab : - mu < 1 - mu) by linarith.
  pose proof (hoeffding_chord eta (- mu) (1 - mu) hab ltac:(linarith) ltac:(linarith)) as c.
  assert (zl : ((1 - mu) * exp (eta * - mu) - - mu * exp (eta * (1 - mu))) / (1 - mu - - mu)
               = exp (- (eta * mu)) * (1 + mu * (exp eta - 1))).
  { assert (ea : exp (eta * - mu) = exp (- (eta * mu))) by (apply ap; cring_paths).
    assert (eb : exp (eta * (1 - mu)) = exp (- (eta * mu)) * exp eta)
      by (rewrite <- exp_plus; apply ap; cring_paths).
    rewrite ea, eb. cfield_paths. apply Rlt_neq.
    change (0 < 1 - mu - - mu); linarith. }
  assert (zr : eta * eta * ((1 - mu - - mu) * (1 - mu - - mu)) / (2 * 4) = eta * eta / (2 * 4))
    by cring_paths.
  rewrite zl, zr in c.
  rewrite (exp_plus (eta * mu) (eta * eta / (2 * 4))).
  refine (Rle_rewrite_l _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos (eta * mu))) c)).
  pose proof (exp_mult_opp (eta * mu)) as m.
  transitivity (exp (eta * mu) * exp (- (eta * mu)) * (1 + mu * (exp eta - 1))); [cring_paths |].
  rewrite m. cring_paths.
Qed.

(** * 2. Hedge: cumulative rewards, the potential, the weights *)

Section Hedge.

  (** [S_ti], the reward of expert [i] over the first [t] rounds. *)
  Definition cum
      (k : nat) (x : nat -> Fin k -> R) (t : nat) (i : Fin k) : R := sum_range (fun s => x s i) t.

  (** [W_t = Σ_i e^{η S_ti}]. *)
  Definition potential `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (x : nat -> Fin k -> R) (eta : R) (t : nat) : R
    := sum_fin k (fun i => exp (eta * (cum k x) t i)).

  (** The weight Hedge puts on expert [i] in round [t]. *)
  Definition hedge_weight `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (x : nat -> Fin k -> R) (eta : R) (t : nat) (i : Fin k) : R
    := exp (eta * (cum k x) t i) / (potential k x) eta t.

  (** Hedge's expected reward over the first [n] rounds. *)
  Definition hedge_reward `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (x : nat -> Fin k -> R) (eta : R) (n : nat) : R
    := sum_range (fun t => sum_fin k (fun i => (hedge_weight k x) eta t i * x t i)) n.

End Hedge.

(** One expert who always earns [1]: over two rounds it has earned [2]. *)
Example cum_ones `{ua : Univalence} : cum 1 (fun _ _ => 1) 2 (inr tt) = 2.
Proof.
  cbn. cring_paths.
Qed.

(** Before any round, the potential of [k] experts is [k]. *)
Example potential_start `{lem : ExcludedMiddle} `{ua : Univalence}
    (eta : R) : potential 2 (fun _ _ => 1) eta 0 = 2.
Proof.
  change (0 + exp (eta * 0) + exp (eta * 0) = 2).
  assert (e : exp (eta * 0) = 1) by (refine (ap exp _ @ exp_0); cring_paths).
  rewrite e. cring_paths.
Qed.

(** With one expert, Hedge puts all its weight on it. *)
Example hedge_weight_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (eta : R) (t : nat) : hedge_weight 1 (fun _ _ => 1) eta t (inr tt) = 1.
Proof.
  unfold hedge_weight.
  assert (e : potential 1 (fun _ _ => 1) eta t = exp (eta * cum 1 (fun _ _ => 1) t (inr tt))).
  { change (0 + exp (eta * cum 1 (fun _ _ => 1) t (inr tt))
            = exp (eta * cum 1 (fun _ _ => 1) t (inr tt))). cring_paths. }
  rewrite e. cfield_paths. exact (Rlt_neq _ (exp_pos _)).
Qed.

(** And so earns what it earns: [2] over two rounds. *)
Example hedge_reward_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (eta : R) : hedge_reward 1 (fun _ _ => 1) eta 2 = 2.
Proof.
  change (0 + (0 + hedge_weight 1 (fun _ _ => 1) eta 0 (inr tt) * 1)
          + (0 + hedge_weight 1 (fun _ _ => 1) eta 1 (inr tt) * 1) = 2).
  rewrite !hedge_weight_one. cring_paths.
Qed.

(** * 3. The potential telescopes *)

Section Regret.

  Lemma potential_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (hk : (0 < k)%nat) (x : nat -> Fin k -> R)
      (hx : forall t i, (0 ≤ x t i) * (x t i ≤ 1)) (eta : R) (t : nat) : 0 < potential k x eta t.
  Proof.
    unfold potential.
    destruct k as [| k']; [elim (Nat.Core.lt_irrefl _ hk) |].
    refine (Rlt_le_trans _ _ _ (exp_pos (eta * cum k'.+1 x t (inr tt))) _).
    exact (sum_fin_term_le _ (fun i => exp (eta * cum k'.+1 x t i))
             (fun i => Rlt_le_incl _ _ (exp_pos _)) (inr tt)).
  Qed.

  Lemma hedge_weight_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (hk : (0 < k)%nat) (x : nat -> Fin k -> R)
      (hx : forall t i, (0 ≤ x t i) * (x t i ≤ 1))
      (eta : R) (t : nat) (i : Fin k) : 0 ≤ hedge_weight k x eta t i.
  Proof.
    exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (exp_pos _))
             (Rlt_le_incl _ _ (Rinv_pos _ (potential_pos k hk x hx eta t)))).
  Qed.

  Lemma hedge_weight_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (hk : (0 < k)%nat) (x : nat -> Fin k -> R)
      (hx : forall t i, (0 ≤ x t i) * (x t i ≤ 1))
      (eta : R) (t : nat) : sum_fin k (hedge_weight k x eta t) = 1.
  Proof.
    unfold hedge_weight. rewrite <- sum_fin_mult_r.
    pose proof (potential_pos k hk x hx eta t) as hp. unfold potential in *.
    cfield_paths. repeat split; positivity.
  Qed.

  (** [W_{t+1} = W_t Σ_i P_ti e^{η x_ti}]. *)
  Lemma potential_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (hk : (0 < k)%nat) (x : nat -> Fin k -> R)
      (hx : forall t i, (0 ≤ x t i) * (x t i ≤ 1)) (eta : R) (t : nat)
    : potential k x eta (S t)
      = potential k x eta t * sum_fin k (fun i => hedge_weight k x eta t i * exp (eta * x t i)).
  Proof.
    pose proof (potential_pos k hk x hx eta t) as hp.
    rewrite sum_fin_mult_l. unfold potential at 1. apply sum_fin_ext. intro i.
    unfold hedge_weight.
    assert (e : exp (eta * cum k x t.+1 i) = exp (eta * cum k x t i) * exp (eta * x t i)).
    { rewrite <- exp_plus. apply ap.
      change (eta * (cum k x t i + x t i) = eta * cum k x t i + eta * x t i). cring_paths. }
    rewrite e. cfield_paths. repeat split; positivity.
  Qed.

  (** [ln W_n ≤ ln k + η Σ_t ⟨P_t, x_t⟩ + n η² / 8]. *)
  Lemma ln_potential_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (hk : (0 < k)%nat) (x : nat -> Fin k -> R)
      (hx : forall t i, (0 ≤ x t i) * (x t i ≤ 1)) (eta : R) (n : nat)
    : ln (potential k x eta n)
      ≤ ln (INR k) + eta * hedge_reward k x eta n + INR n * (eta * eta) / (2 * 4).
  Proof.
    induction n as [| n IH].
    - (* [W_0 = k]. *)
      assert (e : potential k x eta 0 = INR k).
      { unfold potential.
        rewrite INR_of_nat, <- (Rmult_1_r (OrderedRing.of_nat k)), <- sum_fin_const.
        apply sum_fin_ext; intro i. refine (ap exp _ @ exp_0).
        change (eta * 0 = 0). cring_paths. }
      rewrite e. change (ln (INR k) ≤ ln (INR k) + eta * 0 + 0 * (eta * eta) / (2 * 4)).
      refine (Rle_rewrite_r _ (Rle_refl _)). cring_paths.
    - (* [ln W_{n+1} = ln W_n + ln Z], and Hoeffding's lemma bounds [Z]. *)
      set (P := hedge_weight k x eta n).
      set (Z := sum_fin k (fun i => P i * exp (eta * x n i))).
      pose proof (potential_pos k hk x hx eta n) as hW. pose proof (potential_pos k hk x hx eta n.+1) as hW1.
      assert (es : potential k x eta n.+1 = potential k x eta n * Z)
        by exact (potential_step k hk x hx eta n).
      assert (hZ : 0 < Z).
      { assert (e : Z = potential k x eta n.+1 / potential k x eta n).
        { rewrite es. cfield_paths. repeat split; positivity. }
        rewrite e. exact (Rmult_lt_0_compat _ _ hW1 (Rinv_pos _ hW)). }
      assert (hh : Z ≤ exp (eta * sum_fin k (fun i => P i * x n i) + eta * eta / (2 * 4)))
        by exact (hoeffding_weights k P (x n) (hedge_weight_nonneg k hk x hx eta n)
                    (hedge_weight_sum k hk x hx eta n) (hx n) eta).
      assert (hl : ln Z ≤ eta * sum_fin k (fun i => P i * x n i) + eta * eta / (2 * 4)).
      { rewrite <- (ln_exp (eta * sum_fin k (fun i => P i * x n i) + eta * eta / (2 * 4))).
        exact (ln_le _ _ hZ hh). }
      rewrite es, (ln_mult _ _ hW hZ).
      change (ln (potential k x eta n) + ln Z
        ≤ ln (INR k) + eta * (hedge_reward k x eta n + sum_fin k (fun i => P i * x n i))
          + (1 + INR n) * (eta * eta) / (2 * 4)).
      assert (e : ln (INR k) + eta * (hedge_reward k x eta n + sum_fin k (fun i => P i * x n i))
          + (1 + INR n) * (eta * eta) / (2 * 4)
          = (ln (INR k) + eta * hedge_reward k x eta n + INR n * (eta * eta) / (2 * 4))
            + (eta * sum_fin k (fun i => P i * x n i) + eta * eta / (2 * 4))) by cring_paths.
      rewrite e. exact (Rplus_le_compat _ _ _ _ IH hl).
  Qed.

  (** [η S_ni ≤ ln W_n]. *)
  Lemma cum_le_ln_potential `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (x : nat -> Fin k -> R) (eta : R) (n : nat) (i : Fin k)
    : eta * cum k x n i ≤ ln (potential k x eta n).
  Proof.
    rewrite <- (ln_exp (eta * cum k x n i)).
    apply ln_le; [exact (exp_pos _) |].
    exact (sum_fin_term_le _ (fun j => exp (eta * cum k x n j))
             (fun j => Rlt_le_incl _ _ (exp_pos _)) i).
  Qed.

  (** * 4. The regret bound *)

  Theorem hedge_regret `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (hk : (0 < k)%nat) (x : nat -> Fin k -> R)
      (hx : forall t i, (0 ≤ x t i) * (x t i ≤ 1)) (eta : R) (he : 0 < eta) (n : nat) (i : Fin k)
    : cum k x n i - hedge_reward k x eta n ≤ ln (INR k) / eta + eta * INR n / (2 * 4).
  Proof.
    pose proof (cum_le_ln_potential k x eta n i) as a.
    pose proof (ln_potential_le k hk x hx eta n) as b.
    set (S := cum k x n i) in *. set (G := hedge_reward k x eta n) in *.
    assert (c : eta * (S - G) ≤ ln (INR k) + INR n * (eta * eta) / (2 * 4)).
    { refine (Rle_rewrite_l (x := eta * S - eta * G) _ _); [cring_paths |]. linarith. }
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ he)) c) as d.
    assert (e1 : eta * (S - G) * / eta = S - G) by (cfield_paths; repeat split; positivity).
    assert (e2 : (ln (INR k) + INR n * (eta * eta) / (2 * 4)) * / eta
                 = ln (INR k) / eta + eta * INR n / (2 * 4)).
    { cfield_paths. repeat split; first [exact (Rlt_neq _ he) | positivity]. }
    rewrite e1, e2 in d. exact d.
  Qed.

  (** With [η = √(8 ln k / n)], the regret is at most [√(n ln k / 2)]. *)
  Corollary hedge_regret_tuned `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (hk : (0 < k)%nat) (x : nat -> Fin k -> R)
      (hx : forall t i, (0 ≤ x t i) * (x t i ≤ 1)) (hk2 : (1 < k)%nat) (n : nat)
    (hn : (0 < n)%nat) (i : Fin k)
    : cum k x n i - hedge_reward k x (sqrt (2 * 4 * ln (INR k) / INR n)) n
      ≤ sqrt (INR n * ln (INR k) / 2).
  Proof.
    assert (h8 : 0 < 2 * 4) by linarith.
    assert (h4 : 0 < 4) by linarith.
    (* [cfield_paths] states its side conditions on unfolded numerals. *)
    pose proof (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2) as h4r.
    pose proof (Rmult_lt_0_compat _ _ Rlt_0_2 h4r) as h8r.
    set (L := ln (INR k)). set (N := INR n).
    assert (hL : 0 < L).
    { unfold L. rewrite <- ln_1. apply ln_increasing; [exact Rlt_0_1 |].
      refine (Rlt_rewrite_l (x := INR 1) _ (INR_lt _ _ hk2)). change (1 + 0 = 1). cring_paths. }
    assert (hN : 0 < N) by exact (INR_pos _ hn).
    assert (hq0 : 0 < 2 * 4 * L / N)
      by exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ h8 hL) (Rinv_pos _ hN)).
    set (q := sqrt (2 * 4 * L / N)).
    assert (hq : 0 < q) by exact (sqrt_lt_pos _ hq0).
    assert (hqq : q * q = 2 * 4 * L / N) by exact (sqrt_sqrt _ (Rlt_le_incl _ _ hq0)).
    (* [η² = 8 L / N], so [L / η = η N / 8] and the bound is [η N / 4]. *)
    assert (eL : L = q * q * N / (2 * 4)).
    { rewrite hqq. cfield_paths. repeat split; first [positivity | apply Rlt_neq; assumption]. }
    assert (es : sqrt (N * L / 2) = q * N / 4).
    { apply sqrt_unique.
      - exact (Rlt_le_incl _ _
                 (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ hq hN) (Rinv_pos _ h4))).
      - rewrite eL. cfield_paths.
        repeat split; apply Rlt_neq; first [assumption | exact Rlt_0_2]. }
    rewrite es.
    refine (Rle_trans _ _ _ (hedge_regret k hk x hx q hq n i) _).
    refine (Rle_rewrite_l _ (Rle_refl _)).
    change ((q * N) / 4 = L / q + (q * N) / (2 * 4)). rewrite eL.
    cfield_paths. repeat split; apply Rlt_neq; first [assumption | exact Rlt_0_2].
  Qed.

End Regret.
