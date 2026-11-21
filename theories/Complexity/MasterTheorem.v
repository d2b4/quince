(** The master theorem's third case. For [a > 0], a natural [b ≥ 2],
    [g ≥ 0], [T 0 ≥ 0] and [T (S n) = a T (S n / b) + g (S n)], the
    regularity condition [a g (n / b) ≤ c g n] for one [c < 1] and all
    large [n] gives [T = Θ(g)] once [g] is eventually positive. [T] is
    nonnegative, so [T (S n) ≥ g (S n)]; and past a threshold [N] a
    strong induction gives [T n ≤ K g n], where [K] covers [1 / (1 - c)]
    for the step and, for the [n < b N] whose quotient [n / b] falls
    below [N], the maximum of [T] below [N] against the maximum of
    [1 / g] below [b N]. The theorem's hypothesis [g = Ω(n^(log_b a +
    ε))] is used only to make [g] eventually positive, so [ε] need not
    be positive here; the regularity condition carries the growth.

    Original, following Lehman, Leighton and Meyer, "Mathematics for
    Computer Science" (revised 2018-06-06), section 22.4.4, Theorem
    22.4.2 (the Master Theorem), case 3, page 1015, read in the
    rendered page. The book states the theorem for [T(n) = a T(n/b) +
    g(n)] and gives no proof. Here the floor of the kernel's division
    is used, as in Complexity/DivideConquer, and [g ≥ 0], [T 0 ≥ 0] are
    stated as hypotheses, as for a cost. Statements only; the proofs are
    written here.

    Contents:
    1. Signs
    2. Case 3

    Layer: Complexity.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Combinatorics Require Import NatDivModLaws.
From Quince.Hierarchy Require Import Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import RealPower.
From Quince.Topology Require Import FilterConstructions.
From Quince.Complexity Require Import Asymptotic DivideConquer.

Local Open Scope hierarchy_scope.

(** * 1. Signs *)

(** With [a, g, T 0 ≥ 0], every [T n] is nonnegative. *)
Lemma master_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : R) (ha : 0 ≤ a) (b : nat) (hb : (2 <= b)%nat) (g T : nat -> R)
  (hg : forall n, 0 ≤ g n) (hT0 : 0 ≤ T 0%nat)
  (hT : forall n, T (S n) = a * T (S n / b)%nat + g (S n)) (n : nat)
  : 0 ≤ T n.
Proof.
  revert n. refine (nat_ind_strong (fun n => _) _). intros n IH.
  destruct n as [| m]; [exact hT0 |].
  rewrite hT.
  pose proof (Rmult_le_pos _ _ ha (IH _ (nat_div_lt_self b (S m) hb _))).
  pose proof (hg (S m)). linarith.
Qed.

(** So [T] is at least its last term. *)
Lemma master_ge `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : R) (ha : 0 ≤ a) (b : nat) (hb : (2 <= b)%nat) (g T : nat -> R)
  (hg : forall n, 0 ≤ g n) (hT0 : 0 ≤ T 0%nat)
  (hT : forall n, T (S n) = a * T (S n / b)%nat + g (S n)) (n : nat)
  : g (S n) ≤ T (S n).
Proof.
  rewrite (hT n).
  pose proof (Rmult_le_pos _ _ ha (master_nonneg a ha b hb g T hg hT0 hT (S n / b)%nat)).
  linarith.
Qed.

(** * 2. Case 3 *)

(** From [N ≥ 1] on, with [g > 0] and the regularity condition there,
    [T n ≤ K g n]. *)
Lemma master_case3_upper `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : R) (ha : 0 ≤ a) (b : nat) (hb : (2 <= b)%nat) (c : R) (hc : c < 1)
  (g T : nat -> R) (hg : forall n, 0 ≤ g n) (hT0 : 0 ≤ T 0%nat)
  (hT : forall n, T (S n) = a * T (S n / b)%nat + g (S n))
  (N : nat) (hN1 : (0 < N)%nat)
  (hN : forall n, (N <= n)%nat -> prod (0 < g n) (a * g (n / b)%nat ≤ c * g n))
  : {K : R & forall n, (N <= n)%nat -> T n ≤ K * g n}.
Proof.
  set (M := fold_range Rmax 0 T N).
  set (S0 := fold_range Rmax 0 (fun n => / g n) (b * N)).
  assert (h1c : 0 < 1 - c) by linarith.
  pose proof (Rinv_pos _ h1c) as hic.
  assert (hM : 0 ≤ a * M) by exact (Rmult_le_pos _ _ ha (fold_range_Rmax_nonneg _ _)).
  assert (hK : 0 ≤ a * M * S0) by exact (Rmult_le_pos _ _ hM (fold_range_Rmax_nonneg _ _)).
  assert (eic : / (1 - c) * (1 - c) = 1) by (cfield_paths; repeat split; positivity).
  exists (1 + / (1 - c) + a * M * S0).
  refine (nat_ind_strong (fun n => _) _). intros n IH hn.
  destruct n as [| m]; [contradiction (not_lt_zero_r _ (lt_lt_leq_trans hN1 hn)) |].
  destruct (hN _ hn) as [hgp hreg].
  rewrite hT.
  pose proof (nat_div_lt_self b (S m) hb _) as hlt.
  destruct (leq_dichotomy N (S m / b)%nat) as [l | l].
  - (* The step: [a T (n / b) ≤ K c g n], and [K (1 - c) ≥ 1]. *)
    pose proof (Rmult_le_compat_l _ _ _ ha (IH _ hlt l)) as h2.
    assert (hK0 : 0 ≤ 1 + / (1 - c) + a * M * S0) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ hK0 hreg) as h4.
    assert (h1K : 0 ≤ 1 + a * M * S0) by linarith.
    pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hgp) (Rmult_le_pos _ _ h1K (Rlt_le_incl _ _ h1c))) as h5.
    assert (e : (1 + / (1 - c) + a * M * S0) * g (S m) - (1 + / (1 - c) + a * M * S0) * (c * g (S m)) - g (S m)
                = g (S m) * ((1 + a * M * S0) * (1 - c)) + g (S m) * (/ (1 - c) * (1 - c) - 1))
      by cring_paths.
    rewrite eic in e.
    assert (e2 : a * ((1 + / (1 - c) + a * M * S0) * g (S m / b)%nat)
                 = (1 + / (1 - c) + a * M * S0) * (a * g (S m / b)%nat)) by cring_paths.
    rewrite e2 in h2.
    assert (e3 : g (S m) * (1 - 1) = 0) by cring_paths.
    rewrite e3 in e.
    linarith.
  - (* Below [N]: [T (n / b) ≤ M], and [1 ≤ g n S0] as [n < b N]. *)
    pose proof (Rmult_le_compat_l _ _ _ ha (fold_range_Rmax_le T N _ l)) as h1.
    change (a * T (S m / b)%nat ≤ a * M) in h1.
    assert (hnb : (S m < b * N)%nat).
    { refine (lt_lt_leq_trans (nat_lt_mul_div_succ b (S m) _) (nat_mul_l_monotone b _)).
      rewrite nat_add_comm. exact l. }
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hgp)
                  (fold_range_Rmax_le (fun n => / g n) _ _ hnb)) as h2.
    assert (e : g (S m) * / g (S m) = 1) by (cfield_paths; repeat split; positivity).
    rewrite e in h2.
    pose proof (Rmult_le_compat_l _ _ _ hM h2) as h3.
    pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hic) (Rlt_le_incl _ _ hgp)) as h4.
    assert (e4 : a * M * (g (S m) * S0) = a * M * S0 * g (S m)) by cring_paths.
    rewrite e4 in h3.
    linarith.
Qed.

(** Case 3 with [g] eventually positive: [T = Θ(g)]. *)
Theorem master_case3_pos `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : R) (ha : 0 < a) (b : nat) (hb : (2 <= b)%nat) (c : R) (hc : c < 1)
  (g T : nat -> R) (hg : forall n, 0 ≤ g n) (hT0 : 0 ≤ T 0%nat)
  (hT : forall n, T (S n) = a * T (S n / b)%nat + g (S n))
  (hpos : eventually (fun n => Build_HProp (0 < g n)))
  (hreg : eventually (fun n => Build_HProp (a * g (n / b)%nat ≤ c * g n)))
  : big_theta T g.
Proof.
  pose proof (Rlt_le_incl _ _ ha) as ha'.
  strip_truncations. destruct hpos as [N1 h1], hreg as [N2 h2].
  assert (hN : forall n, (S (N1 + N2) <= n)%nat -> prod (0 < g n) (a * g (n / b)%nat ≤ c * g n)).
  { intros n hn. split.
    - exact (h1 n (leq_trans _ (leq_trans (leq_succ_r (leq_refl _)) hn))).
    - exact (h2 n (leq_trans _ (leq_trans (leq_succ_r (leq_refl _)) hn))). }
  destruct (master_case3_upper a ha' b hb c hc g T hg hT0 hT (S (N1 + N2)) _ hN) as [K hK].
  split.
  - refine (big_o_intro _ _ K (S (N1 + N2)) (fun n hn => _)).
    rewrite (Rabs_pos_eq _ (master_nonneg a ha' b hb g T hg hT0 hT n)), (Rabs_pos_eq _ (hg n)).
    exact (hK n hn).
  - refine (big_o_intro _ _ 1 1 (fun n hn => _)).
    destruct n as [| m]; [contradiction (not_lt_zero_r _ hn) |].
    rewrite (Rabs_pos_eq _ (hg _)), (Rabs_pos_eq _ (master_nonneg a ha' b hb g T hg hT0 hT _)), Rmult_1_l.
    exact (master_ge a ha' b hb g T hg hT0 hT m).
Qed.

(** Theorem 22.4.2, case 3: [g = Ω(n^(log_b a + ε))] and
    [a g (n / b) ≤ c g n] eventually, for one [c < 1], give
    [T = Θ(g)]. *)
Theorem master_case3 `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : R) (ha : 0 < a) (b : nat) (hb : (2 <= b)%nat) (c : R) (hc : c < 1)
  (g T : nat -> R) (hg : forall n, 0 ≤ g n) (hT0 : 0 ≤ T 0%nat)
  (hT : forall n, T (S n) = a * T (S n / b)%nat + g (S n))
  (eps : R) (hom : big_omega g (fun n => power (INR n) (crit_exp a b + eps)))
  (hreg : eventually (fun n => Build_HProp (a * g (n / b)%nat ≤ c * g n)))
  : big_theta T g.
Proof.
  refine (master_case3_pos a ha b hb c hc g T hg hT0 hT _ hreg).
  strip_truncations. destruct hom as [C e]. strip_truncations. destruct e as [N h].
  refine (tr (S N; fun n hn => _)).
  destruct n as [| m]; [contradiction (not_lt_zero_r _ hn) |].
  pose proof (h (S m) (leq_trans (leq_succ_r (leq_refl N)) hn)) as h1.
  pose proof (power_pos (INR (S m)) (crit_exp a b + eps) (INR_S_pos m)) as h2.
  rewrite (Rabs_pos_eq _ (hg _)), (Rabs_pos_eq _ (Rlt_le_incl _ _ h2)) in h1.
  destruct (Rlt_trichotomy 0 (g (S m))) as [[l | q] | l].
  - exact l.
  - rewrite <- q in h1. assert (e0 : C * 0 = 0) by cring_paths. rewrite e0 in h1.
    contradiction (Rlt_irrefl _ (Rlt_le_trans _ _ _ h2 h1)).
  - pose proof (hg (S m)). linarith.
Qed.
