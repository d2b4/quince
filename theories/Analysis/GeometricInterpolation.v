(** Interpolation between geometric indices. If [T] is non-decreasing
    and non-negative, and for every [j] the ratios [T kₙ / kₙ] along the
    indices [kₙ = index j n] (GeometricIndices) tend to [μ ≥ 0], then
    [T (m + 1) / (m + 1) → μ]. For [kₙ ≤ m + 1 < kₙ₊₁] and [n ≥ j],
    [kₙ₊₁ ≤ γ kₙ] with [γ = 1 + 2/(j + 1)], so the ratio at [m + 1] lies
    between [a / γ] and [γ b], with [a] and [b] the ratios at [kₙ] and
    [kₙ₊₁]; as [j] grows [γ → 1]. This is the last step of Etemadi's
    strong law of large numbers.

    Original; Durrett, *Probability: Theory and Examples*, section 2.4
    (proof of Theorem 2.4.1), for the argument.

    Layer: Analysis.
    Dependencies: Analysis GeometricIndices, SquareSums, Sequences;
    Numbers Linarith; Reals Axioms, Ring, Order, Inequalities, Abs,
    Archimedean, Dist; Hierarchy Operations, Notations, Orders, Monoid,
    Ring, OrderedRing; HoTT Basics, Types, Truncations.Core,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Archimedean Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences SquareSums GeometricIndices.

Local Open Scope hierarchy_scope.

#[local] Instance issemiring_R : IsSemiRing R := issemiring_isring.

(** Past [n = j], consecutive indices differ by a factor at most [γ]. *)
Lemma index_step_le (j n : nat) (hn : (j <= n)%nat)
  : INR (index j (S n)) ≤ (1 + 2 * / INR (S j)) * INR (index j n).
Proof.
  pose proof (index_upper j n) as u. unfold ratio in u.
  pose proof (index_pos j n) as pk.
  pose proof (Rinv_pos _ (INR_S_pos j)) as pq.
  assert (one : 1 ≤ INR (index j n) * / INR (S j)).
  { assert (e : INR (S j) * / INR (S j) = 1) by (field_paths; exact (Rlt_Req_neq' _ (INR_S_pos j))).
    rewrite <- e. refine (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pq) (INR_le _ _ _)).
    exact (leq_trans (leq_succ hn) (index_ge j n)). }
  set (k := INR (index j n)) in *. set (q := / INR (S j)) in *.
  assert (e1 : (1 + q) * k + 1 = k + k * q + 1) by ring_paths.
  assert (e2 : (1 + 2 * q) * k = k + k * q + k * q) by ring_paths.
  rewrite e1 in u. rewrite e2. set (p := k * q) in *. clearbody p. linarith.
Qed.

(** A subsequence of indices past [n + 1] inherits the limit. *)
Lemma Un_cv_index (u : nat -> R) (l : R) (s : nat -> nat) (hs : forall n, (S n <= s n)%nat)
  (h : Un_cv (fun n => u (S n)) l)
  : Un_cv (fun n => u (s n)) l.
Proof.
  intros eps pe. pose proof (h eps pe) as w. strip_truncations. destruct w as [N hN].
  apply tr. exists N. intros n hn. generalize (hs n). generalize (s n). intros [| p] hp.
  - destruct (not_lt_zero_r _ hp).
  - exact (hN p (leq_trans hn (leq_pred' hp))).
Qed.

Theorem geometric_interpolation (T : nat -> R) (hT : forall n m, (n <= m)%nat -> T n ≤ T m)
  (T0 : forall n, 0 ≤ T n) (mu : R) (pmu : 0 ≤ mu)
  (h : forall j, Un_cv (fun n => T (index j n) * / INR (index j n)) mu)
  : Un_cv (fun m => T (S m) * / INR (S m)) mu.
Proof.
  intros eps pe.
  assert (p1 : 0 < mu + 1) by (pose proof Rlt_0_1; linarith).
  assert (eight : 0 < 4 + 4) by (pose proof Rlt_0_1; linarith).
  set (d := eps * / (4 + 4)).
  assert (pd : 0 < d) by exact (Rmult_lt_0_compat _ _ pe (Rinv_pos _ eight)).
  assert (ed : eps = (4 + 4) * d).
  { unfold d. clear - eight. generalize dependent (4 + 4). intros c pc.
    field_paths. exact (Rlt_Req_neq' _ pc). }
  clearbody d.
  (* [j] with [μ / (j + 1) < d], then [N] past which the ratios along [index j] are [d]-close *)
  pose proof (archimedes_inv _ (Rmult_lt_0_compat _ _ pd (Rinv_pos _ p1))) as w.
  strip_truncations. destruct w as [j hj].
  pose proof (h j d pd) as w. strip_truncations. destruct w as [N hN].
  apply tr. exists (index j (j + N)). intros m hm.
  destruct (index_bracket j m) as [n [l1 l2]].
  assert (hn : (j + N <= n)%nat).
  { destruct (dec (j + N <= n)%nat) as [z | z]; [exact z |].
    pose proof (index_mono j (S n) (j + N) (fst lt_iff_not_geq z)) as q.
    destruct (lt_irrefl _ (leq_trans l2 (leq_trans q (leq_succ_r hm)))). }
  pose proof (index_pos j n) as pK0. pose proof (index_pos j (S n)) as pK1.
  pose proof (INR_S_pos m) as ps.
  assert (k0s : INR (index j n) ≤ INR (S m)) by exact (INR_le _ _ l1).
  assert (sk1 : INR (S m) ≤ INR (index j (S n)))
    by exact (INR_le _ _ (leq_trans (leq_succ_r (leq_refl _)) l2)).
  pose proof (index_step_le j n (leq_trans (leq_add_r j N) hn)) as k1k0.
  pose proof (hT _ _ l1) as t0. pose proof (hT _ _ (leq_trans (leq_succ_r (leq_refl _)) l2)) as t1.
  assert (hNn : (N <= n)%nat)
    by exact (leq_trans (transport (fun w => (N <= w)%nat) (nat_add_comm N j) (leq_add_r N j)) hn).
  pose proof (hN n hNn) as ha. pose proof (hN (S n) (leq_succ_r hNn)) as hb.
  pose proof (Rinv_pos _ (INR_S_pos j)) as pq.
  set (q := / INR (S j)) in *.
  set (a := T (index j n) / INR (index j n)) in *.
  set (b := T (index j (S n)) / INR (index j (S n))) in *.
  assert (ea : T (index j n) = a * INR (index j n))
    by (unfold a; field_paths; exact (Rlt_Req_neq' _ pK0)).
  assert (eb : T (index j (S n)) = b * INR (index j (S n)))
    by (unfold b; field_paths; exact (Rlt_Req_neq' _ pK1)).
  assert (a0 : 0 ≤ a) by exact (Rmult_le_pos _ _ (T0 _) (Rlt_le_incl _ _ (Rinv_pos _ pK0))).
  assert (b0 : 0 ≤ b) by exact (Rmult_le_pos _ _ (T0 _) (Rlt_le_incl _ _ (Rinv_pos _ pK1))).
  assert (g0 : 0 ≤ 1 + 2 * q) by (pose proof Rlt_0_1; linarith).
  (* [T (m + 1) ≤ γ b (m + 1)] and [a (m + 1) ≤ γ T (m + 1)] *)
  assert (up : T (S m) ≤ (b * (1 + 2 * q)) * INR (S m)).
  { rewrite eb in t1.
    refine (Rle_trans _ _ _ t1 (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ b0 k1k0) _)).
    refine (transport (fun z => z ≤ _) (Rmult_assoc _ _ _)^
              (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ b0 g0) k0s)). }
  assert (low : a * INR (S m) ≤ (1 + 2 * q) * T (S m)).
  { refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ a0 sk1)
              (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ a0 k1k0) _)).
    refine (transport (fun z => z ≤ _) _ (Rmult_le_compat_l _ _ _ g0 t0)).
    rewrite ea. ring_paths. }
  set (y := T (S m) / INR (S m)).
  assert (yup : y ≤ b * (1 + 2 * q)).
  { refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ ps)) up)
              (transport (fun z => _ ≤ z) _ (Rle_refl _))).
    field_paths. exact (Rlt_Req_neq' _ ps). }
  assert (ylow : a ≤ (1 + 2 * q) * y).
  { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ ps)) low) as w.
    assert (e1 : a * INR (S m) * / INR (S m) = a) by (field_paths; exact (Rlt_Req_neq' _ ps)).
    assert (e2 : (1 + 2 * q) * T (S m) * / INR (S m) = (1 + 2 * q) * y)
      by (unfold y; field_paths; exact (Rlt_Req_neq' _ ps)).
    rewrite e1, e2 in w. exact w. }
  clearbody y a b. clear up low.
  pose proof (Rabs_def2 _ _ ha) as [ha1 ha2]. pose proof (Rabs_def2 _ _ hb) as [hb1 hb2].
  (* the products with [q = 1/(j + 1)] *)
  assert (q1 : q ≤ 1).
  { pose proof (INR_S_pos j) as pj.
    assert (e : q * INR (S j) = 1) by (unfold q; field_paths; exact (Rlt_Req_neq' _ pj)).
    assert (j1 : 1 ≤ INR (S j)) by (change (1 ≤ 1 + INR j); pose proof (INR_nonneg j); linarith).
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pq) j1) as w. rewrite e in w.
    assert (z : q * 1 = q) by ring_paths. rewrite z in w. exact w. }
  assert (Q3 : q * mu < d).
  { pose proof (Rmult_lt_compat_r _ _ _ p1 hj) as w.
    assert (z : d / (mu + 1) * (mu + 1) = d) by (field_paths; exact (Rlt_Req_neq' _ p1)).
    rewrite z in w. assert (z' : q * (mu + 1) = q * mu + q) by ring_paths. rewrite z' in w.
    linarith. }
  assert (Q1 : q * b ≤ q * mu + q * d).
  { assert (z : q * (mu + d) = q * mu + q * d) by ring_paths. rewrite <- z.
    refine (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pq) _). linarith. }
  assert (Q4 : q * d ≤ d).
  { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pd) q1) as w.
    assert (z : 1 * d = d) by ring_paths. rewrite z in w. exact w. }
  assert (e1 : b * (1 + 2 * q) = b + 2 * (q * b)) by ring_paths. rewrite e1 in yup.
  assert (e2 : (1 + 2 * q) * y = y + 2 * (q * y)) by ring_paths. rewrite e2 in ylow.
  assert (lowb : mu - y < eps).
  { destruct (Rle_lt_dec mu y) as [l | l]; [linarith |].
    assert (Q2 : q * y ≤ q * mu)
      by exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pq) (Rlt_le_incl _ _ l)).
    clear e1 e2. set (u := q * y) in *. set (v := q * mu) in *. clearbody u v.
    rewrite ed. clear - ylow ha2 Q2 Q3 pd. linarith. }
  unfold Rdist. rewrite ed. apply Rabs_def1; [| clear - lowb ed; rewrite ed in lowb; linarith].
  clear e1 e2. set (u := q * b) in *. set (v := q * mu) in *. set (w := q * d) in *.
  clearbody u v w. clear - yup hb1 Q1 Q3 Q4 pd. linarith.
Qed.
