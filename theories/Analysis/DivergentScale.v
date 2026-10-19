(** Scaling a divergent series. For [gₙ ≥ 0] with [Σ gₙ = ∞], the
    factors [ρₙ = 1 / (1 + Σ_{k≤n} gₖ)] tend to zero while [Σ ρₙ gₙ]
    still diverges (Abel and Dini): on a block where the partial sums
    [G] more than double from [G_m] to [G_n], the scaled terms add at
    least [(G_n - G_m) / (1 + G_n) ≥ 1/2]. So a bound
    [|t| ≤ max (alₙ, (1 + bₙ - gₙ) x)] becomes the bound of Derman and
    Sacks [|t| ≤ max (alₙ', (1 + bₙ) x - gₙ')] with
    [alₙ' = max (alₙ, (1 + bₙ) ρₙ) → 0] and [gₙ' = ρₙ gₙ] still
    divergent. For the scaled forms of Dvoretzky's theorem. Example:
    the factor for the constant series.

    Re-proved from FormalML utils/Sums ([no_best_diverge]; lines
    2495-2531 read) and QLearn/Dvoretzky ([Dvoretzky_DS_scale_prop];
    lines 2296-2361 read; Koundinya Vajjha, Avraham Shinnar, Barry
    Trager, Vasily Pestun, Nathan Fulton; IBM's FormalML project).
    Changes: the factor [ρ] given explicitly from the partial sums
    rather than chosen, so that, along each path of a random series, it
    needs no choice of a sequence for each point; divergence as
    [cv_infty].

    Contents:
    1. A factor keeping a divergent series divergent
    2. The scaled bound
    3. Examples

    Layer: Analysis.
    Dependencies: Sequences, LimitAlgebra, LimitOrder, Series,
    ProductDivergent; Numbers Linarith; Reals Axioms, Ring, Order,
    Inequalities, Abs, Dist, MinMax, Archimedean; Hierarchy Operations,
    Notations, Ring, RangeSum, OrderedRing; HoTT Basics, Types,
    Truncations, Spaces.Nat.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Ring RangeSum OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Dist MinMax Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder Series ProductDivergent.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. A factor keeping a divergent series divergent *)

Section Scale.
  Context (g : nat -> R) (hg0 : forall n, 0 ≤ g n) (hg : cv_infty (sum_range g)).

  Local Notation G := (sum_range g).

  (** The factor [ρₙ = 1 / (1 + Σ_{k≤n} gₖ)]. *)
  Definition scale (n : nat) : R := / (1 + sum_range g (S n)).

  Lemma partial_mono (m n : nat) (h : (m <= n)%nat) : G m ≤ G n.
  Proof.
    induction h as [| n h IH]; [exact (Rle_refl _) |].
    change (G m ≤ G n + g n). pose proof (hg0 n). linarith.
  Qed.

  Lemma partial_nonneg (n : nat) : 0 ≤ G n.
  Proof. exact (partial_mono 0 n (leq_zero_l n)). Qed.

  Lemma scale_pos (n : nat) : 0 < scale n.
  Proof. apply Rinv_pos. pose proof (partial_nonneg (S n)). linarith. Qed.

  Theorem scale_lim : Un_cv scale 0.
  Proof.
    intros eps he. pose proof (hg (/ eps)) as w. strip_truncations. destruct w as [N hN].
    apply tr. exists N. intros n hn. specialize (hN (S n) (leq_succ_r hn)).
    unfold Rdist. assert (e : scale n - 0 = scale n) by ring_paths.
    rewrite e, (Rabs_pos_eq _ (Rlt_le_incl _ _ (scale_pos n))).
    pose proof (Rinv_pos _ he) as ie. pose proof (partial_nonneg (S n)).
    assert (c : / eps < 1 + G (S n)) by linarith.
    pose proof (Rinv_lt_contravar _ _ ie c) as d. unfold scale.
    assert (e2 : / / eps = eps)
      by (field_paths; exact (Logic.conj (Rlt_Req_neq' _ he) (Rlt_Req_neq' _ Rlt_0_1))).
    rewrite e2 in d. exact d.
  Qed.

  Lemma scale_block (m n0 : nat) (n : nat) (hm : (m <= n)%nat) (hn : (n <= n0)%nat)
    : (G n - G m) * / (1 + G n0)
      ≤ sum_range (fun k => scale k * g k) n - sum_range (fun k => scale k * g k) m.
  Proof.
    pose proof (partial_nonneg n0) as q0.
    assert (qp : 0 < 1 + G n0) by linarith. pose proof (Rlt_le_incl _ _ (Rinv_pos _ qp)) as iq.
    revert hn. induction hm as [| n hm IH]; intros hn.
    - assert (e : (G m - G m) * / (1 + G n0) = 0) by ring_paths. rewrite e.
      assert (e' : sum_range (fun k => scale k * g k) m - sum_range (fun k => scale k * g k) m = 0)
        by ring_paths.
      rewrite e'. exact (Rle_refl 0).
    - specialize (IH (leq_trans (leq_succ_r (leq_refl n)) hn)).
      pose proof (partial_mono (S n) n0 hn) as gm. pose proof (partial_nonneg (S n)) as gs.
      assert (sc : / (1 + G n0) ≤ scale n) by (apply Rinv_le_contravar; linarith).
      pose proof (Rmult_le_compat_l _ _ _ (hg0 n) sc) as k.
      change (sum_range (fun k => scale k * g k) (S n))
        with (sum_range (fun k => scale k * g k) n + scale n * g n).
      change (G (S n)) with (G n + g n).
      assert (e : (G n + g n - G m) * / (1 + G n0)
                  = (G n - G m) * / (1 + G n0) + g n * / (1 + G n0)) by ring_paths.
      rewrite e. assert (e2 : g n * scale n = scale n * g n) by ring_paths. rewrite e2 in k. linarith.
  Qed.

  Theorem scale_diverge : cv_infty (sum_range (fun n => scale n * g n)).
  Proof.
    set (H := sum_range (fun n => scale n * g n)).
    assert (hmono : forall m n, (m <= n)%nat -> H m ≤ H n).
    { intros m n h. induction h as [| n h IH]; [exact (Rle_refl _) |].
      change (H m ≤ H n + scale n * g n).
      pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ (scale_pos n)) (hg0 n)). linarith. }
    (* each block on which [G] more than doubles adds at least a half *)
    assert (unb : forall j : nat, merely {n : nat & INR j / 2 ≤ H n}).
    { intros j. induction j as [| j IH].
      - apply tr. exists 0%nat. change (0 / 2 ≤ (0 : R)). linarith.
      - strip_truncations. destruct IH as [n hn]. pose proof (hg (1 + 2 * G n)) as w.
        strip_truncations. destruct w as [N' hN']. apply tr. exists (N' + n)%nat.
        pose proof (hN' (N' + n)%nat (leq_add_r _ _)) as big.
        pose proof (scale_block n (N' + n) (N' + n) (leq_add_l _ _) (leq_refl _)) as bl.
        pose proof (partial_nonneg (N' + n)) as p0.
        set (q := 1 + G (N' + n)%nat) in *. assert (qp : 0 < q) by (unfold q; linarith).
        assert (k : q * / 2 ≤ G (N' + n)%nat - G n) by (unfold q; linarith).
        pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ qp)) k) as k2.
        assert (two : (0 : R) < 1 + 1) by linarith.
        assert (e : q * / 2 * / q = / 2)
          by (field_paths; exact (Logic.conj (Rlt_Req_neq' _ two) (Rlt_Req_neq' _ qp))).
        rewrite e in k2. change (INR (S j)) with (1 + INR j). subst H. linarith. }
    intros M. pose proof (archimedes (2 * M)) as w. strip_truncations. destruct w as [j hj].
    pose proof (unb j) as w. strip_truncations. destruct w as [n hn].
    apply tr. exists n. intros k hk. pose proof (hmono n k hk). linarith.
  Qed.
End Scale.

(** * 2. The scaled bound *)

Lemma scaled_bound (t xa al b gm r : R) (hxa : 0 ≤ xa) (hb : 0 ≤ b) (hgm : 0 ≤ gm) (hr : 0 ≤ r)
  (h : Rabs t ≤ Rmax al ((1 + b - gm) * xa))
  : Rabs t ≤ Rmax (Rmax al ((1 + b) * r)) ((1 + b) * xa - r * gm).
Proof.
  assert (h' : (Rabs t ≤ al) + (Rabs t ≤ (1 + b - gm) * xa)).
  { destruct (Rle_lt_dec al ((1 + b - gm) * xa)) as [d | d].
    - right. rewrite (Rmax_right _ _ d) in h. exact h.
    - left. rewrite (Rmax_left _ _ (Rlt_le_incl _ _ d)) in h. exact h. }
  pose proof (Rmax_l (Rmax al ((1 + b) * r)) ((1 + b) * xa - r * gm)) as m1.
  pose proof (Rmax_r (Rmax al ((1 + b) * r)) ((1 + b) * xa - r * gm)) as m2.
  pose proof (Rmax_l al ((1 + b) * r)) as m3. pose proof (Rmax_r al ((1 + b) * r)) as m4.
  assert (e : (1 + b - gm) * xa = (1 + b) * xa - gm * xa) by ring_paths.
  pose proof (Rmult_le_pos _ _ hgm hxa) as gx.
  destruct h' as [h1 | h1]; [linarith |]. rewrite e in h1.
  (* below [r] the bound is [(1 + b) r], above it [gm xa ≥ r gm] *)
  destruct (Rle_lt_dec r xa) as [c | c].
  - pose proof (Rmult_le_compat_l _ _ _ hgm c) as k.
    assert (e2 : gm * r = r * gm) by ring_paths. rewrite e2 in k. linarith.
  - assert (b1 : 0 ≤ 1 + b) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ b1 (Rlt_le_incl _ _ c)) as k. linarith.
Qed.

Section Scaled.
  Context (al b g : nat -> R) (hal0 : forall n, 0 ≤ al n) (hb0 : forall n, 0 ≤ b n)
    (hg0 : forall n, 0 ≤ g n) (hal : Un_cv al 0) (lb : R) (hb : infinite_sum b lb)
    (hg : cv_infty (sum_range g)).

  Definition scaled_alpha (n : nat) : R := Rmax (al n) ((1 + b n) * scale g n).

  Definition scaled_gamma (n : nat) : R := scale g n * g n.

  Lemma scaled_alpha_nonneg (n : nat) : 0 ≤ scaled_alpha n.
  Proof. exact (Rle_trans _ _ _ (hal0 n) (Rmax_l _ _)). Qed.

  Lemma scaled_gamma_nonneg (n : nat) : 0 ≤ scaled_gamma n.
  Proof. exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (scale_pos g hg0 n)) (hg0 n)). Qed.

  Theorem scaled_alpha_lim : Un_cv scaled_alpha 0.
  Proof.
    assert (c1 : Un_cv (fun n => (1 + b n) * scale g n) 0).
    { pose proof (CV_mult _ _ _ _ (CV_plus _ _ _ _ (Un_cv_const 1) (infinite_sum_cv_0 b lb hb))
                    (scale_lim g hg0 hg)) as c.
      assert (e : (1 + 0) * (0 : R) = 0) by ring_paths. rewrite e in c. exact c. }
    assert (c2 : Un_cv (fun n => al n + (1 + b n) * scale g n) 0).
    { pose proof (CV_plus _ _ _ _ hal c1) as c. assert (e : (0 : R) + 0 = 0) by ring_paths.
      rewrite e in c. exact c. }
    refine (Un_cv_squeeze (fun _ => 0) _ _ _ (Un_cv_const 0) c2 scaled_alpha_nonneg (fun n => _)).
    pose proof (Rmult_le_pos _ _ (ltac:(pose proof (hb0 n); linarith) : 0 ≤ 1 + b n)
                  (Rlt_le_incl _ _ (scale_pos g hg0 n))).
    pose proof (hal0 n). unfold scaled_alpha. apply Rmax_lub; linarith.
  Qed.

  Theorem scaled_gamma_diverge : cv_infty (sum_range scaled_gamma).
  Proof. exact (scale_diverge g hg0 hg). Qed.

  Theorem scaled_step (n : nat) (t xa : R) (hxa : 0 ≤ xa)
    (h : Rabs t ≤ Rmax (al n) ((1 + b n - g n) * xa))
    : Rabs t ≤ Rmax (scaled_alpha n) ((1 + b n) * xa - scaled_gamma n).
  Proof.
    exact (scaled_bound t xa (al n) (b n) (g n) (scale g n) hxa (hb0 n) (hg0 n)
             (Rlt_le_incl _ _ (scale_pos g hg0 n)) h).
  Qed.
End Scaled.

(** * 3. Examples *)

Example scale_ones : scale (fun _ => 1) 0 = / (1 + (0 + 1)) := idpath.

Example scaled_gamma_ones : scaled_gamma (fun _ => 1) 0 = / (1 + (0 + 1)) * 1 := idpath.

Example scaled_alpha_zeros
  : scaled_alpha (fun _ => 0) (fun _ => 0) (fun _ => 1) 0 = Rmax 0 ((1 + 0) * / (1 + (0 + 1)))
  := idpath.
