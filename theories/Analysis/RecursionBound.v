(** The deterministic lemmas behind Dvoretzky's theorem. If a
    non-negative sequence satisfies [Vₙ₊₁ ≤ Gₙ Vₙ + σₙ] with positive
    factors [Gₙ] whose products tend to zero and are bounded over every
    segment, and with non-negative [σₙ] of convergent sum, then [Vₙ]
    tends to zero. The recursion unrolls from any start [m]: [V (k + m)]
    is at most the product of [k] factors from [m] times [V m], plus the
    noise [σⱼ] weighted by the products after it, which is at most the
    bound on the products times the tail of [Σ σ]. Factors at most 1
    bound every segment product by 1; the squared recursion
    [Vₙ₊₁² ≤ Fₙ² Vₙ² + σₙ²] is an instance, and gives [Vₙ → 0].
    Examples: a segment product, the weighted noise of two terms.

    The squared form is the deterministic step of Dvoretzky's section 8,
    Third Berkeley Symposium, 1956, pp. 52-53, (8.3)-(8.6), with [Vₙ²]
    his [E (Xₙ - θ)²] and [Fₙ ≤ 1]; the general form takes as a
    hypothesis the bound on the segment products that he draws from
    (8.2).

    Re-proved from FormalML QLearn/infprod ([Dvoretzky4_0],
    [sum_bound_prod_A], [sum_bound_prod_A_sigma1], [Dvoretzky4_A],
    [Dvoretzky4_A_Vpos], [Dvoretzky4B], [Dvoretzky4B_Vpos]; lines
    724-914 and 1109-1580 read; Koundinya Vajjha, Avraham Shinnar, Barry
    Trager, Vasily Pestun, Nathan Fulton; IBM's FormalML project).
    Changes: the recursion is unrolled from every start [m] rather than
    from 0, so the tail of [Σ σ] and the product from [m] are made small
    in turn, and the maximum of the products over the starting points
    ([max_prod_fun] and its lemmas, lines 724-914) and the bounds
    through it ([Dvoretzky4_8_5] and its variants) are not needed; the
    weighted noise is a recursion on the start ([noise_sum]) rather than
    a sum of products over intervals;
    one theorem for a non-negative sequence, the squared form its
    instance, rather than two parallel proofs; no case on whether
    [Σ σ + V₀] is zero, so no decidable equality of reals; limits as
    [Un_cv] and sums as [infinite_sum].

    Contents:
    1. Products over a segment
    2. Unrolling the recursion
    3. The limit
    4. Factors at most 1, and squares
    5. Examples

    Layer: Analysis.

    Provenance: FormalML; module QLearn/infprod (`Dvoretzky4_0`,
    `sum_bound_prod_A`, `sum_bound_prod_A_sigma1`, `Dvoretzky4_A`,
    `Dvoretzky4_A_Vpos`, `Dvoretzky4B`, `Dvoretzky4B_Vpos`, lines 724-914 and
    1109-1580 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 2035
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations RangeSum OrderedSquares CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra Series AbsoluteSeries
  InfiniteProduct Sqrt.
Local Open Scope hierarchy_scope.

(** * 1. Products over a segment *)

(** The [k] factors [a m], ..., [a (m + k - 1)]. *)
Definition prod_seg (a : nat -> R) (m k : nat) : R := prod_range (fun i => a (i + m)%nat) k.

Lemma prod_seg_S_front `{ua : Univalence} (a : nat -> R) (m k : nat)
  : prod_seg a m (S k) = a m * prod_seg a (S m) k.
Proof.
  induction k as [| k IH].
  - change (1 * a m = a m * 1). cring_paths.
  - change (prod_seg a m (S k) * a (S k + m)%nat = a m * (prod_seg a (S m) k * a (k + S m)%nat)).
    rewrite IH, nat_add_succ_r.
    change (a m * prod_seg a (S m) k * a (S (k + m)) = a m * (prod_seg a (S m) k * a (S (k + m)))).
    cring_paths.
Qed.

Lemma prod_seg_nonneg `{ua : Univalence}
    (a : nat -> R) (h : forall k, 0 ≤ a k) (m k : nat) : 0 ≤ prod_seg a m k.
Proof. exact (prod_range_nonneg _ (fun i => h _) k). Qed.

Lemma prod_seg_le_1 `{ua : Univalence}
    (a : nat -> R) (h0 : forall k, 0 ≤ a k) (h1 : forall k, a k ≤ 1) (m k : nat)
  : prod_seg a m k ≤ 1.
Proof. exact (prod_range_le_1 _ (fun i => h0 _) (fun i => h1 _) k). Qed.

(** * 2. Unrolling the recursion *)

(** The noise [σ m], ..., [σ (m + k - 1)], each weighted by the product
    of the factors after it. *)
Fixpoint noise_sum (G s : nat -> R) (m k : nat) : R :=
  match k with
  | O => 0
  | S k => s m * prod_seg G (S m) k + noise_sum G s (S m) k
  end.

Section Unroll.
  Context (G s V : nat -> R) (hG : forall n, 0 ≤ G n)
    (hV : forall n, V (S n) ≤ G n * V n + s n).

  Lemma recursion_unroll `{ua : Univalence}
      (k m : nat) : V (k + m)%nat ≤ prod_seg G m k * V m + noise_sum G s m k.
  Proof.
    induction k as [| k IH] in m |- *.
    - change (V m ≤ 1 * V m + 0). refine (Rle_rewrite_r _ (Rle_refl _)). cring_paths.
    - pose proof (IH (S m)) as h. rewrite nat_add_succ_r in h.
      pose proof (prod_seg_nonneg G hG (S m) k) as p.
      refine (Rle_trans _ _ _ h _). rewrite prod_seg_S_front.
      refine (Rle_rewrite_r _ (Rplus_le_compat_r _ _ _ (Rmult_le_compat_l _ _ _ p (hV m)))).
      change (noise_sum G s m (S k)) with (s m * prod_seg G (S m) k + noise_sum G s (S m) k).
      cring_paths.
  Qed.
End Unroll.

(** With the segment products at most [A], the weighted noise is at most
    [A] times the tail of the sum. *)
Lemma noise_sum_le `{ua : Univalence} (G s : nat -> R) (A : R) (hs : forall n, 0 ≤ s n)
  (hA : forall m k, prod_seg G m k ≤ A) (m k : nat)
  : noise_sum G s m k ≤ A * (sum_range s (k + m) - sum_range s m).
Proof.
  induction k as [| k IH] in m |- *.
  - change (0 ≤ A * (sum_range s m - sum_range s m)).
    refine (Rle_rewrite_r _ (Rle_refl 0)). cring_paths.
  - change (s m * prod_seg G (S m) k + noise_sum G s (S m) k
            ≤ A * (sum_range s (S (k + m)) - sum_range s m)).
    pose proof (IH (S m)) as h. rewrite nat_add_succ_r in h.
    pose proof (Rmult_le_compat_l _ _ _ (hs m) (hA (S m) k)) as q.
    change (sum_range s (S m)) with (sum_range s m + s m) in h.
    change (sum_range s (S (k + m))) with (sum_range s (k + m) + s (k + m)%nat) in h |- *.
    refine (Rle_rewrite_r _ (Rplus_le_compat _ _ _ _ q h)). cring_paths.
Qed.

(** * 3. The limit *)

Section Limit.

  (** From [m] on, [V] is at most the product from [m] times [V m], plus
      [A] times the tail of the sum. *)
  Lemma recursion_tail_bound `{ua : Univalence}
      (G s V : nat -> R) (A : R) (hG : forall n, 0 < G n) (hs : forall n, 0 ≤ s n)
      (hA : forall m k, prod_seg G m k ≤ A) (hV : forall n, V (S n) ≤ G n * V n + s n) (m k : nat)
    : V (k + m)%nat ≤ prod_seg G m k * V m + A * (sum_range s (k + m) - sum_range s m).
  Proof.
    refine (Rle_trans _ _ _ (recursion_unroll G s V (fun n => Rlt_le_incl _ _ (hG n)) hV k m) _).
    exact (Rplus_le_compat_l _ _ _ (noise_sum_le G s A hs hA m k)).
  Qed.

  (** A small product from [m] and a small tail make [V] small. *)
  Lemma recursion_tail_small `{lem : ExcludedMiddle} `{ua : Univalence}
      (G s V : nat -> R) (A : R) (hG : forall n, 0 < G n) (hs : forall n, 0 ≤ s n)
      (hV0 : forall n, 0 ≤ V n) (hA : forall m k, prod_seg G m k ≤ A)
      (hV : forall n, V (S n) ≤ G n * V n + s n) (e : R) (m k : nat) (hA1 : 0 < A)
    (h1 : prod_seg G m k < e / 2 / (V m + 1))
    (h2 : Rabs (sum_range s (k + m) - sum_range s m) < e / 2 / A)
    : V (k + m)%nat < e.
  Proof.
    pose proof (recursion_tail_bound G s V A hG hs hA hV m k) as hb.
    pose proof (prod_seg_nonneg G (fun n => Rlt_le_incl _ _ (hG n)) m k) as hp0.
    pose proof (hV0 m) as hv.
    assert (hm : 0 < V m + 1) by linarith. assert (hm' : V m ≤ V m + 1) by linarith.
    pose proof (Rmult_bound_lt _ _ _ _ hm hm' hp0 h1) as h3.
    pose proof (Rmult_bound_lt A _ _ _ hA1 (Rle_refl _) (Rabs_pos _) h2) as h4.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hA1)
                  (Rle_abs (sum_range s (k + m) - sum_range s m))) as h5.
    rewrite (Rmult_comm (prod_seg G m k)) in hb.
    pose proof (Rhalf_sum e). linarith.
  Qed.

  Theorem recursion_lim_0 `{lem : ExcludedMiddle} `{ua : Univalence}
      (G s V : nat -> R) (A l : R) (hG : forall n, 0 < G n) (hs : forall n, 0 ≤ s n)
      (hV0 : forall n, 0 ≤ V n) (hA : forall m k, prod_seg G m k ≤ A)
      (hV : forall n, V (S n) ≤ G n * V n + s n) (hP : Un_cv (prod_range G) 0)
      (hsum : infinite_sum s l) : Un_cv V 0.
  Proof.
    intros e he.
    pose proof (Rlt_le_trans _ _ _ Rlt_0_1 (hA 0%nat 0%nat)) as hA1.
    pose proof (Rhalf_pos e he) as he2.
    pose proof (cv_cauchy _ _ hsum (e / 2 / A) (Rdiv_pos _ _ he2 hA1)) as hc.
    strip_truncations. destruct hc as [N hN].
    assert (hm : 0 < V (S N) + 1) by (pose proof (hV0 (S N)); linarith).
    pose proof (prod_lim_tail G hG hP (S N) _ (Rdiv_pos _ _ he2 hm)) as hp.
    strip_truncations. destruct hp as [K hK].
    apply tr. exists (K + S N)%nat. intros n hn.
    rewrite <- (nat_add_sub_l_cancel (leq_trans (leq_add_l (S N) K) hn)).
    rewrite Rdist_0_r, Rabs_pos_eq by exact (hV0 _).
    refine (recursion_tail_small G s V A hG hs hV0 hA hV e (S N) _ hA1 _ _).
    - pose proof (hK _ (leq_moveL_nV (S N) hn)) as h1. rewrite Rdist_0_r in h1.
      exact (Rle_lt_trans _ _ _ (Rle_abs _) h1).
    - rewrite nat_add_succ_r. exact (hN (n - S N + N)%nat N (leq_add_l N _) (leq_refl N)).
  Qed.
End Limit.

(** * 4. Factors at most 1, and squares *)

Theorem recursion_lim_0_le_1 `{lem : ExcludedMiddle} `{ua : Univalence}
    (G s V : nat -> R) (l : R) (hG : forall n, 0 < G n)
  (hG1 : forall n, G n ≤ 1) (hs : forall n, 0 ≤ s n) (hV0 : forall n, 0 ≤ V n)
  (hV : forall n, V (S n) ≤ G n * V n + s n) (hP : Un_cv (prod_range G) 0)
  (hsum : infinite_sum s l)
  : Un_cv V 0.
Proof.
  refine (recursion_lim_0 G s V 1 l hG hs hV0 _ hV hP hsum).
  exact (prod_seg_le_1 G (fun n => Rlt_le_incl _ _ (hG n)) hG1).
Qed.

(** A sequence whose squares tend to zero tends to zero. *)
Lemma sqr_lim_0 `{lem : ExcludedMiddle} `{ua : Univalence}
    (u : nat -> R) (h : Un_cv (fun n => u n * u n) 0) : Un_cv u 0.
Proof.
  intros e he. refine (Trunc_functor (-1) _ (h (e * e) (Rmult_lt_0_compat _ _ he he))).
  intros [N hN]. exists N. intros n hn.
  rewrite Rdist_0_r. apply (abs_lt_of_sqr_lt _ _ he).
  pose proof (hN n hn) as k. rewrite Rdist_0_r in k.
  exact (Rle_lt_trans _ _ _ (Rle_abs _) k).
Qed.

(** The squared recursion [Vₙ₊₁² ≤ Fₙ² Vₙ² + σₙ²], with [0 < Fₙ ≤ 1],
    [∏ Fₙ → 0] and [Σ σₙ²] convergent. *)
Section Squares.

  Theorem recursion_sqr_lim_0 `{lem : ExcludedMiddle} `{ua : Univalence}
      (F sigma V : nat -> R) (l : R) (hF : forall n, 0 < F n) (hF1 : forall n, F n ≤ 1)
      (hV : forall n, V (S n) * V (S n) ≤ (F n * F n) * (V n * V n) + sigma n * sigma n)
      (hP : Un_cv (prod_range F) 0) (hsum : infinite_sum (fun n => sigma n * sigma n) l)
      : Un_cv (fun n => V n * V n) 0.
  Proof.
    refine (recursion_lim_0_le_1 (fun n => F n * F n) _ _ l (fun n => Rmult_lt_0_compat _ _ (hF n) (hF n))
              (fun n => _) (fun n => Rle_0_sqr _) (fun n => Rle_0_sqr _) hV (prod_lim_sqr F hP) hsum).
    pose proof (Rlt_le_incl _ _ (hF n)) as h0.
    refine (Rle_rewrite_r _ (mult_le_both _ _ _ _ h0 h0 (hF1 n) (hF1 n))). cring_paths.
  Qed.

  Theorem recursion_sqr_root_lim_0 `{lem : ExcludedMiddle} `{ua : Univalence}
      (F sigma V : nat -> R) (l : R) (hF : forall n, 0 < F n) (hF1 : forall n, F n ≤ 1)
      (hV : forall n, V (S n) * V (S n) ≤ (F n * F n) * (V n * V n) + sigma n * sigma n)
      (hP : Un_cv (prod_range F) 0) (hsum : infinite_sum (fun n => sigma n * sigma n) l)
      : Un_cv V 0.
  Proof. exact (sqr_lim_0 V (recursion_sqr_lim_0 F sigma V l hF hF1 hV hP hsum)). Qed.
End Squares.

(** * 5. Examples *)

Example prod_seg_two `{ua : Univalence} (a : nat -> R) : prod_seg a 1 2 = a 1%nat * a 2%nat.
Proof. cbn. cring_paths. Qed.

Example noise_sum_one `{ua : Univalence} (G s : nat -> R) : noise_sum G s 3 1 = s 3%nat.
Proof. cbn. cring_paths. Qed.

Example noise_sum_two `{ua : Univalence}
    (G s : nat -> R) : noise_sum G s 0 2 = s 0%nat * G 1%nat + s 1%nat.
Proof. cbn. cring_paths. Qed.
