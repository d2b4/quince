(** The Cauchy product of two series: its [n]-th term is
    [sum_(k ≤ n) a k b (n - k)]. Its partial sums are the
    [sum_(i ≤ N) a i B_(N - i)], with [B] the partial sums of [b], so
    the product of the partial sums exceeds them by
    [sum_(i ≤ N) a i (B_N - B_(N - i))]. Mertens' theorem: if [sum a]
    converges absolutely and [sum b] converges, that defect tends to
    zero, and the Cauchy product converges to the product of the sums.
    The defect is split at an index [M] past which the absolute values
    of [a] sum to little; below [M], [B_N - B_(N - i)] is small.

    Original; Rocq Stdlib's Cauchy_prod.v and PartSum.v ([cauchy_finite],
    [cv_cauchy_2]) gave the statement list only.

    Contents:
    1. The reindexing
    2. The defect
    3. Mertens' theorem

    Layer: Analysis.
    Dependencies: AbsoluteSeries; Reals Axioms, Ring, Order,
    Inequalities, Abs, AbsTriangle, Dist, Sum; Analysis Sequences,
    LimitAlgebra, CauchyComplete, Series; Hierarchy Operations,
    Notations, RangeSum; HoTT Basics, Types, Truncations, Spaces.Nat.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle Dist Sum.
From Quince.Analysis Require Import Sequences LimitAlgebra CauchyComplete Series
  AbsoluteSeries.
Local Open Scope hierarchy_scope.

Section Product.

  Context (a b : nat -> R).

  (** * 1. The reindexing *)

  Definition cauchy_coef (n : nat) : R := sum_f_R0 (fun k => a k * b (n - k)%nat) n.

  Lemma cauchy_reindex (N : nat)
    : sum_f_R0 cauchy_coef N = sum_f_R0 (fun i => a i * sum_f_R0 b (N - i)%nat) N.
  Proof.
    induction N as [| N IH].
    - unfold cauchy_coef. cbn. ring_paths.
    - change (sum_f_R0 cauchy_coef N + cauchy_coef (S N)
              = sum_f_R0 (fun i => a i * sum_f_R0 b (S N - i)%nat) N
                + a (S N) * sum_f_R0 b (S N - S N)%nat).
      assert (e : forall i, (i <= N)%nat -> a i * sum_f_R0 b (S N - i)%nat
                    = a i * sum_f_R0 b (N - i)%nat + a i * b (S N - i)%nat).
      { intros i p. rewrite (nat_sub_succ_l N i p).
        change (sum_f_R0 b (S (N - i))) with (sum_f_R0 b (N - i) + b (S (N - i))).
        rewrite <- (nat_sub_succ_l N i p). ring_paths. }
      rewrite (sum_eq _ _ N e), plus_sum, IH, nat_sub_cancel.
      unfold cauchy_coef.
      change (sum_f_R0 (fun k => a k * b (S N - k)%nat) (S N))
        with (sum_f_R0 (fun k => a k * b (S N - k)%nat) N + a (S N) * b (S N - S N)%nat).
      rewrite nat_sub_cancel. change (sum_f_R0 b O) with (0 + b O). ring_paths.
  Qed.

  (** * 2. The defect *)

  Definition cauchy_defect (N : nat) : R
    := sum_f_R0 a N * sum_f_R0 b N - sum_f_R0 cauchy_coef N.

  Lemma cauchy_defect_sum (N : nat)
    : cauchy_defect N
      = sum_f_R0 (fun i => a i * (sum_f_R0 b N - sum_f_R0 b (N - i)%nat)) N.
  Proof.
    unfold cauchy_defect. rewrite cauchy_reindex.
    rewrite (sum_eq (fun i => a i * (sum_f_R0 b N - sum_f_R0 b (N - i)%nat))
               (fun i => a i * sum_f_R0 b N - a i * sum_f_R0 b (N - i)%nat) N
               (fun i _ => ltac:(ring_paths))).
    rewrite minus_sum, <- (scal_sum a N (sum_f_R0 b N)). ring_paths.
  Qed.

  (** * 3. Mertens' theorem *)

  Lemma Rabs_minus_le (x y : R) : Rabs (x - y) ≤ Rabs x + Rabs y.
  Proof. refine (Rle_rewrite_r _ (Rabs_triang x (- y))). rewrite Rabs_Ropp. reflexivity. Qed.

  Lemma Rplus_le_lt_compat (x y z w : R) : x ≤ y -> z < w -> x + z < y + w.
  Proof.
    intros h1 h2. refine (Rlt_rewrite_l (Rplus_comm _ _) (Rlt_rewrite_r (Rplus_comm _ _) _)).
    exact (Rplus_lt_le_compat _ _ _ _ h2 h1).
  Qed.

  Lemma block_sum_scal (f : nat -> R) (c : R) (M k : nat)
    : block_sum (fun i => f i * c) M k = block_sum f M k * c.
  Proof.
    induction k as [| k IH].
    - change (0 = 0 * c). ring_paths.
    - change (block_sum (fun i => f i * c) M k + f (S (M + k)) * c
              = (block_sum f M k + f (S (M + k))) * c).
      rewrite IH. ring_paths.
  Qed.

  Context (A' A B : R) (ha : infinite_sum (fun i => Rabs (a i)) A')
    (ha2 : infinite_sum a A) (hb : infinite_sum b B).

  Lemma cauchy_defect_cv : Un_cv cauchy_defect 0.
  Proof.
    intros eps he.
    pose proof (Rhalf_pos _ he) as he2. set (e2 := eps / 2) in *.
    pose proof (Un_cv_bounded _ _ ha) as hP. pose proof (Un_cv_bounded _ _ hb) as hK.
    strip_truncations. destruct hP as [P [P0 hP]], hK as [K [K0 hK]].
    pose proof (Rmult_lt_0_compat _ _ Rlt_0_2 K0) as K2.
    pose proof (cv_cauchy _ _ ha (e2 / (2 * K)) (Rdiv_pos _ _ he2 K2)) as hM.
    pose proof (cv_cauchy _ _ hb (e2 / P) (Rdiv_pos _ _ he2 P0)) as hN.
    strip_truncations. destruct hM as [M hM], hN as [N0 hN].
    apply tr. exists (N0 + M)%nat. intros n hn.
    pose proof (leq_trans (leq_add_l M N0) hn) as Mn.
    set (g := fun i => a i * (sum_f_R0 b n - sum_f_R0 b (n - i)%nat)).
    rewrite Rdist_0_r, cauchy_defect_sum. change (sum_f_R0 (fun i => g i) n) with (sum_f_R0 g n).
    rewrite <- (ap (sum_f_R0 g) (nat_add_sub_r_cancel Mn)), sum_f_R0_block.
    refine (Rle_lt_trans _ _ _ (Rabs_triang _ _) _).
    refine (Rlt_rewrite_r (Rhalf_sum eps) (Rplus_le_lt_compat _ _ _ _ _ _)).
    - refine (Rle_trans _ _ _ (Rabs_sum_range_le g (S M)) _).
      refine (Rle_trans _ _ _ (sum_Rle _ (fun i => Rabs (a i) * (e2 / P)) M (fun i p => _)) _).
      + unfold g. rewrite Rabs_mult.
        refine (Rmult_le_compat_l _ _ _ (Rabs_pos _) (Rlt_le_incl _ _ (hN _ _ _ _))).
        * exact (leq_trans (leq_add_r N0 M) hn).
        * exact (leq_trans (leq_moveL_nV M hn) (nat_sub_monotone_r n p)).
      + rewrite <- scal_sum.
        refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rdiv_pos _ _ he2 P0))
                                   (Rle_trans _ _ _ (Rle_abs _) (hP M)))).
        unfold e2. field_paths. split; [exact (Rlt_Req_neq' _ Rlt_0_2) | exact (Rlt_Req_neq' _ P0)].
    - refine (Rle_lt_trans _ _ _ (Rabs_sum_range_le _ (n - M)%nat) _).
      refine (Rle_lt_trans _ _ _ (sum_range_Rle _ (fun i => Rabs (a (S (M + i))) * (2 * K))
                                    (n - M)%nat (fun i => _)) _).
      + rewrite Rabs_mult. refine (Rmult_le_compat_l _ _ _ (Rabs_pos _) _).
        refine (Rle_trans _ _ _ (Rabs_minus_le _ _) _).
        refine (Rle_rewrite_r _ (Rplus_le_compat _ _ _ _ (hK n) (hK _))). ring_paths.
      + change (sum_range (fun i => Rabs (a (S (M + i))) * (2 * K)) (n - M)%nat)
          with (block_sum (fun i => Rabs (a i) * (2 * K)) M (n - M)%nat).
        rewrite block_sum_scal.
        pose proof (sum_f_R0_block (fun i => Rabs (a i)) M (n - M)%nat) as eb.
        rewrite (nat_add_sub_r_cancel Mn) in eb.
        pose proof (hM n M Mn (leq_refl M)) as dM.
        assert (bl : block_sum (fun i => Rabs (a i)) M (n - M)%nat < e2 / (2 * K)).
        { refine (Rle_lt_trans _ _ _ _ dM). unfold Rdist. rewrite eb.
          refine (Rle_rewrite_r _ (Rle_abs (block_sum (fun i => Rabs (a i)) M (n - M)%nat))).
          apply ap. ring_paths. }
        refine (Rlt_rewrite_r _ (Rmult_lt_compat_r _ _ _ K2 bl)).
        unfold e2. field_paths. split; [exact (Rlt_Req_neq' _ Rlt_0_2) | exact (Rlt_Req_neq' _ K0)].
  Qed.

  Theorem cauchy_product : infinite_sum cauchy_coef (A * B).
  Proof.
    pose proof (CV_minus _ _ _ _ (CV_mult _ _ _ _ ha2 hb) cauchy_defect_cv) as h.
    refine (transport (Un_cv _) (ltac:(ring_paths) : A * B - 0 = A * B)
              (Un_cv_ext _ _ _ (fun N => _) h)).
    unfold cauchy_defect. ring_paths.
  Qed.

End Product.

Example cauchy_coef_1 (a b : nat -> R)
  : cauchy_coef a b 1%nat = 0 + a O * b 1%nat + a 1%nat * b O := idpath.
