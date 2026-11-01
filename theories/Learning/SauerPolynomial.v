(** The polynomial form of the Sauer-Shelah lemma. For [0 < d <= m],
    [sum_{i <= d} C(m, i) <= (e m / d)^d]; so a class of VC dimension at
    most [d] has growth at most [(e m / d)^d] at every [m >= d].

    Original, following Shalev-Shwartz and Ben-David, Understanding
    Machine Learning (2014), authors' online copy: Lemma A.5 (p. 420)
    and the second bound of Lemma 6.10 (p. 74). The book proves Lemma
    A.5 by induction on [d] for [d <= m - 2]; here the proof is the
    binomial theorem: with [x = d / m <= 1], [x^d] times the sum is at
    most [sum_{i <= m} C(m, i) x^i = (1 + x)^m <= e^(m x) = e^d], which
    needs only [d <= m].

    Contents:
    1. Lemma A.5
    2. The growth of a class of finite VC dimension

    Layer: Learning.
    Dependencies: Learning VcDimension; Combinatorics PatternCount,
    BinomialCoefficient, Binomial; Reals Axioms, Derived, Ring, Order,
    Inequalities, Sum, Pow; Analysis Exp, ExpPolyDecay, Archimedean;
    Hierarchy Operations, Notations, Monoid, Ring, RangeSum, Power; HoTT
    Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring
  RangeSum Power.
From Quince.Combinatorics Require Import BinomialCoefficient Binomial PatternCount.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Sum Pow
  Archimedean.
From Quince.Analysis Require Import Exp ExpPolyDecay.
From Quince.Learning Require Import VcDimension.

Local Open Scope hierarchy_scope.

(** * 1. Lemma A.5 *)

(** A sum of natural numbers, as a real number. *)
Lemma INR_sum_nat (f : nat -> nat) (n : nat)
  : INR (@sum_range nat nat_add O f n) = sum_range (fun i => INR (f i)) n.
Proof.
  induction n as [| n IH]; [reflexivity |].
  exact (INR_add _ _ @ ap (fun y => y + INR (f n)) IH).
Qed.

Example INR_sum_nat_three
  : INR (@sum_range nat nat_add O (fun i => i) 3) = INR 3
  := idpath.

Lemma pow_le_pow_le_one (x : R) (i k : nat) (h0 : 0 ≤ x) (h1 : x ≤ 1)
  (hik : (i <= k)%nat)
  : pow x k ≤ pow x i.
Proof.
  induction hik as [| k hik IH]; [exact (Rle_refl _) |].
  rewrite pow_S. refine (Rle_trans _ _ _ _ IH).
  refine (Rle_trans _ (1 * pow x k) _ (Rmult_le_compat_r _ _ _ (pow_le _ _ h0) h1) _).
  rewrite Rmult_1_l. exact (Rle_refl _).
Qed.

Lemma INR_pos_lt (d : nat) (hd : (0 < d)%nat) : 0 < INR d.
Proof.
  destruct d as [| d]; [elim (not_lt_zero_r _ hd) | exact (INR_S_pos d)].
Qed.

(** The binomial theorem with second term [1]. *)
Lemma sum_choose_pow (x : R) (m : nat)
  : sum_range (fun i => INR (nat_choose m i) * pow x i) (S m) = pow (x + 1) m.
Proof.
  refine (_ @ (binomial_theorem x (1 : R) m)^).
  2: exact iscommutativemonoid_mult_iscommutativering.
  refine (sum_eq _ _ m (fun i _ => _)).
  unfold binom_term, pow. rewrite INR_of_nat.
  rewrite (pow_1_l (m - i)%nat : npow 1 (m - i) = 1). ring_paths.
Qed.

(** Lemma A.5, for [0 < d <= m]. *)
Theorem sum_choose_le_pow (m d : nat) (hd : (0 < d)%nat) (hm : (d <= m)%nat)
  : INR (@sum_range nat nat_add O (nat_choose m) (S d))
    ≤ pow (exp 1 * INR m / INR d) d.
Proof.
  pose proof (INR_pos_lt d hd) as hd0.
  pose proof (INR_pos_lt m (leq_trans hd hm)) as hm0.
  pose (x := INR d / INR m).
  assert (hx0 : 0 < x) by exact (Rdiv_pos _ _ hd0 hm0).
  assert (hx1 : x ≤ 1).
  { refine (Rle_trans _ (INR m / INR m) _ _ _).
    - exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hm0)) (INR_le d m hm)).
    - refine (Rle_rewrite_r (_ : INR m / INR m = 1) (Rle_refl _)).
      field_paths. exact (Rlt_Req_neq' _ hm0). }
  assert (key : pow x d * INR (@sum_range nat nat_add O (nat_choose m) (S d))
                ≤ pow (exp 1) d).
  { rewrite INR_sum_nat, sum_range_mult_l.
    refine (Rle_trans _ _ _ (sum_range_le _ (fun i => INR (nat_choose m i) * pow x i)
                                (S d) _) _).
    - intros i hi. rewrite (Rmult_comm (pow x d)).
      exact (Rmult_le_compat_l _ _ _ (INR_nonneg _)
               (pow_le_pow_le_one x i d (Rlt_le_incl _ _ hx0) hx1 (leq_pred' hi))).
    - refine (Rle_trans _ _ _ (sum_range_le_length _ _ (S d) (S m) (leq_succ hm)) _).
      { intros i.
        exact (Rmult_le_pos _ _ (INR_nonneg _) (pow_le _ _ (Rlt_le_incl _ _ hx0))). }
      rewrite sum_choose_pow.
      refine (Rle_trans _ (pow (exp x) m) _ _ _).
      + refine (pow_incr _ _ _ _ _).
        * exact (Rlt_le_incl _ _ (Rplus_lt_0_compat _ _ hx0 Rlt_0_1)).
        * rewrite (Rplus_comm x 1). exact (exp_ineq1_le x).
      + rewrite <- exp_nat_mult, <- (exp_nat_mult d 1).
        refine (Rle_rewrite_r (ap exp (_ : INR m * x = INR d * 1)) (Rle_refl _)).
        unfold x. field_paths. exact (Rlt_Req_neq' _ hm0). }
  apply (Rmult_le_reg_r _ _ (pow x d) (pow_lt _ _ hx0)).
  rewrite <- pow_mult_distrib.
  rewrite (Rmult_comm (INR (@sum_range nat nat_add O (nat_choose m) (S d)))).
  refine (Rle_rewrite_r (ap (fun y => pow y d) _) key).
  unfold x. field_paths.
  split; [exact (Rlt_Req_neq' _ hm0) | exact (Rlt_Req_neq' _ hd0)].
Qed.

(** * 2. The growth of a class of finite VC dimension *)

(** The second bound of Lemma 6.10, for [0 < d <= m]. *)
Theorem growth_of_vcdim_pow `{Funext} {I D : Type} (h : I -> D -> Bool)
  (d : nat) (hv : VCdimLe h d) (m : nat) (hd : (0 < d)%nat) (hm : (d <= m)%nat)
  (c : Fin m -> D) (A : (Fin m -> Bool) -> Bool)
  (hA : forall u, A u = true -> realised h c u)
  : INR (npatterns m A) ≤ pow (exp 1 * INR m / INR d) d.
Proof.
  refine (Rle_trans _ _ _ (INR_le _ _ (growth_of_vcdim h d hv m c A hA)) _).
  exact (sum_choose_le_pow m d hd hm).
Qed.
