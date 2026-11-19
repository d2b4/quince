(** Uniform convergence on a closed interval. A sequence of functions
    converges uniformly to [f] on [[lo, hi]] when one index serves every
    point of the interval. A uniform limit of functions continuous at an
    interior point is continuous there: the usual three-term estimate.
    The Weierstrass M-test: if [|f_k x| ≤ M k] on the interval and
    [sum M] converges, the partial sums of [sum f_k x] converge
    uniformly to the pointwise sum, the tail of [M] bounding every
    tail.

    Original; Rocq Stdlib's PSeries_reg.v ([CVU], [CVU_continuity], and
    [CVN_CVU] for the M-test) gave the statement list only.

    Contents:
    1. Uniform convergence
    2. Continuity of uniform limits
    3. Partial sums below the limit; the M-test

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax Abs Dist Sum.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder Series FunctionLimits
  Continuity Rolle AbsoluteSeries.
Local Open Scope hierarchy_scope.

(** * 1. Uniform convergence *)

Definition cvu `{lem : ExcludedMiddle} `{ua : Univalence}
  (fn : nat -> R -> R) (f : R -> R) (lo hi : R) : Type
  := forall eps : R, 0 < eps
     -> merely {N : nat & forall n x, (N <= n)%nat -> lo ≤ x -> x ≤ hi
                        -> Rdist (fn n x) (f x) < eps}.

Example cvu_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (lo hi : R) : cvu (fun _ => f) f lo hi.
Proof.
  intros eps he. apply tr. exists O. intros n x _ _ _.
  exact (Rlt_rewrite_l (Rdist_eq (f x))^ he).
Qed.

Lemma cvu_pointwise `{lem : ExcludedMiddle} `{ua : Univalence}
  (fn : nat -> R -> R) (f : R -> R) (lo hi x : R) (h : cvu fn f lo hi)
  (h1 : lo ≤ x) (h2 : x ≤ hi) : Un_cv (fun n => fn n x) (f x).
Proof.
  intros eps he. refine (Trunc_functor (-1) _ (h eps he)). intros [N hN].
  exists N. intros n hn. exact (hN n x hn h1 h2).
Qed.

(** * 2. Continuity of uniform limits *)

Lemma Rquarter_sum `{lem : ExcludedMiddle} `{ua : Univalence}
  (eps : R) : eps / 2 / 2 + (eps / 2 + eps / 2 / 2) = eps.
Proof. cfield_paths. exact (Rlt_neq _ Rlt_0_2). Qed.

Theorem cvu_continuity `{lem : ExcludedMiddle} `{ua : Univalence}
  (fn : nat -> R -> R) (f : R -> R) (lo hi : R) (h : cvu fn f lo hi)
  (x : R) (hc : forall n, continuity_pt (fn n) x) (lx : lo < x) (xh : x < hi)
  : continuity_pt f x.
Proof.
  apply continuity_pt_of_full. intros eps he.
  pose proof (Rhalf_pos _ he) as he2. pose proof (Rhalf_pos _ he2) as he4.
  refine (Trunc_rec _ (h _ he4)). intros [N hN].
  refine (Trunc_functor (-1) _ (continuity_pt_full _ x (hc N) _ he2)). intros [d [pd hd]].
  exists (Rmin d (Rmin (x - lo) (hi - x))).
  refine (Rmin_pos _ _ pd (Rmin_pos _ _ (Rlt_minus_pos _ _ lx) (Rlt_minus_pos _ _ xh)), _).
  intros y hy.
  destruct (dist_interior lo hi x y (Rlt_le_trans _ _ _ hy (Rmin_r _ _))) as [ly yh].
  refine (Rle_lt_trans _ _ _ (Rdist_tri _ _ (fn N y)) _).
  refine (Rlt_rewrite_r (Rquarter_sum eps) (Rplus_lt_compat _ _ _ _ _ _)).
  - rewrite Rdist_sym. exact (hN N y (leq_refl N) (Rlt_le_incl _ _ ly) (Rlt_le_incl _ _ yh)).
  - refine (Rle_lt_trans _ _ _ (Rdist_tri _ _ (fn N x)) _).
    refine (Rplus_lt_compat _ _ _ _ (hd y (Rlt_le_trans _ _ _ hy (Rmin_l _ _))) _).
    exact (hN N x (leq_refl N) (Rlt_le_incl _ _ lx) (Rlt_le_incl _ _ xh)).
Qed.

(** * 3. Partial sums below the limit; the M-test *)

Lemma sum_le_limit `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : nat -> R) (s : R) (hg0 : forall k, 0 ≤ g k) (hg : infinite_sum g s)
  (n : nat) : sum_f_R0 g n ≤ s.
Proof. exact (sum_range_le_lim g hg0 s hg (S n)). Qed.

(** Every tail of [sum f_k x] is bounded by the tail of [sum M]. *)
Lemma tail_bound `{lem : ExcludedMiddle} `{ua : Univalence}
  (fk : nat -> R -> R) (M : nat -> R) (Ms x fx : R) (hM : infinite_sum M Ms)
  (hb : forall k, Rabs (fk k x) ≤ M k) (hf : infinite_sum (fun k => fk k x) fx) (n : nat)
  : Rdist (sum_f_R0 (fun k => fk k x) n) fx ≤ Ms - sum_f_R0 M n.
Proof.
  pose proof (fun k => Rle_trans _ _ _ (Rabs_pos _) (hb k)) as hM0.
  refine (Un_cv_le_const _ _ _ (cv_cvabs _ _ (CV_minus _ _ _ _ (Un_cv_const _)
            (Un_cv_shift _ _ n hf))) (fun m => _)).
  refine (Rle_trans _ _ _ (partial_sums_dist_le _ M hb n (m + n)%nat) _).
  rewrite (nat_add_comm m n), (Rdist_sym (sum_f_R0 M n)). unfold Rdist.
  rewrite sum_f_R0_block.
  assert (e : sum_f_R0 M n + block_sum M n m - sum_f_R0 M n = block_sum M n m) by cring_paths.
  rewrite e, (Rabs_pos_eq _ (sum_range_nonneg _ m (fun i _ => hM0 _))).
  refine (Rle_rewrite_l (x' := block_sum M n m) _
            (Rplus_le_compat_r _ _ (- sum_f_R0 M n)
               (Rle_rewrite_l (sum_f_R0_block M n m) (sum_le_limit M Ms hM0 hM (n + m)%nat)))).
  cring_paths.
Qed.

Theorem weierstrass_m `{lem : ExcludedMiddle} `{ua : Univalence}
  (fk : nat -> R -> R) (M : nat -> R) (lo hi Ms : R)
  (hM : infinite_sum M Ms) (hb : forall k x, lo ≤ x -> x ≤ hi -> Rabs (fk k x) ≤ M k)
  (f : R -> R) (hf : forall x, lo ≤ x -> x ≤ hi -> infinite_sum (fun k => fk k x) (f x))
  : cvu (fun n x => sum_f_R0 (fun k => fk k x) n) f lo hi.
Proof.
  intros eps he. refine (Trunc_functor (-1) _ (hM eps he)). intros [N hN].
  exists N. intros n x hn h1 h2.
  refine (Rle_lt_trans _ _ _ (tail_bound fk M Ms x (f x) hM (fun k => hb k x h1 h2)
                                (hf x h1 h2) n) _).
  exact (Rle_lt_trans _ _ _ (Rle_abs _) (Rlt_rewrite_l (Rdist_sym _ _) (hN n hn))).
Qed.
