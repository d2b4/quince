(** The rest [G(t)] of eq. 87 in Lemma 14 of Soudry et al., written by
    the data points. DeepLearning/StageResidual leaves

    [G(t) = ⟨-∇L(w(t))/L - q_lin(t), r(t)⟩],
    [q_lin(t) = Σ_{m<M} ŵ_m / ∏_{r≤m} ln∘ʳ t].

    Eq. 67 ([StageDecomp.w_hat_eq67]) writes [ŵ_m] through the points
    of [S_m] and the [w̌_{m,j}] at the points of the earlier [S_j];
    regrouping the [w̌] terms by the stage of their point, as eq. 93
    does, gives

    [⟨q_lin(t), v⟩ = η Σ_m Σ_{n∈S_m} Kₙ(t) (1 - sₙ(t)) xₙᵀv]

    ([q_lin_points]), with [Kₙ] and [sₙ] of DeepLearning/StageQPoint.
    Every point leaves at exactly one stage before the stopping stage
    [M], through [S_m] or [S_m⁺] (DeepLearning/StageMargins), so a sum
    over the data splits by the stages ([sum_partition]): eq. 87's step
    (1). With [η = 1/L], [gₙ = -ℓ'(xₙᵀw(t))] and [zₙ = xₙᵀr(t)],

    [G(t) = η Σ_m [Σ_{n∈S_m} (gₙ - Kₙ(1 - sₙ)) zₙ + Σ_{n∈S_m⁺} gₙ zₙ]]

    ([grad_part_points]): the terms that DeepLearning/StagePoint bounds,
    [stage_point_le] on [S_m] and [plus_point_le] on [S_m⁺].

    The stages are built by [mm_stage], which assumes excluded middle
    and countable choice.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.1, eq. 67 (p. 28), and
    Appendix C.3, eqs. 87 and 93 (pp. 31-33).

    Contents:
    1. Sums
    2. Eq. 67 against a vector
    3. [q_lin] by the points
    4. Eq. 87's partition
    5. [G(t)] by the points
    6. Examples

    Layer: DeepLearning.
    Dependencies: DeepLearning StageQPoint, StageResidual, StageMargins,
    StageDecomp, StageChecks, StageBlocks, StageTildes, QuadSystem,
    BlockProjection, MaxMarginStages, LossRisk, LogisticSeparable;
    Optimization GradientDescent; Analysis Exp, IteratedLog,
    IteratedLogRecip; LinearAlgebra
    DotProduct; Combinatorics ListSum, FiniteSum, FiniteSumRing,
    FinSubsetEnum; Algebra
    Module, FreeModule, FreeModuleRec; Numbers Linarith; Reals Axioms,
    Derived, Ring, Order, Inequalities; Hierarchy FinSets, Operations,
    Notations, RangeSum, Projective; HoTT Basics, Types, Spaces.Nat.Core,
    Truncations.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule FreeModuleRec.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing FinSubsetEnum.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Exp IteratedLog IteratedLogRecip.
From Quince.Optimization Require Import GradientDescent.
From Quince.DeepLearning Require Import LogisticSeparable LossRisk MaxMarginStages
  BlockProjection QuadSystem StageTildes StageBlocks StageChecks StageDecomp StageMargins
  StageResidual StageQPoint.

Local Open Scope hierarchy_scope.

(** * 1. Sums *)

Lemma sum_range_fin_swap {N : nat} (F : nat -> Fin N -> R) (n : nat)
  : sum_range (fun l => sum_fin N (F l)) n = sum_fin N (fun i => sum_range (fun l => F l i) n).
Proof.
  induction n as [|n IH].
  - symmetry. exact (sum_fin_zero N).
  - change (sum_range (fun l => sum_fin N (F l)) n + sum_fin N (F n)
            = sum_fin N (fun i => sum_range (fun l => F l i) n + F n i)).
    rewrite IH, sum_fin_plus. reflexivity.
Qed.

(** A sum whose terms vanish off [k < n] is its [k]-th term. *)
Lemma sum_range_single (g : nat -> R) (k n : nat) (hk : (k < n)%nat)
  (hg : forall j, (j < n)%nat -> (j = k -> Empty) -> g j = 0)
  : sum_range g n = g k.
Proof.
  rewrite <- (nat_add_sub_r_cancel hk), sum_range_add.
  change (sum_range g k + g k + sum_range (fun i => g (S k + i)%nat) (n - S k) = g k).
  rewrite (sum_range_zeros g k), (sum_range_zeros (fun i => g (S k + i)%nat) (n - S k)).
  - ring_paths.
  - intros i hi. apply hg.
    + rewrite <- (nat_add_sub_r_cancel hk). exact (nat_add_l_strictly_monotone _ hi).
    + intro p. apply (lt_irrefl k). pose proof (leq_add_r (S k) i) as q. rewrite p in q.
      exact q.
  - intros j hj. apply hg.
    + exact (lt_trans hj hk).
    + intro p. apply (lt_irrefl k). rewrite p in hj. exact hj.
Qed.

(** [0 < ∏_{j<n} ln∘ᵏ⁺ʲ t] while those levels are positive. *)
Lemma iter_ln_seg_pos (k n : nat) (t : R)
  (ht : forall j, (j < n)%nat -> 0 < iter_ln (k + j) t) : 0 < iter_ln_seg k n t.
Proof.
  induction n as [|n IH].
  - exact Rlt_0_1.
  - change (0 < iter_ln_seg k n t * iter_ln (k + n) t).
    apply Rmult_lt_0_compat.
    + exact (IH (fun j hj => ht j (leq_succ_r hj))).
    + exact (ht n (leq_refl _)).
Qed.

(** [1/∏_{r≤m+q+1} ln∘ʳ t = 1/∏_{r≤m} ln∘ʳ t · 1/∏_{r=m+1}^{m+q+1} ln∘ʳ t]. *)
Lemma inv_prod_split (m q : nat) (t : R)
  (ht : forall r, (r < S (S m + q))%nat -> 0 < iter_ln r t)
  : / iter_ln_prod (S (S m + q)) t = / iter_ln_prod (S m) t * / iter_ln_seg (S m) (S q) t.
Proof.
  assert (e : (S m + S q)%nat = S (S m + q)).
  { change (S (m + S q) = S (S (m + q))). rewrite nat_add_succ_r. reflexivity. }
  rewrite <- e, <- iter_ln_prod_seg.
  pose proof (fst (exp_neg_levels (S m) t
                    (fun r hr => ht r (lt_trans hr (leq_succ (leq_add_r (S m) q)))))) as hp.
  assert (hs : 0 < iter_ln_seg (S m) (S q) t).
  { apply iter_ln_seg_pos. intros j hj. apply ht.
    rewrite <- e. exact (nat_add_l_strictly_monotone (S m) hj). }
  field_paths. split; apply Rlt_Req_neq'; assumption.
Qed.

Section Points.

  Context `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta)
    (Ms : nat).

  #[local] Existing Instance R_decpaths.

  Local Notation wh m := (st_wh X (mm_stage X sep m)).
  Local Notation wc := (w_check X sep eta heta).
  Local Notation beta := (tilde_beta X sep eta heta).
  Local Notation S_ m := (stage_supp X sep m).

  (** * 2. Eq. 67 against a vector *)

  Lemma dot_mask_rec (T : Fin N -> Bool) (b : Fin N -> R) (v : fvec (R := R) d)
    : dot (fvec_rec N (mask X T) b) v = sum_fin N (fun i => if T i then b i * dot (X i) v else 0).
  Proof.
    rewrite dot_fvec_rec_l. apply sum_fin_ext. intro i.
    destruct (bool_cases (T i)) as [e | e].
    - rewrite (mask_true X T i e), e. reflexivity.
    - rewrite (mask_false X T i e), e, dot_zero_l. ring_paths.
  Qed.

  Lemma dot_check_sum (b : Fin N -> R) (w : nat -> fvec (R := R) d) (v : fvec (R := R) d)
    (l : nat)
    : dot (check_sum X sep b l w) v
      = sum_range (fun j => sum_fin N (fun i => if S_ j i then b i * dot (X i) (w j) * dot (X i) v
                                               else 0)) l.
  Proof.
    induction l as [|l IH].
    - exact (dot_zero_l v).
    - change (dot (check_sum X sep b l w + quad_comb (mask X (S_ l)) b (w l)) v
              = sum_range (fun j => sum_fin N (fun i => if S_ j i
                                                       then b i * dot (X i) (w j) * dot (X i) v
                                                       else 0)) l
                + sum_fin N (fun i => if S_ l i then b i * dot (X i) (w l) * dot (X i) v else 0)).
      rewrite dot_plus_l, IH, dot_comm, dot_quad_comb. apply ap. apply sum_fin_ext. intro i.
      destruct (bool_cases (S_ l i)) as [e | e].
      + rewrite (mask_true X _ i e), e. reflexivity.
      + rewrite (mask_false X _ i e), e, !dot_zero_l. ring_paths.
  Qed.

  (** Eq. 67 against [v]. *)
  Lemma dot_wh (l : nat) (v : fvec (R := R) d)
    : dot (wh l) v
      = eta * (sum_fin N (fun i => if S_ l i then beta i * dot (X i) v else 0)
               - sum_range (fun j => sum_fin N (fun i => if S_ j i
                                                         then beta i * dot (X i) (wc l j)
                                                              * dot (X i) v
                                                         else 0)) l).
  Proof.
    rewrite (w_hat_eq67 X sep eta heta l), dot_scalar_l, dot_plus_l, dot_neg_l, dot_mask_rec,
      dot_check_sum.
    reflexivity.
  Qed.

  (** * 3. [q_lin] by the points *)

  Theorem q_lin_points (t : R) (ht : forall r, (r < Ms)%nat -> 0 < iter_ln r t)
    (v : fvec (R := R) d)
    : dot (q_lin X sep Ms t) v
      = eta * sum_range (fun m => sum_fin N (fun i => if S_ m i
                                                      then k_point X sep eta heta m i t
                                                           * (1 - s_point X sep eta heta Ms m i t)
                                                           * dot (X i) v
                                                      else 0)) Ms.
  Proof.
    set (z := fun i => dot (X i) v).
    set (P := fun l => iter_ln_prod (S l) t).
    set (a := fun l => sum_fin N (fun i => if S_ l i then beta i * z i else 0)).
    set (b := fun l j => sum_fin N (fun i => if S_ j i then beta i * dot (X i) (wc l j) * z i
                                             else 0)).
    assert (h1 : dot (q_lin X sep Ms t) v
                 = eta * (sum_range (fun l => / P l * a l) Ms
                          - sum_range (fun l => sum_range (fun j => / P l * b l j) l) Ms)).
    { unfold q_lin. rewrite dot_comm, dot_sum_range, <- sum_range_minus, sum_range_mult_l.
      apply fold_range_ext. intros l _.
      rewrite dot_scalar_r, dot_comm, dot_wh, <- (sum_range_mult_l (/ P l)).
      unfold a, b, z, P. ring_paths. }
    (* Eq. 93's regrouping: the [w̌_{l,j}] terms go to the stage [j] of their point. *)
    rewrite h1, sum_range_tri. apply ap.
    rewrite <- sum_range_minus. apply fold_range_ext. intros m hm.
    assert (hA : / P m * a m = sum_fin N (fun i => if S_ m i then / P m * beta i * z i else 0)).
    { unfold a. rewrite sum_fin_mult_l. apply sum_fin_ext. intro i.
      destruct (S_ m i); ring_paths. }
    assert (hB : sum_range (fun q => / P (S m + q)%nat * b (S m + q)%nat m) (Ms - S m)
                 = sum_fin N (fun i => if S_ m i
                                       then sum_range (fun q => / P (S m + q)%nat * beta i
                                                                * dot (X i) (wc (S m + q)%nat m)
                                                                * z i) (Ms - S m)
                                       else 0)).
    { transitivity (sum_range (fun q => sum_fin N (fun i => if S_ m i
                                                           then / P (S m + q)%nat * beta i
                                                                * dot (X i) (wc (S m + q)%nat m)
                                                                * z i
                                                           else 0)) (Ms - S m)).
      - apply fold_range_ext. intros q _. unfold b. rewrite sum_fin_mult_l. apply sum_fin_ext.
        intro i. destruct (S_ m i); ring_paths.
      - rewrite sum_range_fin_swap. apply sum_fin_ext. intro i. destruct (S_ m i).
        + reflexivity.
        + apply sum_range_zeros. intros q _. reflexivity. }
    rewrite hA, hB, sum_fin_minus. apply sum_fin_ext. intro i. destruct (S_ m i).
    2: ring_paths.
    transitivity (/ P m * beta i * z i
                  - / P m * beta i * z i
                    * sum_range (fun q => dot (X i) (wc (S m + q)%nat m)
                                          * / iter_ln_seg (S m) (S q) t) (Ms - S m)).
    - apply ap. rewrite sum_range_mult_l. apply ap. apply fold_range_ext. intros q hq.
      assert (hx : (S m + q < Ms)%nat).
      { pose proof (nat_add_l_strictly_monotone (S m) hq) as h.
        rewrite (nat_add_sub_r_cancel hm) in h. exact h. }
      unfold P. rewrite (inv_prod_split m q t (fun r hr => ht r (leq_trans hr hx))).
      ring_paths.
    - unfold k_point, s_point, P, z. ring_paths.
  Qed.

  (** * 4. Eq. 87's partition *)

  (** Each point is counted once over the [S_m] and [S_m⁺], [m < M]. *)
  Lemma leave_count (M : nat) (hM : st_K X (mm_stage X sep M) = 0%nat) (i : Fin N)
    : sum_range (fun m => (if S_ m i then 1 else 0) + (if stage_plus X sep m i then 1 else 0)) M
      = 1.
  Proof.
    destruct (leave_exists X sep M hM i) as [m0 [hm0 [b0 l0]]].
    rewrite (sum_range_single _ m0 M hm0).
    - destruct b0.
      + change (S_ m0 i = true) in l0. rewrite l0.
        destruct (bool_cases (stage_plus X sep m0 i)) as [p | p]; rewrite p.
        * destruct (false_ne_true (snd (leave_unique X sep m0 m0 i true false l0 p))^).
        * ring_paths.
      + change (stage_plus X sep m0 i = true) in l0. rewrite l0.
        destruct (bool_cases (S_ m0 i)) as [p | p]; rewrite p.
        * destruct (false_ne_true (snd (leave_unique X sep m0 m0 i false true l0 p))).
        * ring_paths.
    - intros j _ hne.
      destruct (bool_cases (S_ j i)) as [p | p].
      { destruct (hne (fst (leave_unique X sep j m0 i true b0 p l0))). }
      destruct (bool_cases (stage_plus X sep j i)) as [p' | p'].
      { destruct (hne (fst (leave_unique X sep j m0 i false b0 p' l0))). }
      rewrite p, p'. ring_paths.
  Qed.

  (** A sum over the data, split by the stage at which each point leaves. *)
  Theorem sum_partition (M : nat) (hM : st_K X (mm_stage X sep M) = 0%nat) (f : Fin N -> R)
    : sum_fin N f
      = sum_range (fun m => sum_fin N (fun i => if S_ m i then f i else 0)) M
        + sum_range (fun m => sum_fin N (fun i => if stage_plus X sep m i then f i else 0)) M.
  Proof.
    rewrite <- sum_range_plus.
    transitivity (sum_range (fun m => sum_fin N (fun i => (if S_ m i then f i else 0)
                                                     + (if stage_plus X sep m i then f i else 0)))
                    M).
    2: { apply fold_range_ext. intros m _. exact (sum_fin_plus N _ _). }
    rewrite sum_range_fin_swap. apply sum_fin_ext. intro i.
    transitivity (f i * sum_range (fun m => (if S_ m i then 1 else 0)
                                            + (if stage_plus X sep m i then 1 else 0)) M).
    - rewrite (leave_count M hM i). ring_paths.
    - rewrite sum_range_mult_l. apply fold_range_ext. intros m _.
      destruct (S_ m i), (stage_plus X sep m i); ring_paths.
  Qed.

  (** * 5. [G(t)] by the points *)

  (** With [η = 1/L], [gₙ = -ℓ'(xₙᵀw(t))] and [zₙ = xₙᵀr(t)]:
      [G(t) = η Σ_m [Σ_{n∈S_m} (gₙ - Kₙ(1 - sₙ)) zₙ + Σ_{n∈S_m⁺} gₙ zₙ]]. *)
  Theorem grad_part_points (dl : R -> R) (L : R) (w0 : fvec (R := R) d) (t : nat)
    (hM : st_K X (mm_stage X sep Ms) = 0%nat) (hL : / L = eta)
    (ht : forall r, (r < Ms)%nat -> 0 < iter_ln r (INR t))
    : grad_part X sep eta heta dl L w0 Ms t
      = eta * (sum_range (fun m => sum_fin N (fun i =>
                 if S_ m i
                 then (- dl (dot (X i) (gd_iter L (loss_grad X dl) w0 t))
                       - k_point X sep eta heta m i (INR t)
                         * (1 - s_point X sep eta heta Ms m i (INR t)))
                      * dot (X i) (stage_res X sep eta heta dl L w0 Ms t)
                 else 0)) Ms
               + sum_range (fun m => sum_fin N (fun i =>
                   if stage_plus X sep m i
                   then - dl (dot (X i) (gd_iter L (loss_grad X dl) w0 t))
                        * dot (X i) (stage_res X sep eta heta dl L w0 Ms t)
                   else 0)) Ms).
  Proof.
    set (r := stage_res X sep eta heta dl L w0 Ms t).
    set (u := fun i => dot (X i) (gd_iter L (loss_grad X dl) w0 t)).
    set (g := fun i => - dl (u i) * dot (X i) r).
    unfold grad_part. fold r.
    rewrite dot_plus_l, dot_neg_l, dot_scalar_l, dot_comm, dot_loss_grad,
      (q_lin_points (INR t) ht r), hL.
    transitivity (eta * sum_fin N g
                  - eta * sum_range (fun m => sum_fin N (fun i =>
                            if S_ m i
                            then k_point X sep eta heta m i (INR t)
                                 * (1 - s_point X sep eta heta Ms m i (INR t)) * dot (X i) r
                            else 0)) Ms).
    { assert (hg : sum_fin N (fun i => dl (dot (X i) (gd_iter L (loss_grad X dl) w0 t))
                                       * dot r (X i))
                   = - sum_fin N g).
      { rewrite <- sum_fin_neg. apply sum_fin_ext. intro i. unfold g, u.
        rewrite (dot_comm r (X i)). ring_paths. }
      rewrite hg. ring_paths. }
    rewrite (sum_partition Ms hM g).
    assert (hS : sum_range (fun m => sum_fin N (fun i => if S_ m i then g i else 0)) Ms
                 - sum_range (fun m => sum_fin N (fun i =>
                     if S_ m i
                     then k_point X sep eta heta m i (INR t)
                          * (1 - s_point X sep eta heta Ms m i (INR t)) * dot (X i) r
                     else 0)) Ms
                 = sum_range (fun m => sum_fin N (fun i =>
                     if S_ m i
                     then (- dl (u i) - k_point X sep eta heta m i (INR t)
                                        * (1 - s_point X sep eta heta Ms m i (INR t)))
                          * dot (X i) r
                     else 0)) Ms).
    { rewrite <- sum_range_minus. apply fold_range_ext. intros m _.
      rewrite sum_fin_minus. apply sum_fin_ext. intro i. unfold g.
      destruct (S_ m i); ring_paths. }
    transitivity (eta * ((sum_range (fun m => sum_fin N (fun i => if S_ m i then g i else 0)) Ms
                          - sum_range (fun m => sum_fin N (fun i =>
                              if S_ m i
                              then k_point X sep eta heta m i (INR t)
                                   * (1 - s_point X sep eta heta Ms m i (INR t)) * dot (X i) r
                              else 0)) Ms)
                         + sum_range (fun m => sum_fin N (fun i =>
                             if stage_plus X sep m i then g i else 0)) Ms)).
    { ring_paths. }
    rewrite hS. reflexivity.
  Qed.

End Points.

(** * 6. Examples *)

(** One stage: the swapped sum is the stage's own sum over the data. *)
Example sum_range_fin_swap_one {N : nat} (F : nat -> Fin N -> R)
  : sum_range (fun l => sum_fin N (F l)) 1 = 0 + sum_fin N (F 0%nat) := idpath.

