(** The comparison path [q(t)] of Lemma 14 of Soudry et al. at the data.
    At stage [m] (DeepLearning/MaxMarginStages; the paper's stage
    [m + 1]) the vectors [w̌_{m,j}] ([StageChecks.w_check m j], the
    paper's [w̌_{j+1,m+1}]) lie in the block [Q_j] (eq. 65), which kills
    every point of [T_j]; so [⟨xₙ, w̌_{m,j}⟩ = 0] for [n ∈ S_l], [l < j]
    ([check_orth]): eq. 66, used in step (2) of eq. 90.

    For [n ∈ S_m] the margins of DeepLearning/StageMargins, eq. 64 for
    the [w̃_l] (DeepLearning/StageDecomp) and eq. 66 give

    [xₙᵀq(t) = Σ_{l≤m} ln∘ˡ⁺¹ t + xₙᵀw̃ + E_m(t) + sₙ(t)]

    ([supp_q_margin]), where [E_m] is [ψ_m]'s exponent (eq. 91,
    [StageH.psi_stage]) and
    [sₙ(t) = Σ_{l>m} xₙᵀw̌_{l,m} / ∏_{r=m+1}^{l} ln∘ʳ t] ([s_point]) is
    the sum eq. 90 carries in [(1 - sₙ)]. Hence eq. 90's steps (1)-(3):

    [e^{-xₙᵀq(t)} = Kₙ(t) ψ_m(t) e^{-sₙ(t)}],
    [Kₙ(t) = e^{-xₙᵀw̃} / ∏_{r≤m} ln∘ʳ t]

    ([supp_q_exp], [k_point]), the form (c3d3b1)'s
    [StagePoint.stage_point_le] takes. For [n ∈ S_m⁺] the margins give
    eq. 88's step (1) ([plus_q_margin]): [xₙᵀq(t)] is
    [Σ_{l<m} ln∘ˡ⁺¹ t + xₙᵀŵ_m ln∘ᵐ⁺¹ t] plus the later stages' terms and
    [Σ_l xₙᵀh_l(t)].

    The stages are built by [mm_stage], which assumes excluded middle
    and countable choice.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.1, eq. 66 (p. 27), and
    Appendix C.3, eqs. 88 and 90-91 (pp. 32-33).

    Contents:
    1. Sums
    2. Eq. 66
    3. [xₙᵀq(t)]
    4. [S_m]: eq. 90
    5. [S_m⁺]: eq. 88's step (1)
    6. Examples

    Layer: DeepLearning.
    Dependencies: DeepLearning StageResidual, StageH, StageMargins,
    StageDecomp, StageChecks, StageBlocks, StageTildes, BlockProjection,
    MaxMarginStages, LogisticSeparable; Analysis Exp, Ln, IteratedLog,
    IteratedLogRecip; LinearAlgebra DotProduct; Algebra Module,
    FreeModule; Numbers Linarith; Reals Axioms, Derived, Ring, Order,
    Inequalities; Hierarchy FinSets, Operations, Notations, RangeSum,
    Projective; HoTT Basics, Types, Spaces.Nat.Core, Truncations.Core,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Exp Ln IteratedLog IteratedLogRecip.
From Quince.DeepLearning Require Import LogisticSeparable MaxMarginStages BlockProjection
  StageTildes StageBlocks StageChecks StageDecomp StageH StageMargins StageResidual.

Local Open Scope hierarchy_scope.

(** * 1. Sums *)

Lemma sum_range_plus (f g : nat -> R) (n : nat)
  : sum_range (fun l => f l + g l) n = sum_range f n + sum_range g n.
Proof.
  induction n as [|n IH].
  - change (0 = (0 : R) + 0). ring_paths.
  - change (sum_range (fun l => f l + g l) n + (f n + g n)
            = sum_range f n + f n + (sum_range g n + g n)).
    rewrite IH. ring_paths.
Qed.

Lemma sum_range_zeros (g : nat -> R) (n : nat) (hg : forall j, (j < n)%nat -> g j = 0)
  : sum_range g n = 0.
Proof.
  induction n as [|n IH].
  - reflexivity.
  - change (sum_range g n + g n = 0).
    rewrite (IH (fun j hj => hg j (leq_succ_r hj))), (hg n (leq_refl _)). ring_paths.
Qed.

(** A sum whose terms vanish from [k] on stops at [k]. *)
Lemma sum_range_stop (g : nat -> R) (k n : nat) (hk : (k <= n)%nat)
  (hg : forall j, (k <= j)%nat -> (j < n)%nat -> g j = 0)
  : sum_range g n = sum_range g k.
Proof.
  rewrite <- (nat_add_sub_r_cancel hk), sum_range_add.
  rewrite (sum_range_zeros (fun i => g (k + i)%nat) (n - k)).
  - ring_paths.
  - intros i hi. apply hg.
    + exact (leq_add_r k i).
    + rewrite <- (nat_add_sub_r_cancel hk). exact (nat_add_l_strictly_monotone k hi).
Qed.

(** [Σ_{l<n} Σ_{j<l} f(l, j) = Σ_{j<n} Σ_{q<n-j-1} f(j+1+q, j)]. *)
Lemma sum_range_tri (f : nat -> nat -> R) (n : nat)
  : sum_range (fun l => sum_range (fun j => f l j) l) n
    = sum_range (fun j => sum_range (fun q => f (S j + q)%nat j) (n - S j)) n.
Proof.
  induction n as [|n IH].
  - reflexivity.
  - change (sum_range (fun l => sum_range (fun j => f l j) l) n + sum_range (fun j => f n j) n
            = sum_range (fun j => sum_range (fun q => f (S j + q)%nat j) (n - j)) n
              + sum_range (fun q => f (S n + q)%nat n) (n - n)).
    rewrite nat_sub_cancel, IH, <- sum_range_plus.
    change (sum_range (fun j => sum_range (fun q => f (S j + q)%nat j) (n - S j) + f n j) n
            = sum_range (fun j => sum_range (fun q => f (S j + q)%nat j) (n - j)) n + 0).
    transitivity (sum_range (fun j => sum_range (fun q => f (S j + q)%nat j) (n - j)) n).
    2: ring_paths.
    apply fold_range_ext. intros j hj.
    destruct n as [|n]. 1: destruct (not_lt_zero_r _ hj).
    rewrite (nat_sub_succ_l n j (leq_pred' hj)).
    change (sum_range (fun q => f (S j + q)%nat j) (n - j) + f (S n) j
            = sum_range (fun q => f (S j + q)%nat j) (n - j) + f (S (j + (n - j))) j).
    rewrite (nat_add_sub_r_cancel (leq_pred' hj)). reflexivity.
Qed.

(** [e^{-Σ_{l<n} ln∘ˡ⁺¹ t} = 1 / ∏_{l<n} ln∘ˡ t] while the levels are positive. *)
Lemma exp_neg_levels (n : nat) (t : R) (ht : forall r, (r < n)%nat -> 0 < iter_ln r t)
  : 0 < iter_ln_prod n t /\ exp (- sum_range (fun l => iter_ln (S l) t) n) = / iter_ln_prod n t.
Proof.
  induction n as [|n IH].
  - change (0 < (1 : R) /\ exp (- 0) = / 1). rewrite Ropp_0, exp_0.
    split; [exact Rlt_0_1 | field_paths; apply Rlt_Req_neq'; exact Rlt_0_1].
  - destruct (IH (fun r hr => ht r (leq_succ_r hr))) as [hp he].
    pose proof (ht n (leq_refl _)) as hn.
    change (0 < iter_ln_prod n t * iter_ln n t
            /\ exp (- (sum_range (fun l => iter_ln (S l) t) n + ln (iter_ln n t)))
               = / (iter_ln_prod n t * iter_ln n t)).
    split.
    + exact (Rmult_lt_0_compat _ _ hp hn).
    + assert (q : - (sum_range (fun l => iter_ln (S l) t) n + ln (iter_ln n t))
                 = - sum_range (fun l => iter_ln (S l) t) n + - ln (iter_ln n t)) by ring_paths.
      rewrite q, exp_plus, he, exp_Ropp, (exp_ln _ hn).
      field_paths. split; apply Rlt_Req_neq'; assumption.
Qed.

(** [⟨v, Σ_{l<n} f l⟩ = Σ_{l<n} ⟨v, f l⟩]. *)
Lemma dot_sum_range `{Funext} {d : nat} (v : fvec (R := R) d) (f : nat -> fvec (R := R) d)
  (n : nat) : dot v (sum_range f n) = sum_range (fun l => dot v (f l)) n.
Proof.
  induction n as [|n IH].
  - exact (dot_zero_r v).
  - change (dot v (sum_range f n + f n) = sum_range (fun l => dot v (f l)) n + dot v (f n)).
    rewrite dot_plus_r, IH. reflexivity.
Qed.

Lemma dot_h_sum `{Funext} {d : nat} (v : fvec (R := R) d) (m : nat)
  (w : nat -> fvec (R := R) d) (t : R) (n : nat)
  : dot v (h_sum m n w t) = sum_range (fun j => h_coef m j t * dot v (w j)) n.
Proof.
  induction n as [|n IH].
  - exact (dot_zero_r v).
  - change (dot v (h_sum m n w t + scalar (h_coef m n t) (w n))
            = sum_range (fun j => h_coef m j t * dot v (w j)) n + h_coef m n t * dot v (w n)).
    rewrite dot_plus_r, dot_scalar_r, IH. reflexivity.
Qed.

Section QPoint.

  Context `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta)
    (Ms : nat).

  Local Notation wh m := (st_wh X (mm_stage X sep m)).
  Local Notation wt := (w_tilde X sep eta heta).
  Local Notation wc := (w_check X sep eta heta).
  Local Notation hs := (h_stage X sep eta heta).
  Local Notation q := (q_stage X sep eta heta Ms).

  (** * 2. Eq. 66 *)

  (** [⟨xₙ, w̌_{m,j}⟩ = 0] for [n ∈ S_l], [l < j < m]. *)
  Theorem check_orth (m j l : nat) (hj : (j < m)%nat) (hl : (l < j)%nat) (i : Fin N)
    (e : stage_supp X sep l i = true) : dot (X i) (wc m j) = 0.
  Proof.
    rewrite <- (w_check_cond X sep eta heta m j hj), dot_comm. unfold stage_block.
    rewrite bproj_self_adj.
    change (dot (wc m j) (stage_block X sep j (X i)) = 0).
    rewrite (stage_block_supp X sep j l hl i e). exact (dot_zero_r _).
  Qed.

  (** * 3. [xₙᵀq(t)] *)

  Lemma dot_h_stage (l : nat) (i : Fin N) (t : R)
    : dot (X i) (hs l t)
      = dot (X i) (wt l) + sum_range (fun j => h_coef l j t * dot (X i) (wc l j)) l.
  Proof.
    unfold h_stage, h_comb. rewrite dot_plus_r, dot_h_sum. reflexivity.
  Qed.

  Lemma dot_q_stage (i : Fin N) (t : R)
    : dot (X i) (q t)
      = sum_range (fun l => iter_ln (S l) t * dot (X i) (wh l) + dot (X i) (hs l t)) Ms.
  Proof.
    unfold q_stage. rewrite dot_sum_range. apply fold_range_ext. intros l _.
    rewrite dot_plus_r, dot_scalar_r. reflexivity.
  Qed.

  Lemma dot_tilde_sum (i : Fin N) (n : nat)
    : sum_range (fun l => dot (X i) (wt l)) n = dot (X i) (tilde_acc X sep eta heta n).
  Proof.
    induction n as [|n IH].
    - symmetry. exact (dot_zero_r _).
    - rewrite tilde_acc_succ, dot_plus_r, <- IH. reflexivity.
  Qed.

  (** * 4. [S_m]: eq. 90 *)

  (** [sₙ(t) = Σ_{l>m} xₙᵀw̌_{l,m} / ∏_{r=m+1}^{l} ln∘ʳ t], over [l < Ms]. *)
  Definition s_point (m : nat) (i : Fin N) (t : R) : R
    := sum_range (fun q => dot (X i) (wc (S m + q)%nat m) * / iter_ln_seg (S m) (S q) t)
         (Ms - S m).

  (** [Kₙ(t) = e^{-xₙᵀw̃} / ∏_{r≤m} ln∘ʳ t]. *)
  Definition k_point (m : nat) (i : Fin N) (t : R) : R
    := tilde_beta X sep eta heta i * / iter_ln_prod (S m) t.

  (** The [w̌] part of [Σ_l xₙᵀh_l(t)] on [S_m]: [ψ_m]'s exponent and [sₙ]. *)
  Lemma supp_check_part (m : nat) (hm : (m < Ms)%nat) (i : Fin N)
    (e : stage_supp X sep m i = true) (t : R)
    : sum_range (fun l => sum_range (fun j => h_coef l j t * dot (X i) (wc l j)) l) Ms
      = psi_exponent m (fun j => (Ms - S j)%nat) (fun j q => dot (X i) (wc (S j + q)%nat j)) t
        + s_point m i t.
  Proof.
    rewrite sum_range_tri.
    rewrite (sum_range_stop _ (S m) Ms hm).
    - unfold psi_exponent, s_point.
      change (sum_range (fun j => sum_range (fun q => h_coef (S j + q) j t
                                                      * dot (X i) (wc (S j + q)%nat j))
                                    (Ms - S j)) m
              + sum_range (fun q => h_coef (S m + q) m t * dot (X i) (wc (S m + q)%nat m))
                  (Ms - S m)
              = sum_range (fun j => sum_range (fun q => dot (X i) (wc (S j + q)%nat j)
                                                      * / iter_ln_seg (S j) (S q) t)
                                    (Ms - S j)) m
                + sum_range (fun q => dot (X i) (wc (S m + q)%nat m)
                                      * / iter_ln_seg (S m) (S q) t) (Ms - S m)).
      assert (hc : forall j q0, h_coef (S j + q0) j t = / iter_ln_seg (S j) (S q0) t).
      { intros j q0. unfold h_coef. change (S j + q0)%nat with (S (j + q0)).
        rewrite (nat_sub_succ_l (j + q0) j (leq_add_r j q0)), nat_add_sub_cancel_l.
        reflexivity. }
      assert (hs : forall j,
                 sum_range (fun q0 => h_coef (S j + q0) j t * dot (X i) (wc (S j + q0)%nat j))
                   (Ms - S j)
                 = sum_range (fun q0 => dot (X i) (wc (S j + q0)%nat j)
                                        * / iter_ln_seg (S j) (S q0) t) (Ms - S j)).
      { intro j. apply fold_range_ext. intros q0 _. rewrite hc. ring_paths. }
      rewrite hs. apply (ap (fun z => z + _)). apply fold_range_ext. intros j _. exact (hs j).
    - intros j hj1 hj2. apply sum_range_zeros. intros q0 _.
      rewrite (check_orth (S j + q0) j m (leq_add_r (S j) q0) hj1 i e). ring_paths.
  Qed.

  (** [xₙᵀq(t) = Σ_{l≤m} ln∘ˡ⁺¹ t + xₙᵀw̃ + E_m(t) + sₙ(t)] on [S_m]. *)
  Theorem supp_q_margin (m : nat) (hm : (m < Ms)%nat) (i : Fin N)
    (e : stage_supp X sep m i = true) (t : R)
    : dot (X i) (q t)
      = sum_range (fun l => iter_ln (S l) t) (S m)
        + dot (X i) (w_tilde_total X sep eta heta)
        + psi_exponent m (fun j => (Ms - S j)%nat) (fun j q => dot (X i) (wc (S j + q)%nat j)) t
        + s_point m i t.
  Proof.
    rewrite dot_q_stage.
    transitivity (sum_range (fun l => iter_ln (S l) t * dot (X i) (wh l)) Ms
                  + sum_range (fun l => dot (X i) (wt l)) Ms
                  + sum_range (fun l => sum_range (fun j => h_coef l j t * dot (X i) (wc l j)) l)
                      Ms).
    { rewrite <- !sum_range_plus. apply fold_range_ext. intros l _. rewrite dot_h_stage.
      ring_paths. }
    rewrite (supp_check_part m hm i e t), dot_tilde_sum.
    rewrite (dot_tilde_acc_after X sep eta heta m i e Ms hm),
      <- (dot_tilde_total X sep eta heta m i e).
    rewrite (sum_range_stop _ (S m) Ms hm).
    - assert (hA : sum_range (fun l => iter_ln (S l) t * dot (X i) (wh l)) (S m)
                   = sum_range (fun l => iter_ln (S l) t) (S m)).
      { apply fold_range_ext. intros l hl.
        rewrite (supp_margin_le X sep m i e l (leq_pred' hl)). ring_paths. }
      rewrite hA. ring_paths.
    - intros l hl1 _. rewrite (supp_margin_after X sep m i e l hl1). ring_paths.
  Qed.

  (** Eq. 90, steps (1)-(3): [e^{-xₙᵀq(t)} = Kₙ(t) ψ_m(t) e^{-sₙ(t)}]. *)
  Theorem supp_q_exp (m : nat) (hm : (m < Ms)%nat) (i : Fin N)
    (e : stage_supp X sep m i = true) (t : R) (ht : forall r, (r <= m)%nat -> 0 < iter_ln r t)
    : exp (- dot (X i) (q t))
      = k_point m i t * psi_stage X sep eta heta Ms m i t * exp (- s_point m i t).
  Proof.
    rewrite (supp_q_margin m hm i e t).
    set (A := sum_range (fun l => iter_ln (S l) t) (S m)).
    set (E := psi_exponent m (fun j => (Ms - S j)%nat)
                (fun j q => dot (X i) (wc (S j + q)%nat j)) t).
    assert (q : - (A + dot (X i) (w_tilde_total X sep eta heta) + E + s_point m i t)
                = - A + - dot (X i) (w_tilde_total X sep eta heta) + - E + - s_point m i t)
      by ring_paths.
    rewrite q, !exp_plus.
    rewrite (snd (exp_neg_levels (S m) t (fun r hr => ht r (leq_pred' hr)))).
    unfold k_point, tilde_beta, psi_stage, E. ring_paths.
  Qed.

  (** * 5. [S_m⁺]: eq. 88's step (1) *)

  Theorem plus_q_margin (m : nat) (hm : (m < Ms)%nat) (i : Fin N)
    (e : stage_plus X sep m i = true) (t : R)
    : dot (X i) (q t)
      = sum_range (fun l => iter_ln (S l) t) m + dot (X i) (wh m) * iter_ln (S m) t
        + sum_range (fun q => iter_ln (S (S m + q)) t * dot (X i) (wh (S m + q)%nat)) (Ms - S m)
        + sum_range (fun l => dot (X i) (hs l t)) Ms.
  Proof.
    rewrite dot_q_stage, sum_range_plus.
    set (a := fun l => iter_ln (S l) t * dot (X i) (wh l)).
    assert (hsplit : sum_range a Ms
                     = sum_range a (S m) + sum_range (fun q => a (S m + q)%nat) (Ms - S m)).
    { rewrite <- (sum_range_add a (S m) (Ms - S m)), (nat_add_sub_r_cancel hm).
      reflexivity. }
    assert (hlow : sum_range a m = sum_range (fun l => iter_ln (S l) t) m).
    { apply fold_range_ext. intros l hl. unfold a.
      rewrite (fst (plus_margin X sep m i e) l hl). ring_paths. }
    rewrite hsplit.
    change (sum_range a m + a m + sum_range (fun q => a (S m + q)%nat) (Ms - S m)
            + sum_range (fun l => dot (X i) (hs l t)) Ms
            = sum_range (fun l => iter_ln (S l) t) m + dot (X i) (wh m) * iter_ln (S m) t
              + sum_range (fun q => a (S m + q)%nat) (Ms - S m)
              + sum_range (fun l => dot (X i) (hs l t)) Ms).
    rewrite hlow. unfold a. ring_paths.
  Qed.

End QPoint.

(** * 6. Examples *)

Section Examples.

  Context `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta).

  (** With one stage, the first stage's [sₙ] is the empty sum. *)
  Example s_point_one_stage (i : Fin N) (t : R) : s_point X sep eta heta 1 0 i t = 0 := idpath.

  (** At stage [0], [Kₙ(t) = e^{-xₙᵀw̃} / t]. *)
  Example k_point_zero (i : Fin N) (t : R)
    : k_point X sep eta heta 0 i t = tilde_beta X sep eta heta i * / (1 * t) := idpath.

  (** Two stages: the triangle [Σ_{l<2} Σ_{j<l}] has the one term [(1, 0)]. *)
  Example sum_range_tri_two (f : nat -> nat -> R)
    : sum_range (fun j => sum_range (fun q => f (S j + q)%nat j) (2 - S j)) 2
      = 0 + (0 + f 1%nat 0%nat) + 0 := idpath.

End Examples.
