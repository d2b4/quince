(** [G(t) ≤ κ₂(t)] for every large integer [t], in Lemma 14 of
    Soudry et al. DeepLearning/StageGradBound proves
    [grad_part_le]: [G(t) ≤ κ₂(t)] at a time [t] where, at each point,
    [M < xₙᵀq(t)], and on [S_m] also [|sₙ| ≤ 1/2], [(3/2)Kₙ ≤ δ] and
    [3(δₙ + cₙ) ≤ 1/2]. Here all of them hold at once past the tower
    [exp∘^{Ms+1}(a)] of one level [a] ([grad_level]):

    - [a] is at least [12 aₙ + (3/2)β̃ₙ/δ] at every point, where [aₙ] is
      DeepLearning/StageQLarge's [q_level] for the target
      [A = M + 4 + 24(1/μ₊ + 1/μ₋)];
    - so [xₙᵀq(t) ≥ A] ([q_point_large]), and then [M < xₙᵀq(t)] and
      each tail term of [δₙ] is at most [1/24], since [e^{-y} ≤ 1/24]
      for [y ≥ 24];
    - [|sₙ| ≤ Σ|xₙᵀw̌_{l,m}| / ln∘ᵐ⁺¹ t] and [cₙ = Σ|xₙᵀw̌_{l,j}| / ln∘ᵐ t],
      both numerators at most [aₙ] and both levels at least [a];
    - [Kₙ = β̃ₙ / ∏_{r≤m} ln∘ʳ t ≤ β̃ₙ / t] ([iter_ln_prod_ge_x]).

    The main result is [grad_part_le_large]. That [κ₂] is summable is a
    later row.

    The stages are built by [mm_stage], which assumes excluded middle
    and countable choice.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.3, eqs. 88-92 (pp. 32-33).

    Contents:
    1. Inequalities
    2. The level
    3. The conditions past the level
    4. [G(t) ≤ κ₂(t)] for large [t]
    5. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations RangeSum Projective OrderedSquares CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Exp IteratedLog IteratedLogRecip IteratedLogStep
  AbsoluteSeries.
From Quince.DeepLearning Require Import LogisticSeparable MaxMarginStages StageTildes
  StageBlocks StageMargins StageChecks StageResidual StageQPoint StageGradBound
  StageQLarge.

Local Open Scope hierarchy_scope.

(** * 1. Inequalities *)

(** A term of a sum of nonnegative terms is at most the sum. *)
Lemma sum_range_term_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : nat -> R) (hg : forall j, 0 ≤ g j) (k n : nat) (hk : (k < n)%nat)
  : g k ≤ sum_range g n.
Proof.
  induction hk as [| n hk IH].
  - change (g k ≤ sum_range g k + g k).
    pose proof (sum_range_nonneg g k (fun j _ => hg j)). linarith.
  - change (g k ≤ sum_range g n + g n). pose proof (hg n). linarith.
Qed.

(** [24 e^{-y} ≤ 1] for [y ≥ 24], since [e^y ≥ 1 + y]. *)
Lemma exp_neg_small `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) (hy : 24 ≤ y) : exp (- y) * 24 ≤ 1.
Proof.
  pose proof (exp_ineq1_le y) as p.
  pose proof (Rmult_le_compat_l (exp (- y)) 24 (exp y) (Rlt_le_incl _ _ (exp_pos _))
                ltac:(linarith)) as k.
  assert (r : exp (- y) * exp y = 1).
  { rewrite <- exp_plus. assert (r0 : - y + y = 0) by cring_paths. rewrite r0. exact exp_0. }
  rewrite r in k. exact k.
Qed.

(** The tower [exp∘ᵏ(a)] increases with its start [a]. *)
Lemma iter_exp_start_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (k : nat) (a b : R) (h : a ≤ b) : nat_iter k exp a ≤ nat_iter k exp b.
Proof.
  induction k as [| k IH]; [exact h |].
  change (exp (nat_iter k exp a) ≤ exp (nat_iter k exp b)). exact (exp_le _ _ IH).
Qed.

Section Large.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta)
    (Ms : nat).

  Local Notation wc := (w_check X sep eta heta).
  Local Notation q := (q_stage X sep eta heta Ms).
  Local Notation S_ m := (stage_supp X sep m).
  Local Notation K := (k_point X sep eta heta).
  Local Notation s := (s_point X sep eta heta Ms).

  (** * 2. The level *)

  (** [B = 24(1/μ₊ + 1/μ₋)], so that [μ₊B ≥ 24] and [μ₋B ≥ 24]. *)
  Definition tail_shift `{lem : ExcludedMiddle} `{ua : Univalence}
      (mup mum : R) : R := 24 * (/ mup + / mum).

  (** The target [A = M + 4 + B] for [xₙᵀq(t)]. *)
  Definition grad_target `{lem : ExcludedMiddle} `{ua : Univalence}
      (M mup mum : R) : R := M + 4 + tail_shift mup mum.

  (** One point's level, [12 aₙ + (3/2) β̃ₙ / δ]. *)
  Definition point_level `{lem : ExcludedMiddle} `{ua : Univalence}
      (M mup mum delta : R) (m : nat) (i : Fin N) : R
    := 12 * q_level X sep eta heta Ms (grad_target M mup mum) m i
       + 3 / 2 * tilde_beta X sep eta heta i * / delta.

  (** [a = 1 + Σ_m Σ_n] of the points' levels. *)
  Definition grad_level `{lem : ExcludedMiddle} `{ua : Univalence} (M mup mum delta : R) : R
    := 1 + sum_range (fun m => sum_fin N (fun i => point_level M mup mum delta m i)) Ms.

  Context (M mup mum delta : R) (hmup : 0 < mup) (hmum : 0 < mum) (hM0 : 0 ≤ M)
    (hdelta0 : 0 < delta).

  Local Notation A := (grad_target M mup mum).
  Local Notation a := (grad_level M mup mum delta).

  Lemma tail_shift_ge `{lem : ExcludedMiddle} `{ua : Univalence}
      (mu : R) (hmu : (mu = mup) + (mu = mum)) : 24 ≤ mu * tail_shift mup mum.
  Proof.
    unfold tail_shift.
    pose proof (Rinv_pos _ hmup) as p. pose proof (Rinv_pos _ hmum) as p'.
    destruct hmu as [e | e]; rewrite e.
    - assert (r : mup * (24 * (/ mup + / mum)) = 24 * (mup * / mup) + 24 * (mup * / mum))
        by cring_paths.
      rewrite r, (Rinv_l mup (Rlt_neq _ hmup)).
      pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hmup) (Rlt_le_incl _ _ p')). linarith.
    - assert (r : mum * (24 * (/ mup + / mum)) = 24 * (mum * / mum) + 24 * (mum * / mup))
        by cring_paths.
      rewrite r, (Rinv_l mum (Rlt_neq _ hmum)).
      pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hmum) (Rlt_le_incl _ _ p)). linarith.
  Qed.

  Lemma tail_shift_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} : 0 ≤ tail_shift mup mum.
  Proof.
    unfold tail_shift.
    pose proof (Rinv_pos _ hmup). pose proof (Rinv_pos _ hmum). linarith.
  Qed.

  Lemma q_level_ge_1 `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (i : Fin N) : 1 ≤ q_level X sep eta heta Ms A m i.
  Proof.
    unfold q_level.
    pose proof (supp_shift_nonneg X sep eta heta Ms m i).
    pose proof (plus_coef_nonneg X sep Ms m i).
    pose proof (plus_shift_nonneg X sep eta heta Ms i). pose proof (Rabs_pos A). linarith.
  Qed.

  Lemma beta_part_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : Fin N) : 0 ≤ 3 / 2 * tilde_beta X sep eta heta i * / delta.
  Proof.
    pose proof (Rinv_pos _ hdelta0).
    pose proof (exp_pos (- dot (X i) (w_tilde_total X sep eta heta))) as b.
    change (0 < tilde_beta X sep eta heta i) in b.
    assert (k0 : 0 < 3 / 2) by linarith.
    apply Rlt_le_incl. apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat |]; assumption.
  Qed.

  Lemma point_level_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (i : Fin N) : 0 ≤ point_level M mup mum delta m i.
  Proof.
    unfold point_level. pose proof (q_level_ge_1 m i). pose proof (beta_part_nonneg i).
    linarith.
  Qed.

  (** Each point's level is below [a - 1]. *)
  Lemma point_le_level `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (hm : (m < Ms)%nat) (i : Fin N)
    : 1 + point_level M mup mum delta m i ≤ a.
  Proof.
    unfold grad_level.
    assert (k1 : point_level M mup mum delta m i
                 ≤ sum_fin N (fun i => point_level M mup mum delta m i)).
    { exact (sum_fin_term_le _ _ (point_level_nonneg m) i). }
    assert (k2 : sum_fin N (fun i => point_level M mup mum delta m i)
                 ≤ sum_range (fun m => sum_fin N (fun i => point_level M mup mum delta m i)) Ms).
    { apply (sum_range_term_le (fun m => sum_fin N (fun i => point_level M mup mum delta m i))).
      - intro j. apply sum_fin_nonneg. intro i'. exact (point_level_nonneg j i').
      - exact hm. }
    linarith.
  Qed.

  (** * 3. The conditions past the level *)

  (** [Bₙ]'s two [w̌] sums, the numerators of [cₙ] and of [sₙ]'s bound,
      are at most [aₙ]. *)
  Lemma checks_le_level `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (i : Fin N)
    : (sum_range (fun j => sum_range (fun q => Rabs (dot (X i) (wc (S j + q)%nat j)))
                             (Ms - S j)) m ≤ q_level X sep eta heta Ms A m i)
      * (sum_range (fun q => Rabs (dot (X i) (wc (S m + q)%nat m))) (Ms - S m)
         ≤ q_level X sep eta heta Ms A m i).
  Proof.
    pose proof (plus_coef_nonneg X sep Ms m i).
    pose proof (plus_shift_nonneg X sep eta heta Ms i). pose proof (Rabs_pos A).
    pose proof (Rabs_pos (dot (X i) (w_tilde_total X sep eta heta))).
    assert (a1 : 0 ≤ sum_range (fun j => sum_range (fun q => Rabs (dot (X i) (wc (S j + q)%nat j)))
                                           (Ms - S j)) m).
    { apply sum_range_nonneg. intros j _. apply sum_range_nonneg. intros q0 _.
      exact (Rabs_pos _). }
    assert (a2 : 0 ≤ sum_range (fun q => Rabs (dot (X i) (wc (S m + q)%nat m))) (Ms - S m)).
    { apply sum_range_nonneg. intros q0 _. exact (Rabs_pos _). }
    unfold q_level, supp_shift. split; linarith.
  Qed.

  (** [|sₙ| ≤ Σ_{l>m} |xₙᵀw̌_{l,m}| / ln∘ᵐ⁺¹ t] while the levels are at least [1]. *)
  Lemma s_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (hm : (m < Ms)%nat) (i : Fin N) (t : R)
    (hx : forall r, (r <= Ms)%nat -> 1 ≤ iter_ln r t)
    : Rabs (s m i t)
      ≤ sum_range (fun q => Rabs (dot (X i) (wc (S m + q)%nat m))) (Ms - S m)
        * / iter_ln (S m) t.
  Proof.
    unfold s_point. refine (Rle_trans _ _ _ (Rabs_sum_range_le _ _) _).
    rewrite sum_range_mult_r.
    apply sum_range_le. intros q0 hq.
    assert (hn : (S m + S q0 <= S Ms)%nat).
    { rewrite nat_add_succ_r. apply leq_succ.
      pose proof (nat_add_l_strictly_monotone (S m) hq) as l.
      rewrite (nat_add_sub_r_cancel hm) in l. exact (leq_succ_l l). }
    destruct (iter_ln_seg_recip_le_factor Ms t hx (S m) (S q0) hn 0%nat
                (leq_succ (leq_zero_l q0))) as [g0 g1].
    rewrite nat_add_zero_r in g1.
    rewrite Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ g0)).
    exact (Rmult_le_compat_l _ _ _ (Rabs_pos _) g1).
  Qed.

  Section Past.

  Context (t : R).

  Lemma level_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (ht : nat_iter (S Ms) exp a ≤ t) (r : nat) (hr : (r <= S Ms)%nat) : a ≤ iter_ln r t.
  Proof. exact (iter_ln_from_all (S Ms) a t ht r hr). Qed.

  Lemma levels_ge_1 `{lem : ExcludedMiddle} `{ua : Univalence}
      (ht : nat_iter (S Ms) exp a ≤ t) (r : nat) (hr : (r <= S Ms)%nat) : 1 ≤ iter_ln r t.
  Proof.
    pose proof (level_le ht r hr).
    assert (k : 0 ≤ sum_range (fun m => sum_fin N (fun i => point_level M mup mum delta m i)) Ms).
    { apply sum_range_nonneg. intros j _. apply sum_fin_nonneg. intro i.
      exact (point_level_nonneg j i). }
    unfold grad_level in *. linarith.
  Qed.

  (** [A ≤ xₙᵀq(t)] at a point of [S_m] or [S_m⁺]. *)
  Lemma target_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (ht : nat_iter (S Ms) exp a ≤ t) (m : nat) (hm : (m < Ms)%nat) (i : Fin N)
    (hi : (S_ m i = true) + (stage_plus X sep m i = true))
    : A ≤ dot (X i) (q t).
  Proof.
    apply (q_point_large X sep eta heta Ms A m hm i hi t).
    refine (Rle_trans _ _ _ (iter_exp_start_le (S Ms) _ _ _) ht).
    pose proof (point_le_level m hm i). pose proof (q_level_ge_1 m i).
    pose proof (beta_part_nonneg i). unfold point_level in *. linarith.
  Qed.

  Lemma margin_gt `{lem : ExcludedMiddle} `{ua : Univalence}
      (ht : nat_iter (S Ms) exp a ≤ t) (m : nat) (hm : (m < Ms)%nat) (i : Fin N)
    (hi : (S_ m i = true) + (stage_plus X sep m i = true))
    : M < dot (X i) (q t).
  Proof.
    pose proof (target_le ht m hm i hi). pose proof tail_shift_nonneg.
    unfold grad_target in *. linarith.
  Qed.

  (** [|sₙ| ≤ 1/2] on [S_m]. *)
  Lemma s_small `{lem : ExcludedMiddle} `{ua : Univalence}
      (ht : nat_iter (S Ms) exp a ≤ t)
      (m : nat) (hm : (m < Ms)%nat) (i : Fin N) : Rabs (s m i t) ≤ / 2.
  Proof.
    set (Ss := sum_range (fun q => Rabs (dot (X i) (wc (S m + q)%nat m))) (Ms - S m)).
    assert (hx : forall r, (r <= Ms)%nat -> 1 ≤ iter_ln r t)
      by (intros r hr; exact (levels_ge_1 ht r (leq_succ_r hr))).
    pose proof (level_le ht (S m) (leq_succ_r hm)) as l1.
    pose proof (hx (S m) hm) as l2.
    pose proof (s_abs_le m hm i t hx) as hs. fold Ss in hs.
    set (ell := iter_ln (S m) t) in *.
    assert (l0 : 0 < ell) by linarith.
    pose proof (snd (checks_le_level m i)) as c1.
    change (Ss ≤ q_level X sep eta heta Ms A m i) in c1.
    pose proof (point_le_level m hm i) as c2. pose proof (beta_part_nonneg i).
    unfold point_level in c2.
    assert (k : Ss * / ell ≤ / 2).
    { apply div_le_of_le_mult; [exact l0 |]. pose proof (q_level_ge_1 m i). linarith. }
    linarith.
  Qed.

  (** [3(δₙ + cₙ) ≤ 1/2] on [S_m]. *)
  Lemma eps_point_small `{lem : ExcludedMiddle} `{ua : Univalence}
      (ht : nat_iter (S Ms) exp a ≤ t) (m : nat) (hm : (m < Ms)%nat) (i : Fin N) (e : S_ m i = true)
    : 3 * (d_point X sep eta heta Ms mup mum i t + c_point X sep eta heta Ms m i t) ≤ / 2.
  Proof.
    assert (hc : c_point X sep eta heta Ms m i t * 12 ≤ 1).
    { pose proof (level_le ht m (leq_succ_r (leq_succ_l hm))) as l1.
      pose proof (levels_ge_1 ht m (leq_succ_r (leq_succ_l hm))) as l2.
      pose proof (fst (checks_le_level m i)) as c1.
      pose proof (point_le_level m hm i) as c2. pose proof (beta_part_nonneg i).
      pose proof (q_level_ge_1 m i).
      unfold point_level in c2.
      assert (k : c_point X sep eta heta Ms m i t ≤ / 12).
      { unfold c_point. apply div_le_of_le_mult; [linarith |]. linarith. }
      linarith. }
    assert (hd : forall mu, (mu = mup) + (mu = mum) ->
                 exp (- (mu * (dot (X i) (q t) - 3))) * 24 ≤ 1).
    { intros mu hmu. apply exp_neg_small.
      pose proof (tail_shift_ge mu hmu) as k.
      pose proof (target_le ht m hm i (inl e)) as v. unfold grad_target in v.
      assert (mu0 : 0 ≤ mu) by (destruct hmu as [r | r]; rewrite r; linarith).
      pose proof (Rmult_le_compat_l mu (tail_shift mup mum) (dot (X i) (q t) - 3) mu0
                    ltac:(linarith)). linarith. }
    pose proof (hd mup (inl idpath)). pose proof (hd mum (inr idpath)).
    unfold d_point. linarith.
  Qed.

  (** [(3/2) Kₙ ≤ δ]: [Kₙ ≤ β̃ₙ / t]. *)
  Lemma k_small `{lem : ExcludedMiddle} `{ua : Univalence}
      (ht : nat_iter (S Ms) exp a ≤ t) (m : nat) (hm : (m < Ms)%nat) (i : Fin N)
    : K m i t * (3 / 2) ≤ delta.
  Proof.
    set (y := 3 / 2 * tilde_beta X sep eta heta i * / delta).
    set (P := iter_ln_prod (S m) t).
    assert (hP : t ≤ P).
    { apply iter_ln_prod_ge_x. intros r hr.
      exact (levels_ge_1 ht r (leq_trans hr (leq_succ_r (leq_succ_l hm)))). }
    pose proof (level_le ht 0 (leq_zero_l _)) as l0. change (a ≤ t) in l0.
    pose proof (point_le_level m hm i) as c2. pose proof (q_level_ge_1 m i).
    change (1 + (12 * q_level X sep eta heta Ms A m i + y) ≤ a) in c2.
    assert (yP : y ≤ P) by linarith.
    pose proof (beta_part_nonneg i) as y0. change (0 ≤ y) in y0.
    assert (P0 : 0 < P) by linarith.
    assert (ey : y * delta = 3 / 2 * tilde_beta X sep eta heta i).
    { unfold y.
      assert (r : 3 / 2 * tilde_beta X sep eta heta i * / delta * delta
                  = 3 / 2 * tilde_beta X sep eta heta i * (delta * / delta)) by cring_paths.
      rewrite r, (Rinv_l delta (Rlt_neq _ hdelta0)). cring_paths. }
    assert (r : K m i t * (3 / 2) = y * delta * / P).
    { rewrite ey. unfold k_point, P. cring_paths. }
    rewrite r. apply div_le_of_le_mult; [exact P0 |].
    pose proof (Rmult_le_compat_l delta y P (Rlt_le_incl _ _ hdelta0) yP) as k.
    assert (r' : delta * y = y * delta) by cring_paths. rewrite r' in k. exact k.
  Qed.

  End Past.

  (** * 4. [G(t) ≤ κ₂(t)] for large [t] *)

  Context (dl : R -> R) (up um : R) (hneg : forall u, dl u < 0) (hupM : up ≤ M) (humM : um ≤ M)
    (hdelta : forall u, u ≤ M -> delta ≤ - dl u).

  (** Eqs. 88-92: [G(t) ≤ κ₂(t)] at every integer [t ≥ exp∘^{Ms+1}(a)]. *)
  Theorem grad_part_le_large `{lem : ExcludedMiddle} `{ua : Univalence}
      (htp : forall u, up < u -> - dl u ≤ (1 + exp (- (mup * u))) * exp (- u))
      (htm : forall u, um < u -> (1 - exp (- (mum * u))) * exp (- u) ≤ - dl u)
      (hMm : exp (- (mum * M)) ≤ / 2) (L : R) (w0 : fvec (R := R) d) (t : nat)
    (hM : st_K X (mm_stage X sep Ms) = 0%nat) (hL : / L = eta)
    (ht : nat_iter (S Ms) exp a ≤ INR t)
    : grad_part X sep eta heta dl L w0 Ms t ≤ kappa2 X sep eta heta Ms mup mum (INR t).
  Proof.
    apply (grad_part_le X sep eta heta Ms dl mup mum up um M delta hneg hmup hmum htp htm
             hupM humM hM0 hMm hdelta L w0 t hM hL).
    - intros r hr. exact (levels_ge_1 (INR t) ht r (leq_succ_r hr)).
    - intros m i hm e.
      pose proof (s_small (INR t) ht m hm i) as k.
      pose proof (Rle_abs (s m i (INR t))) as k1.
      pose proof (Rle_abs (- s m i (INR t))) as k2. rewrite Rabs_Ropp in k2.
      refine (((_, _), eps_point_small (INR t) ht m hm i e), k_small (INR t) ht m hm i); linarith.
    - intros m i hm hi. exact (margin_gt (INR t) ht m hm i hi).
  Qed.

End Large.

(** * 5. Examples *)

Section Examples.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta).

  (** [B], unfolded at [μ₊ = μ₋ = 1]. *)
  Example tail_shift_one `{lem : ExcludedMiddle} `{ua : Univalence}
      : tail_shift 1 1 = 24 * (/ 1 + / 1) := idpath.

  (** The target with [M = 0]. *)
  Example grad_target_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (mup mum : R) : grad_target 0 mup mum = 0 + 4 + tail_shift mup mum
    := idpath.

  (** One point's level, unfolded. *)
  Example point_level_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
      (Ms : nat) (M mup mum delta : R) (m : nat) (i : Fin N)
    : point_level X sep eta heta Ms M mup mum delta m i
      = 12 * q_level X sep eta heta Ms (grad_target M mup mum) m i
        + 3 / 2 * tilde_beta X sep eta heta i * / delta := idpath.

  (** With no stages, the level is [1 + 0]. *)
  Example grad_level_no_stages `{lem : ExcludedMiddle} `{ua : Univalence} (M mup mum delta : R)
    : grad_level X sep eta heta 0 M mup mum delta = 1 + 0 := idpath.

End Examples.
