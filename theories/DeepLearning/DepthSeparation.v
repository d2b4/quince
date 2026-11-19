(** Depth separation, in the sup form. A one-variable ReLU network whose
    hidden layers have width at most [w], of depth at most [L + 1], has
    a knot list on [[a, b]] with fewer than [2 (w + 1)ᴸ] knots
    ([ffnet_knots]): each hidden layer keeps its input knots [l] and
    adds [length l + 2] chord zeros per unit
    (DeepLearning/ReluPiecewiseLinear's [succ_zeros]), so it multiplies
    [length l + 2] by at most [w + 1]. Fewer than [2ᵏ] knots miss one of
    the [2ᵏ] cells of mesh [2⁻ᵏ] in [[0, 1]] ([knots_miss_cell], by
    bisection, the knots below and above the midpoint being counted
    apart). On a knot-free cell the network is affine, while [Δᵏ⁺¹]
    (DeepLearning/Triangle) is [0], [1], [0] at its ends and midpoint,
    so the two are [1/2] apart at one of the three points
    ([affine_misses_peak], [depth_separation_sup]). So when
    [2 (w + 1)ᴸ ≤ 2ᵏ], no such network comes within [1/2] of [Δᵏ⁺¹],
    which is one of depth [k + 2] and width [3] ([depth_separation]).

    Original, following Telgarsky, *Deep learning theory lecture
    notes*, version 2021-10-27 v0.0-e7150f2d, section 5.2: Theorem 5.1,
    p. 35, in the sup form and with widths bounded uniformly, and
    Lemma 5.1, p. 36, for counting the affine pieces layer by layer.
    Here [L] counts the hidden layers, [k] is any number with
    [2 (w + 1)ᴸ ≤ 2ᵏ], and the input has one variable; Theorem 5.1's
    own form, [Δ^{L²+2}] against at most [2ᴸ] nodes, is not stated.
    Telgarsky, "Benefits of depth in neural networks", COLT 2016 (arXiv
    1602.04485v2), Theorem 1.1, p. 2, is the [L¹] separation over
    [[0, 1]ᵈ] for semi-algebraic gates and boosted trees, with [1/64];
    the file has only the univariate ReLU sup form. The count
    here, [length l + 2 ≤ 2 (w + 1)ᴸ], is cruder than Lemma 5.1's.

    Contents:
    1. Counting knots
    2. A cell free of knots
    3. Missing the triangle's peaks

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListLength FinSets Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.DeepLearning Require Import Feedforward PiecewiseLinear ReluPiecewiseLinear
  NetworkPiecewiseLinear Triangle.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Counting knots *)

Lemma ffnet_depth_succ {n m : nat} (N : ffnet n m) : ffnet_depth N = S (nat_pred (ffnet_depth N)).
Proof. destruct N; reflexivity. Qed.

(** Through a network whose hidden layers have width at most [w], the
    knot list [l] of piecewise-linear inputs becomes one with
    [length l' + 2 ≤ (w + 1)ʰ (length l + 2)], [h] the number of hidden
    layers. *)
Theorem ffnet_knots_vec `{lem : ExcludedMiddle} `{ua : Univalence}
  {n m : nat} (N : ffnet n m) (w : nat) (hw : ffnet_width_le N w)
  (X : R -> fvec (R := R) n) (a b : R) (l : list R) (hX : IsPwlVecOn X a b l)
  : {l' : list R & (IsPwlVecOn (fun x => ffnet_eval relu N (X x)) a b l'
      * (nat_add (length l') 2
         <= nat_mul (nat_pow (S w) (nat_pred (ffnet_depth N))) (nat_add (length l) 2))%nat)%type}.
Proof.
  revert X l hX. induction N as [n m W c | n h m W c N IH]; intros X l hX.
  - refine (l; (pwl_affine_vec W c X a b l hX, _)).
  - destruct hw as [hh hw].
    destruct (IH hw _ _ (pwl_relu_vec _ a b l (pwl_affine_vec W c X a b l hX)))
      as [l' [hl' hlen]].
    refine (l'; (hl', leq_trans hlen _)).
    change (nat_pred (ffnet_depth (ffnet_layer W c N))) with (ffnet_depth N).
    rewrite (ffnet_depth_succ N).
    set (p := nat_pred (ffnet_depth N)).
    change (nat_pred p.+1) with p.
    change (nat_pow (S w) (S p)) with (nat_mul (S w) (nat_pow (S w) p)).
    apply INR_le_inv. rewrite !INR_mul_nat, !INR_add, length_app, INR_add.
    rewrite (length_fin_concat h _ _ (fun i => length_succ_zeros _ (a :: b :: l))), INR_mul_nat.
    pose proof (INR_le _ _ hh) as hh'.
    pose proof (INR_nonneg (nat_pow (S w) p)) as hp.
    pose proof (INR_nonneg (length l)) as hl.
    set (P := INR (nat_pow (S w) p)) in *. set (L := INR (length l)) in *.
    cbn [INR length]. fold L.
    assert (e : (1 + INR w) * P * (L + (1 + (1 + 0)))
                = P * ((1 + INR w) * (L + (1 + (1 + 0))))) by cring_paths.
    rewrite e. apply Rmult_le_compat_l; [exact hp|].
    assert (0 ≤ (INR w - INR h) * (L + (1 + (1 + 0)))) by (apply Rmult_le_pos; linarith).
    assert (e' : (1 + INR w) * (L + (1 + (1 + 0)))
                 = L + INR h * (1 + (1 + L)) + (1 + (1 + 0))
                   + (INR w - INR h) * (L + (1 + (1 + 0)))) by cring_paths.
    rewrite e'. linarith.
Qed.

(** A one-variable network of width at most [w] and depth at most
    [L + 1] has a knot list on [[a, b]] of length below [2 (w + 1)ᴸ]. *)
Corollary ffnet_knots `{lem : ExcludedMiddle} `{ua : Univalence}
  (w L : nat) (N : ffnet 1 1) (hw : ffnet_width_le N w)
  (hL : (ffnet_depth N <= S L)%nat) (a b : R)
  : {l : list R & (IsPwlOn (net1 N) a b l
      * (nat_add (length l) 2 <= nat_mul (nat_pow (S w) L) 2)%nat)%type}.
Proof.
  destruct (ffnet_knots_vec N w hw (fun x _ => x) a b nil (fun _ => pwl_id a b nil))
    as [l [hl hlen]].
  refine (l; (hl fin_last, leq_trans hlen _)).
  apply nat_mul_r_monotone, nat_pow_l_monotone, leq_pred'.
  rewrite <- ffnet_depth_succ. exact hL.
Qed.

(** * 2. A cell free of knots *)

(** The points of [l] below [m] and those at or above it. *)
Lemma list_split_at `{lem : ExcludedMiddle} `{ua : Univalence} (m : R) (l : list R)
  : {lL : list R & {lR : list R & ((nat_add (length lL) (length lR) = length l)
      * (forall t, InList t l -> InList t lL + InList t lR)
      * (forall t, InList t lL -> t < m) * (forall t, InList t lR -> m ≤ t))%type}}.
Proof.
  induction l as [|p l [lL [lR [[[e hin] hL] hR]]]].
  - exact (nil; (nil; (((idpath, fun t ht => Empty_rec ht), fun t ht => Empty_rec ht),
                       fun t ht => Empty_rec ht))).
  - destruct (Rle_lt_dec m p) as [hp | hp].
    + refine (lL; (p :: lR; (((_, _), hL), _))).
      * cbn [length]. rewrite nat_add_succ_r. exact (ap S e).
      * intros t [ht | ht].
        -- right. left. exact ht.
        -- destruct (hin t ht) as [h | h]; [left; exact h | right; right; exact h].
      * intros t [ht | ht]; [destruct ht; exact hp | exact (hR t ht)].
    + refine (p :: lL; (lR; (((_, _), _), hR))).
      * exact (ap S e).
      * intros t [ht | ht].
        -- left. left. exact ht.
        -- destruct (hin t ht) as [h | h]; [left; right; exact h | right; exact h].
      * intros t [ht | ht]; [destruct ht; exact hp | exact (hL t ht)].
Qed.

(** Fewer than [2ᵏ] knots miss one of the [2ᵏ] cells of width [d] from
    [c]: split at the midpoint, and one half has fewer than [2ᵏ⁻¹]. *)
Lemma knots_miss_cell `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat)
  : forall (c d : R) (hd : 0 < d) (l : list R) (hl : (length l < nat_pow 2 k)%nat),
    {j : nat & ((INR j + 1 ≤ pow 2 k)
                * knot_free l (c + INR j * d) (c + (INR j + 1) * d))%type}.
Proof.
  induction k as [|k IH]; intros c d hd l hl.
  - destruct l as [|t l].
    + refine (0%nat; (_, knot_free_nil _ _)). rewrite pow_0. cbn [INR].
      apply Rle_of_eq. cring_paths.
    + destruct (not_lt_zero_r _ (leq_pred' hl)).
  - set (m := c + pow 2 k * d).
    destruct (list_split_at m l) as [lL [lR [[[e hin] hL] hR]]].
    pose proof (pow_lt 2 k ltac:(linarith)) as hp.
    pose proof (INR_le _ _ hl) as hl'.
    change (nat_pow 2 (S k)) with (nat_mul 2 (nat_pow 2 k)) in hl'.
    rewrite INR_mul_nat, (INR_nat_pow 2), INR_2 in hl'. cbn [INR] in hl'. rewrite <- e, INR_add in hl'.
    destruct (leq_dichotomy (nat_pow 2 k) (length lL)) as [hge | hlt].
    + (* the right half has fewer than [2ᵏ] *)
      assert (hlR : (length lR < nat_pow 2 k)%nat).
      { apply INR_le_inv. pose proof (INR_le _ _ hge) as hge'. rewrite (INR_nat_pow 2), INR_2 in hge' |- *.
        cbn [INR]. linarith. }
      destruct (IH m d hd lR hlR) as [j [hj hkf]].
      refine (nat_add (nat_pow 2 k) j; (_, _)).
      * rewrite INR_add, (INR_nat_pow 2), INR_2, pow_S. linarith.
      * rewrite INR_add, (INR_nat_pow 2), INR_2.
        assert (e1 : c + (pow 2 k + INR j) * d = m + INR j * d) by (unfold m; cring_paths).
        assert (e2 : c + (pow 2 k + INR j + 1) * d = m + (INR j + 1) * d)
          by (unfold m; cring_paths).
        rewrite e1, e2. intros t ht h1 h2.
        destruct (hin t ht) as [tL | tR]; [| exact (hkf t tR h1 h2)].
        pose proof (hL t tL). pose proof (Rmult_le_pos _ _ (INR_nonneg j) (Rlt_le_incl _ _ hd)).
        linarith.
    + destruct (IH c d hd lL hlt) as [j [hj hkf]].
      refine (j; (_, _)).
      * rewrite pow_S. linarith.
      * intros t ht h1 h2.
        destruct (hin t ht) as [tL | tR]; [exact (hkf t tL h1 h2)|].
        pose proof (hR t tR).
        pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hd) hj).
        unfold m in *. linarith.
Qed.

(** * 3. Missing the triangle's peaks *)

(** A value [v] at a midpoint that is the mean of the values [u] and [w]
    at the ends is [1/2] from [1], or one of [u], [w] is [1/2] from [0]. *)
Lemma affine_misses_peak `{lem : ExcludedMiddle} `{ua : Univalence} (u v w : R) (e : 2 * v = u + w)
  : ((/ 2 ≤ Rabs u) + (/ 2 ≤ Rabs w) + (/ 2 ≤ Rabs (v - 1)))%type.
Proof.
  destruct (Rle_lt_dec (/ 2) (Rabs u)) as [h | hu]; [exact (inl (inl h))|].
  destruct (Rle_lt_dec (/ 2) (Rabs w)) as [h | hw]; [exact (inl (inr h))|].
  right. rewrite Rabs_minus_sym.
  pose proof (Rle_abs u). pose proof (Rle_abs w). pose proof (Rle_abs (1 - v)).
  linarith.
Qed.

(** Depth separation, in the sup form: if [2 (w + 1)ᴸ ≤ 2ᵏ], every
    one-variable ReLU network of width at most [w] and depth at most
    [L + 1] is at least [1/2] from [Δᵏ⁺¹] at some point of [[0, 1]],
    while [Δᵏ⁺¹] is a network of depth [k + 2] and width [3]
    ([tri_iter_net]). *)
Theorem depth_separation_sup `{lem : ExcludedMiddle} `{ua : Univalence} (w L k : nat)
  (hk : (nat_mul (nat_pow (S w) L) 2 <= nat_pow 2 k)%nat)
  (N : ffnet 1 1) (hw : ffnet_width_le N w) (hL : (ffnet_depth N <= S L)%nat)
  : {x : R & ((0 ≤ x) * (x ≤ 1) * (/ 2 ≤ Rabs (net1 N x - tri_iter (S k) x)))%type}.
Proof.
  destruct (ffnet_knots w L N hw hL 0 1) as [l [hpwl hlen]].
  assert (hl : (length l < nat_pow 2 k)%nat).
  { refine (leq_trans _ (leq_trans hlen hk)). rewrite nat_add_comm. exact (leq_succ_r (leq_refl _)). }
  pose proof (pow_lt 2 k ltac:(linarith)) as hp.
  set (d := / pow 2 k).
  assert (hd : 0 < d) by exact (Rinv_pos _ hp).
  destruct (knots_miss_cell k 0 d hd l hl) as [j [hj hkf]].
  assert (hpd : pow 2 k * d = 1) by exact (Rinv_l _ (Rlt_neq _ hp)).
  assert (h2 : 2 * / 2 = 1) by (apply Rinv_l, Rlt_neq; linarith).
  pose proof (pow_S 2 k) as hS.
  pose proof (INR_nonneg j) as hj0.
  (* The ends and the midpoint of the knot-free cell. *)
  set (x := 0 + INR j * d) in *. set (y := 0 + (INR j + 1) * d) in *.
  set (z := 0 + (INR j + / 2) * d).
  assert (ex : tri_iter (S k) x = 0).
  { apply (fst (tri_grid (S k)) j x).
    - rewrite hS. linarith.
    - rewrite hS. transitivity (2 * INR j * (pow 2 k * d)); [unfold x; cring_paths|].
      rewrite hpd. cring_paths. }
  assert (ey : tri_iter (S k) y = 0).
  { apply (fst (tri_grid (S k)) (S j) y).
    - rewrite hS. cbn [INR]. linarith.
    - rewrite hS. transitivity (2 * (1 + INR j) * (pow 2 k * d)); [unfold y; cring_paths|].
      rewrite hpd. cbn [INR]. cring_paths. }
  assert (ez : tri_iter (S k) z = 1).
  { apply (snd (tri_grid (S k)) j z).
    - rewrite hS. linarith.
    - rewrite hS. transitivity ((2 * INR j + 2 * / 2) * (pow 2 k * d)); [unfold z; cring_paths|].
      rewrite h2, hpd. cring_paths. }
  assert (hxz : x ≤ z) by (unfold x, z; apply Rplus_le_compat_l, Rmult_le_compat_r; linarith).
  assert (hzy : z ≤ y) by (unfold y, z; apply Rplus_le_compat_l, Rmult_le_compat_r; linarith).
  assert (hx0 : 0 ≤ x) by (unfold x; pose proof (Rmult_le_pos _ _ hj0 (Rlt_le_incl _ _ hd)); linarith).
  assert (hy1 : y ≤ 1).
  { unfold y. pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hd) hj) as h.
    rewrite hpd in h. linarith. }
  (* The network is affine on the cell, so its midpoint value is the mean. *)
  pose proof (hpwl x z y hx0 hxz hzy hy1 hkf) as hmid.
  assert (em : 2 * net1 N z = net1 N x + net1 N y).
  { assert (e1 : y - x = d) by (unfold x, y; cring_paths).
    assert (e2 : y - z = (1 - / 2) * d) by (unfold y, z; cring_paths).
    assert (e3 : z - x = / 2 * d) by (unfold x, z; cring_paths).
    rewrite e1, e2, e3 in hmid.
    transitivity (2 * pow 2 k * (d * net1 N z)).
    { transitivity (2 * (pow 2 k * d) * net1 N z); [rewrite hpd; cring_paths | cring_paths]. }
    rewrite hmid.
    transitivity ((2 - 2 * / 2) * (pow 2 k * d) * net1 N x + (2 * / 2) * (pow 2 k * d) * net1 N y);
      [cring_paths|].
    rewrite h2, hpd. cring_paths. }
  destruct (affine_misses_peak _ _ _ em) as [[h | h] | h].
  - refine (x; ((hx0, _), _)); [linarith|].
    rewrite ex. assert (e : net1 N x - 0 = net1 N x) by cring_paths. rewrite e. exact h.
  - refine (y; ((_, hy1), _)); [linarith|].
    rewrite ey. assert (e : net1 N y - 0 = net1 N y) by cring_paths. rewrite e. exact h.
  - refine (z; ((_, _), _)); [linarith | linarith |].
    rewrite ez. exact h.
Qed.

(** The separation with its witness: when [2 (w + 1)ᴸ ≤ 2ᵏ], a ReLU
    network of depth [k + 2] and width [3] is [1/2] away, somewhere on
    [[0, 1]], from every network of width at most [w] and depth at most
    [L + 1]. With [w = 3] it needs [k ≥ 2L + 1]. *)
Corollary depth_separation `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (w L k : nat)
  (hk : (nat_mul (nat_pow (S w) L) 2 <= nat_pow 2 k)%nat)
  : {M : ffnet 1 1 & ((ffnet_depth M = S (S k)) * ffnet_width_le M 3
      * forall N : ffnet 1 1, ffnet_width_le N w -> (ffnet_depth N <= S L)%nat
        -> {x : R & ((0 ≤ x) * (x ≤ 1) * (/ 2 ≤ Rabs (net1 N x - net1 M x)))%type})%type}.
Proof.
  destruct (tri_iter_net (S k)) as [M [[hd hw3] hM]].
  refine (M; ((hd, hw3), _)). intros N hw hL.
  destruct (depth_separation_sup w L k hk N hw hL) as [x [[h0 h1] h]].
  refine (x; ((h0, h1), _)). rewrite hM. exact h.
Qed.
