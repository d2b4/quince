(** The triangle map [Δ], [2x] on [[0, 1/2]] and [2 - 2x] on [[1/2, 1]],
    written with three ReLUs, and its iterates [Δᵏ]. On the grid of
    mesh [2⁻ᵏ], [Δᵏ] is [0] at the even points [2j / 2ᵏ] and [1] at the
    odd points [(2j + 1) / 2ᵏ] ([tri_iter_even], [tri_iter_odd]): since
    [Δᵏ⁺¹ = Δᵏ ∘ Δ], and [Δ] maps the point [m / 2ᵏ⁺¹] to [m / 2ᵏ] on
    the left half and to [(2ᵏ⁺¹ - m) / 2ᵏ], of the same parity, on the
    right half. Between them it is linear, rising on [[2j, 2j + 1] / 2ᵏ]
    and falling on [[2j + 1, 2j + 2] / 2ᵏ] ([tri_cell]). [Δᵏ] is a ReLU network of depth [k + 1] whose hidden
    layers have width [3] ([tri_iter_net]), by composing [k] copies of
    the network of [Δ].

    Original, following Telgarsky, *Deep learning theory lecture
    notes*, version 2021-10-27 v0.0-e7150f2d, section 5.1, p. 34,
    for [Δ] as three ReLUs and Proposition 5.1, pp. 34-35, whose proof
    peels [Δ] from the right as here. The proposition's formula
    [Δᴸ(x) = Δ(⟨2ᴸ⁻¹ x⟩)] is not stated: the file has its values on the
    grid and [tri_cell]. Remark 5.3 and Theorem 5.1 count two layers per
    [Δ], [3L² + 6] nodes in [2L² + 4] layers; [tri_iter_net] merges the
    affine maps, for one layer of width [3] per [Δ]. Telgarsky, "Benefits
    of depth in neural networks", COLT 2016 (arXiv 1602.04485v2), proof
    of Theorem 1.1, p. 9, builds its iterates from another map,
    [σ(2σ(z) - 4σ(z - 1/2))] of Lemma 3.10, not used here.

    Contents:
    1. The triangle map
    2. Its iterates on the grid
    3. Its iterates as networks

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Parts Pow Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.DeepLearning Require Import Feedforward NetworkPiecewiseLinear.

Local Open Scope hierarchy_scope.

(** * 1. The triangle map *)

Definition tri_map `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : R := 2 * relu x - 2 * 2 * relu (x - / 2) + 2 * relu (x - 1).

Example tri_at `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
  : tri_map x = 2 * pos_part x - 2 * 2 * pos_part (x - / 2) + 2 * pos_part (x - 1)
  := idpath.

Lemma tri_left `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (h0 : 0 ≤ x) (h1 : x ≤ / 2) : tri_map x = 2 * x.
Proof.
  unfold tri_map, relu.
  rewrite (pos_part_of_nonneg x h0), (pos_part_of_nonpos (x - / 2) ltac:(linarith)),
    (pos_part_of_nonpos (x - 1) ltac:(linarith)).
  cring_paths.
Qed.

Lemma tri_right `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (h0 : / 2 ≤ x) (h1 : x ≤ 1) : tri_map x = 2 - 2 * x.
Proof.
  unfold tri_map, relu.
  rewrite (pos_part_of_nonneg x ltac:(linarith)), (pos_part_of_nonneg (x - / 2) ltac:(linarith)),
    (pos_part_of_nonpos (x - 1) ltac:(linarith)).
  cfield_paths. repeat split; positivity.
Qed.

Lemma tri_unit `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (h0 : 0 ≤ x) (h1 : x ≤ 1) : ((0 ≤ tri_map x) * (tri_map x ≤ 1))%type.
Proof.
  destruct (Rle_lt_dec x (/ 2)) as [h | h].
  - rewrite (tri_left x h0 h). split; linarith.
  - rewrite (tri_right x (Rlt_le_incl _ _ h) h1). split; linarith.
Qed.

Fixpoint tri_iter `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (x : R) : R
  := match k with
     | O => x
     | S k' => tri_map (tri_iter k' x)
     end.

Example tri_iter_two `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : tri_iter 2 x = tri_map (tri_map x) := idpath.

Lemma tri_iter_succ `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) (x : R) : tri_iter (S k) x = tri_iter k (tri_map x).
Proof. induction k as [|k IH]; [reflexivity|]. exact (ap tri_map IH). Qed.

(** * 2. Its iterates on the grid *)

(** From [x q ≤ y q] with [q > 0], [x ≤ y]. *)
Local Lemma le_of_mult_le_r `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y q : R) (hq : 0 < q) (h : x * q ≤ y * q) : x ≤ y.
Proof.
  destruct (Rle_lt_dec x y) as [h' | h']; [exact h'|].
  pose proof (Rmult_lt_compat_r q y x hq h'). linarith.
Qed.

(** The grid points, with [x 2ᵏ] in place of [x]. *)
Lemma tri_grid `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat)
  : prod (forall (j : nat) (x : R), 2 * INR j ≤ pow 2 k -> x * pow 2 k = 2 * INR j
           -> tri_iter k x = 0)
      (forall (j : nat) (x : R), 2 * INR j + 1 ≤ pow 2 k -> x * pow 2 k = 2 * INR j + 1
           -> tri_iter k x = 1).
Proof.
  induction k as [|k [IHe IHo]].
  - change (pow 2 0) with (1 : R). split; intros j x hj hx; cbn [tri_iter].
    + assert (e : x * 1 = x) by cring_paths. rewrite e in hx.
      destruct j as [|j].
      * rewrite hx. change (2 * (0 : R) = 0). cring_paths.
      * change (INR (S j)) with (1 + INR j) in hj. pose proof (INR_nonneg j).
        assert (c : Empty) by (apply (Rlt_not_le _ _ (Rlt_0_1)); linarith). destruct c.
    + assert (e : x * 1 = x) by cring_paths. rewrite e in hx.
      pose proof (INR_nonneg j). apply Rle_antisym; linarith.
  - pose proof (pow_lt 2 k Rlt_0_2) as hp.
    set (p := pow 2 k) in *.
    assert (ep : pow 2 (S k) = 2 * p) by exact (pow_S 2 k).
    assert (eN : INR (nat_pow 2 k) = p).
    { rewrite INR_nat_pow. apply (ap (fun y => pow y k)). cbn. cring_paths. }
    assert (h2p : 0 < 2 * p) by linarith.
    assert (ehalf : / 2 * (2 * p) = p).
    { cfield_paths. repeat split; positivity. }
    split; intros j x hj hx; rewrite ep in hj, hx; rewrite tri_iter_succ;
      pose proof (INR_nonneg j) as hj0.
    + assert (h0 : 0 ≤ x)
        by (apply (le_of_mult_le_r 0 x (2 * p) h2p); rewrite hx; linarith).
      destruct (Rle_lt_dec x (/ 2)) as [hx2 | hx2].
      * rewrite (tri_left x h0 hx2).
        pose proof (Rmult_le_compat_r (2 * p) x (/ 2) (Rlt_le_incl _ _ h2p) hx2) as k1.
        apply (IHe j); [linarith|].
        transitivity (x * (2 * p)); [cring_paths | exact hx].
      * assert (h1 : x ≤ 1)
          by (apply (le_of_mult_le_r x 1 (2 * p) h2p); rewrite hx; linarith).
        rewrite (tri_right x (Rlt_le_incl _ _ hx2) h1).
        pose proof (Rmult_le_compat_r (2 * p) (/ 2) x (Rlt_le_incl _ _ h2p)
                      (Rlt_le_incl _ _ hx2)) as k1.
        assert (hjN : (j <= nat_pow 2 k)%nat) by (apply INR_le_inv; linarith).
        destruct (equiv_leq_add j (nat_pow 2 k) hjN) as [j' ej].
        pose proof (ap INR ej) as ej'. rewrite INR_add, eN in ej'.
        apply (IHe j'); [linarith|].
        transitivity (2 * p - x * (2 * p)); [cring_paths|].
        rewrite hx. apply Rle_antisym; linarith.
    + assert (h0 : 0 ≤ x)
        by (apply (le_of_mult_le_r 0 x (2 * p) h2p); rewrite hx; linarith).
      destruct (Rle_lt_dec x (/ 2)) as [hx2 | hx2].
      * rewrite (tri_left x h0 hx2).
        pose proof (Rmult_le_compat_r (2 * p) x (/ 2) (Rlt_le_incl _ _ h2p) hx2) as k1.
        apply (IHo j); [linarith|].
        transitivity (x * (2 * p)); [cring_paths | exact hx].
      * assert (h1 : x ≤ 1)
          by (apply (le_of_mult_le_r x 1 (2 * p) h2p); rewrite hx; linarith).
        rewrite (tri_right x (Rlt_le_incl _ _ hx2) h1).
        pose proof (Rmult_le_compat_r (2 * p) (/ 2) x (Rlt_le_incl _ _ h2p)
                      (Rlt_le_incl _ _ hx2)) as k1.
        destruct (leq_dichotomy (nat_pow 2 k) j) as [hNj | hjN].
        { pose proof (INR_le _ _ hNj) as c. rewrite eN in c.
          assert (c' : Empty) by (apply (Rlt_not_le _ _ (Rlt_0_1)); linarith). destruct c'. }
        destruct (equiv_leq_add (S j) (nat_pow 2 k) hjN) as [j' ej].
        pose proof (ap INR ej) as ej'. rewrite INR_add, eN in ej'.
        change (INR (S j)) with (1 + INR j) in ej'.
        apply (IHo j'); [linarith|].
        transitivity (2 * p - x * (2 * p)); [cring_paths|].
        rewrite hx. apply Rle_antisym; linarith.
Qed.

(** Inside a cell: [Δᵏ] rises from [0] to [1] over [[2j, 2j + 1] / 2ᵏ]
    and falls back over [[2j + 1, 2j + 2] / 2ᵏ], linearly. *)
Lemma tri_cell `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat)
  : prod (forall (j : nat) (s x : R), 0 ≤ s -> s ≤ 1 -> 2 * INR j + s ≤ pow 2 k
           -> x * pow 2 k = 2 * INR j + s -> tri_iter k x = s)
      (forall (j : nat) (s x : R), 0 ≤ s -> s ≤ 1 -> 2 * INR j + 1 + s ≤ pow 2 k
           -> x * pow 2 k = 2 * INR j + 1 + s -> tri_iter k x = 1 - s).
Proof.
  induction k as [|k [IHe IHo]].
  - change (pow 2 0) with (1 : R). split; intros j s x hs0 hs1 hj hx; cbn [tri_iter].
    + assert (e : x * 1 = x) by cring_paths. rewrite e in hx.
      destruct j as [|j].
      * rewrite hx. change (2 * (0 : R) + s = s). cring_paths.
      * change (INR (S j)) with (1 + INR j) in hj. pose proof (INR_nonneg j).
        assert (c : Empty) by (apply (Rlt_not_le _ _ (Rlt_0_1)); linarith). destruct c.
    + assert (e : x * 1 = x) by cring_paths. rewrite e in hx.
      pose proof (INR_nonneg j). apply Rle_antisym; linarith.
  - pose proof (pow_lt 2 k Rlt_0_2) as hp.
    set (p := pow 2 k) in *.
    assert (ep : pow 2 (S k) = 2 * p) by exact (pow_S 2 k).
    assert (eN : INR (nat_pow 2 k) = p).
    { rewrite INR_nat_pow. apply (ap (fun y => pow y k)). cbn. cring_paths. }
    assert (h2p : 0 < 2 * p) by linarith.
    split; intros j s x hs0 hs1 hj hx; rewrite ep in hj, hx; rewrite tri_iter_succ;
      pose proof (INR_nonneg j) as hj0.
    + assert (h0 : 0 ≤ x)
        by (apply (le_of_mult_le_r 0 x (2 * p) h2p); rewrite hx; linarith).
      assert (h1 : x ≤ 1)
        by (apply (le_of_mult_le_r x 1 (2 * p) h2p); rewrite hx; linarith).
      destruct (Rle_lt_dec x (/ 2)) as [hx2 | hx2].
      * rewrite (tri_left x h0 hx2).
        pose proof (Rmult_le_compat_r (2 * p) x (/ 2) (Rlt_le_incl _ _ h2p) hx2) as k1.
        apply (IHe j); [exact hs0 | exact hs1 | linarith |].
        transitivity (x * (2 * p)); [cring_paths | exact hx].
      * rewrite (tri_right x (Rlt_le_incl _ _ hx2) h1).
        pose proof (Rmult_le_compat_r (2 * p) (/ 2) x (Rlt_le_incl _ _ h2p)
                      (Rlt_le_incl _ _ hx2)) as k1.
        destruct (leq_dichotomy (nat_pow 2 k) j) as [hNj | hjN].
        { (* the last point, [x = 1] *)
          pose proof (INR_le _ _ hNj) as c. rewrite eN in c.
          assert (es : s = 0) by (apply Rle_antisym; linarith).
          rewrite es. apply (IHe 0%nat 0); [exact (Rle_refl 0) | linarith | cbn [INR]; linarith |].
          cbn [INR]. transitivity (2 * p - x * (2 * p)); [cring_paths|].
          rewrite hx. apply Rle_antisym; linarith. }
        destruct (equiv_leq_add (S j) (nat_pow 2 k) hjN) as [j' ej].
        pose proof (ap INR ej) as ej'. rewrite INR_add, eN in ej'.
        change (INR (S j)) with (1 + INR j) in ej'.
        assert (es : s = 1 - (1 - s)) by cring_paths. rewrite es.
        apply (IHo j' (1 - s)); [linarith | linarith | linarith |].
        transitivity (2 * p - x * (2 * p)); [cring_paths|].
        rewrite hx. apply Rle_antisym; linarith.
    + assert (h0 : 0 ≤ x)
        by (apply (le_of_mult_le_r 0 x (2 * p) h2p); rewrite hx; linarith).
      assert (h1 : x ≤ 1)
        by (apply (le_of_mult_le_r x 1 (2 * p) h2p); rewrite hx; linarith).
      destruct (Rle_lt_dec x (/ 2)) as [hx2 | hx2].
      * rewrite (tri_left x h0 hx2).
        pose proof (Rmult_le_compat_r (2 * p) x (/ 2) (Rlt_le_incl _ _ h2p) hx2) as k1.
        apply (IHo j); [exact hs0 | exact hs1 | linarith |].
        transitivity (x * (2 * p)); [cring_paths | exact hx].
      * rewrite (tri_right x (Rlt_le_incl _ _ hx2) h1).
        pose proof (Rmult_le_compat_r (2 * p) (/ 2) x (Rlt_le_incl _ _ h2p)
                      (Rlt_le_incl _ _ hx2)) as k1.
        destruct (leq_dichotomy (nat_pow 2 k) j) as [hNj | hjN].
        { pose proof (INR_le _ _ hNj) as c. rewrite eN in c.
          assert (c' : Empty) by (apply (Rlt_not_le _ _ (Rlt_0_1)); linarith). destruct c'. }
        destruct (equiv_leq_add (S j) (nat_pow 2 k) hjN) as [j' ej].
        pose proof (ap INR ej) as ej'. rewrite INR_add, eN in ej'.
        change (INR (S j)) with (1 + INR j) in ej'.
        apply (IHe j' (1 - s)); [linarith | linarith | linarith |].
        transitivity (2 * p - x * (2 * p)); [cring_paths|].
        rewrite hx. apply Rle_antisym; linarith.
Qed.

Theorem tri_iter_even `{lem : ExcludedMiddle} `{ua : Univalence}
  (k j : nat) (hj : 2 * INR j ≤ pow 2 k)
  : tri_iter k (2 * INR j / pow 2 k) = 0.
Proof.
  apply (fst (tri_grid k) j _ hj). cfield_paths. repeat split; positivity.
Qed.

Theorem tri_iter_odd `{lem : ExcludedMiddle} `{ua : Univalence}
  (k j : nat) (hj : 2 * INR j + 1 ≤ pow 2 k)
  : tri_iter k ((2 * INR j + 1) / pow 2 k) = 1.
Proof.
  apply (snd (tri_grid k) j _ hj). cfield_paths. repeat split; positivity.
Qed.

(** * 3. Its iterates as networks *)

(** The three hidden units [relu x], [relu (x - 1/2)], [relu (x - 1)]. *)
Definition tri_bias `{lem : ExcludedMiddle} `{ua : Univalence} : fvec (R := R) 3
  := fun i => match i with
              | inl (inl _) => 0
              | inl (inr _) => - / 2
              | inr _ => - 1
              end.

Definition tri_out : fvec (R := R) 3
  := fun i => match i with
              | inl (inl _) => 2
              | inl (inr _) => - (2 * 2)
              | inr _ => 2
              end.

Example tri_bias_out_last `{lem : ExcludedMiddle} `{ua : Univalence}
  : (tri_bias fin_last, tri_out fin_last) = (- 1, 2) := idpath.

Definition tri_net `{lem : ExcludedMiddle} `{ua : Univalence} : ffnet 1 1
  := ffnet_layer (fun _ _ => 1) tri_bias (ffnet_affine (fun _ => tri_out) (fun _ => 0)).

Example tri_net_depth `{lem : ExcludedMiddle} `{ua : Univalence}
  : ffnet_depth tri_net = 2%nat := idpath.

Lemma tri_net_eval `{lem : ExcludedMiddle} `{ua : Univalence}
  (v : fvec (R := R) 1) : ffnet_eval relu tri_net v fin_last = tri_map (v fin_last).
Proof.
  change (0 + 2 * relu (0 + 1 * v fin_last + 0) + - (2 * 2) * relu (0 + 1 * v fin_last + - / 2)
          + 2 * relu (0 + 1 * v fin_last + - 1) + 0
          = 2 * relu (v fin_last) - 2 * 2 * relu (v fin_last - / 2) + 2 * relu (v fin_last - 1)).
  assert (e1 : 0 + 1 * v fin_last + 0 = v fin_last) by cring_paths.
  assert (e2 : 0 + 1 * v fin_last + - / 2 = v fin_last - / 2) by cring_paths.
  assert (e3 : 0 + 1 * v fin_last + - 1 = v fin_last - 1) by cring_paths.
  rewrite e1, e2, e3. cring_paths.
Qed.

(** [Δᵏ] is a network of depth [k + 1] with hidden layers of width [3]. *)
Theorem tri_iter_net `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (k : nat)
  : {N : ffnet 1 1 & ((ffnet_depth N = S k) * ffnet_width_le N 3
                      * forall x, net1 N x = tri_iter k x)%type}.
Proof.
  induction k as [|k [N [[hd hw] he]]].
  - refine (ffnet_affine (fun _ _ => 1) (fun _ => 0); ((idpath, tt), fun x => _)).
    change (0 + 1 * x + 0 = x). cring_paths.
  - refine (ffnet_comp tri_net N; ((_, _), fun x => _)).
    + exact (ap nat_pred (ffnet_comp_depth tri_net N) @ ap S hd).
    + exact (ffnet_comp_width tri_net N 3 (leq_refl 3, tt) hw).
    + unfold net1. rewrite ffnet_comp_eval.
      assert (e : ffnet_eval relu tri_net (fun _ => x) = fun _ => tri_map x).
      { apply path_forall. intros [[] | []]. exact (tri_net_eval (fun _ => x)). }
      rewrite e. rewrite tri_iter_succ. exact (he (tri_map x)).
Qed.
