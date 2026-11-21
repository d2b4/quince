(** The scalar majorant equation of the Cauchy–Kowalevski theorem, on coefficients. For
    constants [c_1, c_2, c_3, x_1, m ≥ 0], the sequences [v], [w = v'] and
    [X = x_1 σ + m v] are defined by [v_0 = w_0 = 0], [(k + 1) v_(k+1) = w_k],
    [X_0 = 0], [X_1 = x_1], [X_k = m v_k] for [k ≥ 2], and
    [w_k = c_1 X_k + c_2 (X w)_k + c_3 (w w)_k] for [k ≥ 1], with Cauchy products
    ([ck_major_w], [ck_major_v], [ck_major_X], [ck_major_formal]): the right side reads
    [w_0, …, w_(k−1)] only ([ck_major_rhs_local]). With [x_1 = 1 / ρ],
    [c_1 = M / (r − a' M)], [c_2 = 1 / (r − a' M)] and [c_3 = a' / (r − a' M)],
    [a' = n' m ρ], this is the equation [(r − a' M) w = M X + X w + a' w²] for the
    majorant [v (ρ (z_1 + … + z_(n')) + z_n)]. The sequences are non-negative
    ([ck_major_w_nonneg]); their a priori bound is [MajorantScalarBound.v].

    Original, following T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya
    theorem (McGill, 2011), proof of Theorem 18, (46)–(51), p. 10, by the route of
    docs/hints/28-pde.md, step 6. Differences: the majorant is one geometric
    series [M / (1 − ℓ / r) − M] in one linear form [ℓ] of all the arguments, not the
    product of two of (46), so that the equation for [w = ∂_σ v] is the polynomial
    identity above instead of (49); and its formal solution is built directly, where the
    source solves (49) for [∂_σ v] as a power series (50)–(51) and appeals to Cauchy's
    theorem. The sums are row (f2b).

    Contents:
    1. The recursion
    2. The formal solution
    3. Non-negativity
    4. Tests

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Spaces.Nat.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import CauchyProduct.
Local Open Scope hierarchy_scope.

Section Scalar.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (c1 c2 c3 x1 m : R).

  (** * 1. The recursion *)

  (** [v] from [w]: [v_0 = 0], [v_(k+1) = w_k / (k + 1)]. *)
  Definition ck_major_vof (W : nat -> R) (k : nat) : R
    := match k with O => 0 | S i => W i / INR (S i) end.

  (** [X = x_1 σ + m v]. *)
  Definition ck_major_Xof (W : nat -> R) (k : nat) : R
    := match k with O => 0 | S O => x1 | S (S i) => m * ck_major_vof W (S (S i)) end.

  (** [c_1 X_k + c_2 (X w)_k + c_3 (w w)_k]. *)
  Definition ck_major_rhs (W : nat -> R) (k : nat) : R
    := c1 * ck_major_Xof W k + c2 * cauchy_coef (ck_major_Xof W) W k
       + c3 * cauchy_coef W W k.

  Lemma nat_sub_succ_lt (k j : nat) (h : (S j <= k)%nat) : (k - S j < k)%nat.
  Proof. apply (lt_moveR_nV (S j) h). exact (leq_succ (leq_add_l k j)). Qed.

  Lemma ck_major_Xof_local (W W' : nat -> R) (k : nat)
    (h : forall i, (i < k)%nat -> W i = W' i)
    : ck_major_Xof W k = ck_major_Xof W' k.
  Proof.
    destruct k as [|[|i]]; [reflexivity | reflexivity |]. cbn. rewrite (h (S i) _). reflexivity.
  Qed.

  (** At [k], the right side reads [W] below [k] only, when [W_0 = 0]. *)
  Lemma ck_major_rhs_local (W W' : nat -> R) (k : nat) (h0 : W 0%nat = 0) (h0' : W' 0%nat = 0)
    (h : forall i, (i < k)%nat -> W i = W' i)
    : ck_major_rhs W k = ck_major_rhs W' k.
  Proof.
    unfold ck_major_rhs, cauchy_coef.
    rewrite (ck_major_Xof_local W W' k h).
    assert (e1 : sum_f_R0 (fun j => ck_major_Xof W j * W (k - j)%nat) k
                 = sum_f_R0 (fun j => ck_major_Xof W' j * W' (k - j)%nat) k).
    { apply sum_eq; intros [|j] hj.
      - change (0 * W (k - 0)%nat = 0 * W' (k - 0)%nat). cring_paths.
      - rewrite (ck_major_Xof_local W W' (S j) (fun i hi => h i (leq_trans hi hj))).
        rewrite (h _ (nat_sub_succ_lt k j hj)). reflexivity. }
    assert (e2 : sum_f_R0 (fun j => W j * W (k - j)%nat) k
                 = sum_f_R0 (fun j => W' j * W' (k - j)%nat) k).
    { apply sum_eq; intros [|j] hj.
      - rewrite h0, h0'. cring_paths.
      - destruct (dec (S j < k)%nat) as [lt|nlt].
        + rewrite (h (S j) lt), (h _ (nat_sub_succ_lt k j hj)). reflexivity.
        + rewrite <- (leq_antisym hj (fst geq_iff_not_lt nlt)), nat_sub_cancel, h0, h0'.
          cring_paths. }
    rewrite e1, e2. reflexivity.
  Qed.

  (** * 2. The formal solution *)

  (** [ck_major_upto K]: [w_0, …, w_K], and beyond them the value the recursion would
      give at [K + 1]. *)
  Fixpoint ck_major_upto (K : nat) : nat -> R
    := match K with
       | O => fun _ => 0
       | S K' => fun j => if dec (j <= K')%nat then ck_major_upto K' j
                          else ck_major_rhs (ck_major_upto K') (S K')
       end.

  Definition ck_major_w (k : nat) : R := ck_major_upto k k.
  Definition ck_major_v : nat -> R := ck_major_vof ck_major_w.
  Definition ck_major_X : nat -> R := ck_major_Xof ck_major_w.

  Lemma ck_major_upto_succ (K j : nat) (h : (j <= K)%nat)
    : ck_major_upto (S K) j = ck_major_upto K j.
  Proof. cbn. destruct (dec (j <= K)%nat) as [_|q]; [reflexivity | exact (Empty_rec (q h))]. Qed.

  Lemma ck_major_upto_w (K j : nat) (h : (j <= K)%nat) : ck_major_upto K j = ck_major_w j.
  Proof.
    unfold ck_major_w. induction h as [|K h IH]; [reflexivity|].
    exact (ck_major_upto_succ K j h @ IH).
  Qed.

  Lemma ck_major_w_0 : ck_major_w 0%nat = 0.
  Proof. reflexivity. Qed.

  Lemma ck_major_w_succ (k : nat) : ck_major_w (S k) = ck_major_rhs ck_major_w (S k).
  Proof.
    unfold ck_major_w at 1. cbn.
    destruct (dec (S k <= k)%nat) as [q|_]; [exact (Empty_rec (lt_irrefl k q))|].
    apply ck_major_rhs_local.
    - exact (ck_major_upto_w k 0 (leq_zero_l k)).
    - exact ck_major_w_0.
    - intros i hi. exact (ck_major_upto_w k i (leq_pred' hi)).
  Qed.

  (** The equation on coefficients, at every [k]:
      [w_k = c_1 X_k + c_2 (X w)_k + c_3 (w w)_k]. *)
  Theorem ck_major_formal (k : nat)
    : ck_major_w k = c1 * ck_major_X k + c2 * cauchy_coef ck_major_X ck_major_w k
                     + c3 * cauchy_coef ck_major_w ck_major_w k.
  Proof.
    destruct k as [|k]; [| exact (ck_major_w_succ k)].
    change (0 = c1 * 0 + c2 * (0 + 0 * 0) + c3 * (0 + 0 * 0)). cring_paths.
  Qed.

  Lemma ck_major_v_succ (k : nat) : INR (S k) * ck_major_v (S k) = ck_major_w k.
  Proof.
    change (INR (S k) * (ck_major_w k / INR (S k)) = ck_major_w k). cfield_paths.
    intros p. pose proof (INR_S_pos k) as X. rewrite p in X. linarith.
  Qed.

  (** * 3. Non-negativity *)

  Context (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (hx : 0 ≤ x1) (hm : 0 ≤ m).

  Lemma cauchy_coef_nonneg (a b : nat -> R) (ha : forall k, 0 ≤ a k) (hb : forall k, 0 ≤ b k)
    (n : nat)
    : 0 ≤ cauchy_coef a b n.
  Proof. exact (cond_pos_sum _ n (fun k => Rmult_le_pos _ _ (ha k) (hb _))). Qed.

  Lemma ck_major_vof_nonneg (W : nat -> R) (hW : forall k, 0 ≤ W k) (k : nat)
    : 0 ≤ ck_major_vof W k.
  Proof.
    destruct k as [|k]; [apply Rle_refl|].
    exact (Rmult_le_pos _ _ (hW k) (Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos k)))).
  Qed.

  Lemma ck_major_Xof_nonneg (W : nat -> R) (hW : forall k, 0 ≤ W k) (k : nat)
    : 0 ≤ ck_major_Xof W k.
  Proof.
    destruct k as [|[|k]]; [apply Rle_refl | exact hx |].
    exact (Rmult_le_pos _ _ hm (ck_major_vof_nonneg W hW _)).
  Qed.

  Lemma ck_major_rhs_nonneg (W : nat -> R) (hW : forall k, 0 ≤ W k) (k : nat)
    : 0 ≤ ck_major_rhs W k.
  Proof.
    unfold ck_major_rhs.
    pose proof (Rmult_le_pos _ _ h1 (ck_major_Xof_nonneg W hW k)) as A.
    pose proof (Rmult_le_pos _ _ h2
                  (cauchy_coef_nonneg _ _ (ck_major_Xof_nonneg W hW) hW k)) as B.
    pose proof (Rmult_le_pos _ _ h3 (cauchy_coef_nonneg _ _ hW hW k)) as C.
    linarith.
  Qed.

  (** [w] truncated after [N]. *)
  Definition ck_major_trunc (N : nat) (i : nat) : R
    := if dec (i <= N)%nat then ck_major_w i else 0.

  Lemma ck_major_trunc_0 (N : nat) : ck_major_trunc N 0%nat = 0.
  Proof. unfold ck_major_trunc. destruct (dec _); reflexivity. Qed.

  Lemma ck_major_trunc_low (N i : nat) (h : (i <= N)%nat) : ck_major_trunc N i = ck_major_w i.
  Proof.
    unfold ck_major_trunc. destruct (dec _) as [_|q]; [reflexivity | exact (Empty_rec (q h))].
  Qed.

  (** Below [N + 1], the recursion reads [w] truncated after [N]. *)
  Lemma ck_major_w_trunc (N k : nat) (hk : (k <= S N)%nat)
    : ck_major_w k = ck_major_rhs (ck_major_trunc N) k.
  Proof.
    destruct k as [|k].
    - change (0 = c1 * 0 + c2 * (0 + 0 * ck_major_trunc N 0%nat)
                  + c3 * (0 + ck_major_trunc N 0%nat * ck_major_trunc N 0%nat)).
      rewrite ck_major_trunc_0. cring_paths.
    - rewrite ck_major_w_succ.
      apply ck_major_rhs_local; [exact ck_major_w_0 | apply ck_major_trunc_0 |].
      intros i hi. symmetry.
      exact (ck_major_trunc_low N i (leq_trans (leq_pred' hi) (leq_pred' hk))).
  Qed.

  Theorem ck_major_w_nonneg (k : nat) : 0 ≤ ck_major_w k.
  Proof.
    assert (H : forall K j, (j <= K)%nat -> 0 ≤ ck_major_w j).
    { intros K; induction K as [|K IH]; intros j hj.
      - rewrite (path_zero_leq_zero_r _ hj). apply Rle_refl.
      - destruct (dec (j <= K)%nat) as [hK|hK]; [exact (IH j hK)|].
        rewrite (ck_major_w_trunc K j hj). apply ck_major_rhs_nonneg. intros i.
        unfold ck_major_trunc. destruct (dec _) as [hi|_]; [exact (IH i hi) | apply Rle_refl]. }
    exact (H k k (leq_refl k)).
  Qed.

  Corollary ck_major_v_nonneg (k : nat) : 0 ≤ ck_major_v k.
  Proof. exact (ck_major_vof_nonneg _ ck_major_w_nonneg k). Qed.

  Corollary ck_major_X_nonneg (k : nat) : 0 ≤ ck_major_X k.
  Proof. exact (ck_major_Xof_nonneg _ ck_major_w_nonneg k). Qed.

End Scalar.

(** * 4. Tests *)

(** In [w = x + w + w²] with [X = σ + v] ([c_1 = c_2 = c_3 = x_1 = m = 1]):
    [w_1 = 1] and [w_2 = X_2 + (X w)_2 + (w w)_2 = 1/2 + 1 + 1]. *)
Example ck_major_w_two `{lem : ExcludedMiddle} `{ua : Univalence}
  : 2 * ck_major_w 1 1 1 1 1 2 = 5.
Proof.
  unfold ck_major_w. cbn. unfold ck_major_rhs, ck_major_Xof, ck_major_vof, cauchy_coef. cbn.
  rewrite ?Rmult_0_l, ?Rmult_0_r, ?Rplus_0_l, ?Rplus_0_r, ?Rmult_1_l, ?Rmult_1_r.
  cfield_paths. intros p. pose proof (INR_S_pos 1) as X. unfold INR in X. linarith.
Qed.

(** [X = x_1 σ + m v]: its coefficient at [1] is [x_1]. *)
Example ck_major_X_one `{lem : ExcludedMiddle} `{ua : Univalence} (c1 c2 c3 x1 m : R)
  : ck_major_X c1 c2 c3 x1 m 1 = x1
  := idpath.
