(** Multi-indices for power series in several variables. A
    multi-index in [n] variables is [α : Fin n -> nat]; its degree is
    [|α| = α_1 + ... + α_n] ([mdeg]) and the monomial at [x : Fin n -> R]
    is [x^α = x_1^(α_1) ... x_n^(α_n)] ([mpow]). [msum n d F] is the sum
    of [F α] over the multi-indices of degree [d], by recursion on [n]:
    a multi-index in [n + 1] variables is [fin_snoc α' k], and its
    degree is [|α'| + k], so the sum splits over the last exponent
    [k ≤ d]. No finite type of multi-indices is needed. Section 3 gives
    the two reindexings of a triangular double sum that the Cauchy
    product of [MultiCauchyProduct.v] uses.

    Original, following Gantumur, MATH 580 Lecture Notes 2 (2011),
    after (23), p. 6, for the notation [α], [|α|], [z^α], and the plan of
    docs/hints/05-analysis.md (Power series (c), route steps 1–2).

    Contents:
    1. Degree and monomials
    2. Sums over one degree
    3. Triangular sums

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets FinSnoc.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Pow Sum.
From Quince.Combinatorics Require Import ListSum.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** * 1. Degree and monomials *)

Definition mdeg {n : nat} (a : Fin n -> nat) : nat := @sum_fin nat nat_add 0%nat n a.

Definition mpow {n : nat} (x : Fin n -> R) (a : Fin n -> nat) : R
  := prod_fin n (fun i => pow (x i) (a i)).

Example mdeg_example
  : mdeg (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i) 2%nat) 3%nat) = 5%nat
  := idpath.

(** [x^(2, 1) = x_1² x_2], with the empty product [1] in front. *)
Example mpow_two_one (x : Fin 2 -> R)
  : mpow x (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i) 2%nat) 1%nat)
    = 1 * pow (x (inl (inr tt))) 2 * pow (x (inr tt)) 1
  := idpath.

Lemma mdeg_snoc {n : nat} (a : Fin n -> nat) (k : nat)
  : mdeg (fin_snoc a k) = (mdeg a + k)%nat.
Proof. reflexivity. Qed.

Lemma mpow_snoc {n : nat} (x : Fin n -> R) (t : R) (a : Fin n -> nat) (k : nat)
  : mpow (fin_snoc x t) (fin_snoc a k) = mpow x a * pow t k.
Proof. reflexivity. Qed.

(** [x^α] in [n + 1] variables, split at the last one. *)
Lemma mpow_succ {n : nat} (x : Fin (S n) -> R) (a : Fin (S n) -> nat)
  : mpow x a = mpow (fun i => x (inl i)) (fun i => a (inl i)) * pow (x (inr tt)) (a (inr tt)).
Proof. reflexivity. Qed.

Lemma mpow_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (x : Fin n -> R) (a : Fin n -> nat) (h : forall i, 0 ≤ x i)
  : 0 ≤ mpow x a.
Proof.
  induction n as [| n IH].
  - change (0 ≤ 1); linarith.
  - rewrite mpow_succ.
    apply Rmult_le_pos; [apply IH; intros i; apply h | apply pow_le, h].
Qed.

Lemma mpow_abs `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (x : Fin n -> R) (a : Fin n -> nat)
  : Rabs (mpow x a) = mpow (fun i => Rabs (x i)) a.
Proof.
  induction n as [| n IH].
  - exact Rabs_R1.
  - rewrite !mpow_succ, Rabs_mult, IH, pow_abs. reflexivity.
Qed.

Lemma mpow_le `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (x y : Fin n -> R) (a : Fin n -> nat)
  (h0 : forall i, 0 ≤ x i) (h : forall i, x i ≤ y i)
  : mpow x a ≤ mpow y a.
Proof.
  induction n as [| n IH].
  - change (1 ≤ 1); linarith.
  - rewrite !mpow_succ.
    refine (Rle_trans _ (mpow (fun i => y (inl i)) (fun i => a (inl i))
                         * pow (x (inr tt)) (a (inr tt))) _ _ _).
    + apply Rmult_le_compat_r; [apply pow_le, h0 | apply IH; intros i; [apply h0 | apply h]].
    + apply Rmult_le_compat_l.
      * apply mpow_nonneg; intros i; exact (Rle_trans _ _ _ (h0 _) (h _)).
      * apply pow_incr; [apply h0 | apply h].
Qed.

Lemma mpow_mult `{ua : Univalence} {n : nat} (x y : Fin n -> R) (a : Fin n -> nat)
  : mpow (fun i => x i * y i) a = mpow x a * mpow y a.
Proof.
  induction n as [| n IH].
  - change (1 = 1 * 1); cring_paths.
  - rewrite !mpow_succ, IH, pow_mult_distrib. cring_paths.
Qed.

Lemma mpow_scal `{ua : Univalence} {n : nat} (t : R) (x : Fin n -> R) (a : Fin n -> nat)
  : mpow (fun i => t * x i) a = pow t (mdeg a) * mpow x a.
Proof.
  induction n as [| n IH].
  - change (1 = 1 * 1); cring_paths.
  - rewrite !mpow_succ, IH, pow_mult_distrib.
    change (mdeg a) with (mdeg (fun i => a (inl i)) + a (inr tt))%nat.
    rewrite pow_plus. cring_paths.
Qed.

Lemma mpow_const `{ua : Univalence} {n : nat} (t : R) (a : Fin n -> nat)
  : mpow (fun _ => t) a = pow t (mdeg a).
Proof.
  induction n as [| n IH].
  - reflexivity.
  - rewrite mpow_succ, IH.
    change (mdeg a) with (mdeg (fun i => a (inl i)) + a (inr tt))%nat.
    rewrite pow_plus. reflexivity.
Qed.

(** * 2. Sums over one degree *)

(** [msum n d F] is [Σ_(|α| = d) F α]. *)
Fixpoint msum (n : nat) : nat -> ((Fin n -> nat) -> R) -> R :=
  match n with
  | O => fun d F => match d with O => F (fun i => Empty_rec i) | S _ => 0 end
  | S n => fun d F => sum_f_R0 (fun k => msum n (d - k)%nat (fun a => F (fin_snoc a k))) d
  end.

(** In one variable the multi-indices of degree [d] are the one
    exponent [d]: [msum 1 2 F] is [(F 0 + 0) + 0 + F 2] up to the
    order of the zero terms. *)
Example msum_one_variable (F : (Fin 1 -> nat) -> R)
  : msum 1 2 F
    = 0 + 0 + 0 + F (fin_snoc (fun i : Fin 0 => Empty_rec i) 2%nat)
  := idpath.

Lemma msum_succ (n d : nat) (F : (Fin (S n) -> nat) -> R)
  : msum (S n) d F = sum_f_R0 (fun k => msum n (d - k)%nat (fun a => F (fin_snoc a k))) d.
Proof. reflexivity. Qed.

(** Only the multi-indices of degree [d] count. *)
Lemma msum_ext (n d : nat) (F G : (Fin n -> nat) -> R)
  (h : forall a, mdeg a = d -> F a = G a)
  : msum n d F = msum n d G.
Proof.
  revert d F G h; induction n as [| n IH]; intros d F G h.
  - destruct d as [| d]; [exact (h _ idpath) | reflexivity].
  - rewrite !msum_succ. apply sum_eq; intros k hk. apply IH. intros a ha. apply h.
    rewrite mdeg_snoc, ha. exact (nat_add_sub_l_cancel hk).
Qed.

Lemma msum_plus `{ua : Univalence} (n d : nat) (F G : (Fin n -> nat) -> R)
  : msum n d (fun a => F a + G a) = msum n d F + msum n d G.
Proof.
  revert d F G; induction n as [| n IH]; intros d F G.
  - destruct d; [reflexivity | cbn; cring_paths].
  - rewrite !msum_succ, <- plus_sum. apply sum_eq; intros k _. apply IH.
Qed.

Lemma msum_scal `{ua : Univalence} (n d : nat) (c : R) (F : (Fin n -> nat) -> R)
  : msum n d (fun a => c * F a) = c * msum n d F.
Proof.
  revert d F; induction n as [| n IH]; intros d F.
  - destruct d; [reflexivity | cbn; cring_paths].
  - rewrite !msum_succ, <- sum_f_R0_scal. apply sum_eq; intros k _. apply IH.
Qed.

Lemma msum_le `{ua : Univalence} (n d : nat) (F G : (Fin n -> nat) -> R) (h : forall a, F a ≤ G a)
  : msum n d F ≤ msum n d G.
Proof.
  revert d F G h; induction n as [| n IH]; intros d F G h.
  - destruct d; [exact (h _) | exact (Rle_refl _)].
  - rewrite !msum_succ. apply sum_Rle; intros k _. apply IH. intros a; apply h.
Qed.

Lemma msum_nonneg `{ua : Univalence} (n d : nat) (F : (Fin n -> nat) -> R) (h : forall a, 0 ≤ F a)
  : 0 ≤ msum n d F.
Proof.
  revert d F h; induction n as [| n IH]; intros d F h.
  - destruct d; [exact (h _) | exact (Rle_refl _)].
  - rewrite msum_succ. apply cond_pos_sum; intros k. apply IH. intros a; apply h.
Qed.

Lemma sum_f_R0_abs_le `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R) (N : nat)
  : Rabs (sum_f_R0 f N) ≤ sum_f_R0 (fun i => Rabs (f i)) N.
Proof.
  induction N as [| N IH].
  - cbn. pose proof (Rabs_triang 0 (f 0%nat)) as X. rewrite Rabs_R0 in X. exact X.
  - rewrite !tech5. refine (Rle_trans _ _ _ (Rabs_triang _ _) _). linarith.
Qed.

Lemma msum_abs_le `{lem : ExcludedMiddle} `{ua : Univalence} (n d : nat) (F : (Fin n -> nat) -> R)
  : Rabs (msum n d F) ≤ msum n d (fun a => Rabs (F a)).
Proof.
  revert d F; induction n as [| n IH]; intros d F.
  - destruct d; [exact (Rle_refl _) | cbn; rewrite Rabs_R0; exact (Rle_refl _)].
  - rewrite !msum_succ. refine (Rle_trans _ _ _ (sum_f_R0_abs_le _ _) _).
    apply sum_Rle; intros k _. apply IH.
Qed.

(** * 3. Triangular sums *)

(** [Σ_(k ≤ d) Σ_(j ≤ k) h j (k - j) = Σ_(j ≤ d) Σ_(l ≤ d - j) h j l]:
    both sum [h j l] over [j + l ≤ d]. *)
Lemma sum_tri `{ua : Univalence} (h : nat -> nat -> R) (d : nat)
  : sum_f_R0 (fun k => sum_f_R0 (fun j => h j (k - j)%nat) k) d
    = sum_f_R0 (fun j => sum_f_R0 (h j) (d - j)%nat) d.
Proof.
  induction d as [| d IH].
  - reflexivity.
  - rewrite tech5, IH, (tech5 (fun j => sum_f_R0 (h j) (S d - j)%nat)).
    rewrite (sum_eq (fun j => sum_f_R0 (h j) (S d - j)%nat)
               (fun j => sum_f_R0 (h j) (d - j)%nat + h j (S d - j)%nat) d).
    + rewrite plus_sum, (tech5 (fun j => h j (S d - j)%nat)).
      rewrite nat_sub_cancel. change (sum_f_R0 (h (S d)) 0) with (0 + h (S d) 0%nat).
      cring_paths.
    + intros j hj. rewrite (nat_sub_succ_l d j hj). reflexivity.
Qed.

(** A finite sum read backwards. *)
Lemma sum_rev `{ua : Univalence} (g : nat -> R) (m : nat)
  : sum_f_R0 (fun i => g (m - i)%nat) m = sum_f_R0 g m.
Proof.
  induction m as [| m IH].
  - reflexivity.
  - rewrite (decomp_sum _ (S m) _). cbn [nat_pred]. rewrite nat_sub_zero_r.
    change (sum_f_R0 (fun i => g (S m - S i)%nat) m) with (sum_f_R0 (fun i => g (m - i)%nat) m).
    rewrite IH, tech5. cring_paths.
Qed.

(** The two orders of summation over the triangle [p + l ≤ e]. *)
Lemma sum_tri_swap `{ua : Univalence} (f : nat -> nat -> R) (e : nat)
  : sum_f_R0 (fun p => sum_f_R0 (f p) (e - p)%nat) e
    = sum_f_R0 (fun l => sum_f_R0 (fun p => f p l) (e - l)%nat) e.
Proof.
  rewrite <- (sum_tri f e), <- (sum_tri (fun l p => f p l) e).
  apply sum_eq; intros k _.
  rewrite <- (sum_rev (fun j => f j (k - j)%nat) k).
  apply sum_eq; intros i hi. rewrite (nat_sub_sub_cancel_r hi). reflexivity.
Qed.
