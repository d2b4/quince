(** The binomial operators of a self-adjoint [T] with [0 ≤ T ≤ I]. The
    maps [binp_op n k] follow the recursion of the binomial masses
    [binp x n k] with [x] replaced by [T] and [1 − x] by [I − T]:
    [binp_op (n + 1) (k + 1) = T ∘ binp_op n k + (I − T) ∘ binp_op n (k + 1)].
    They are linear, self-adjoint and commute with [T]; each is
    [c Tᵏ (I − T)ⁿ⁻ᵏ] for some [c ≥ 0] ([binp_op_word]), hence positive
    ([binp_op_positive]). Their sums against [1], [k] and [k²]
    ([op_total], [op_mean], [op_second]) repeat the binomial moments of
    [Probability/BinomialMoments] as identities of quadratic forms:
    [Σ_k ⟨binp_op n k u, w⟩ = ⟨u, w⟩], [Σ_k k ⟨binp_op n k u, w⟩ =
    n ⟨u, T w⟩], and the second moment with [T²].

    Written here. The proofs follow [Probability/BinomialMoments]'s, one
    recursion step at a time, with [T] moved onto the second argument of
    the inner product.

    Contents:
    1. The operators
    2. Words and positivity
    3. Expectations and moments
    4. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Functional Require Import SelfAdjoint.
From Quince.Functional Require Import PositiveOperator.

Local Open Scope hierarchy_scope.

Section BinomialOperator.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Context (T : V -> V).

  Local Notation Q := (fun w : V => w - T w).

  (** * 1. The operators *)

  (** [binp_op n k] is [binp x n k] at [x = T]. *)
  Fixpoint binp_op (n k : nat) : V -> V :=
    match n with
    | O => match k with O => idmap | S _ => fun _ => 0 end
    | S n' => match k with
              | O => fun v => Q (binp_op n' O v)
              | S k' => fun v => T (binp_op n' k' v) + Q (binp_op n' (S k') v)
              end
    end.

  Context `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T).

  Lemma complement_plus (x y : V) : Q (x + y) = Q x + Q y.
  Proof.
    pose proof (inner_module (ip := ip)). cbn beta.
    rewrite (modulehom_plus (R := R) T). exact (abgroup_minus_interchange _ _ _ _).
  Qed.

  Lemma complement_scalar (c : R) (x : V) : Q (scalar c x) = scalar c (Q x).
  Proof.
    pose proof (inner_module (ip := ip)). cbn beta.
    rewrite (modulehom_scalar (R := R) T), (scalar_plus_r (R := R)), (scalar_neg_r (R := R)).
    reflexivity.
  Qed.

  Lemma ismodulehom_complement : IsModuleHom (R := R) Q.
  Proof. srapply Build_IsModuleHom; [exact complement_plus | exact complement_scalar]. Qed.

  Lemma ismodulehom_sum (A B : V -> V) `{!IsModuleHom (R := R) A} `{!IsModuleHom (R := R) B}
    : IsModuleHom (R := R) (fun v => A v + B v).
  Proof.
    pose proof (inner_module (ip := ip)).
    srapply Build_IsModuleHom.
    - intros x y. cbn beta. rewrite (modulehom_plus (R := R) A), (modulehom_plus (R := R) B).
      exact (abgroup_interchange _ _ _ _).
    - intros r x. cbn beta. rewrite (modulehom_scalar (R := R) A), (modulehom_scalar (R := R) B).
      exact (scalar_plus_r (R := R) r _ _)^.
  Qed.

  Lemma ismodulehom_binp_op (n k : nat) : IsModuleHom (R := R) (binp_op n k).
  Proof.
    pose proof (inner_module (ip := ip)). pose proof ismodulehom_complement.
    revert k. induction n as [| n IH]; intros [| k].
    - exact ismodulehom_idmap.
    - srapply Build_IsModuleHom.
      + intros x y. exact (monoid_unit_l (op := plus) _)^.
      + intros r x. exact (scalar_zero_r (R := R) r)^.
    - exact (ismodulehom_compose (R := R) (binp_op n 0) Q).
    - pose proof (IH k). pose proof (IH (S k)).
      pose proof (ismodulehom_compose (R := R) (binp_op n k) T).
      pose proof (ismodulehom_compose (R := R) (binp_op n (S k)) Q).
      exact (ismodulehom_sum (fun v => T (binp_op n k v)) (fun v => Q (binp_op n (S k) v))).
  Qed.

  Lemma binp_op_support (n k : nat) (h : (n < k)%nat) (v : V) : binp_op n k v = 0.
  Proof.
    pose proof (inner_module (ip := ip)). pose proof ismodulehom_complement.
    revert k h. induction n as [| n IH]; intros [| k] h.
    - destruct (not_lt_zero_r _ h).
    - reflexivity.
    - destruct (not_lt_zero_r _ h).
    - cbn [binp_op]. pose proof (leq_pred' h) as h'.
      rewrite (IH k h'), (IH (S k) (leq_succ_r h')), (modulehom_zero (R := R) Q),
        (modulehom_zero (R := R) T).
      exact (monoid_unit_l (op := plus) _).
  Qed.

  Lemma binp_op_commute (n k : nat) (v : V) : binp_op n k (T v) = T (binp_op n k v).
  Proof.
    pose proof (inner_module (ip := ip)).
    revert k v. induction n as [| n IH]; intros [| k] v; cbn [binp_op].
    - reflexivity.
    - exact (modulehom_zero (R := R) T)^.
    - rewrite IH. exact (commute_complement ip T _)^.
    - rewrite IH, IH, (modulehom_plus (R := R) T), (commute_complement ip T (binp_op n (S k) v)).
      reflexivity.
  Qed.

  Lemma binp_op_commute_complement (n k : nat) (v : V) : binp_op n k (Q v) = Q (binp_op n k v).
  Proof.
    pose proof (inner_module (ip := ip)). pose proof (ismodulehom_binp_op n k).
    rewrite (modulehom_minus (R := R) (binp_op n k)), binp_op_commute. reflexivity.
  Qed.

  Lemma binp_op_selfadjoint (n k : nat) : IsSelfAdjoint ip (binp_op n k).
  Proof.
    pose proof (inner_module (ip := ip)). pose proof (selfadjoint_complement ip T sT) as sQ.
    revert k. induction n as [| n IH]; intros [| k] u w; cbn [binp_op].
    - reflexivity.
    - rewrite (inner_zero_l ip), (inner_zero_r ip). reflexivity.
    - rewrite (sQ _ w), (IH O u), binp_op_commute_complement. reflexivity.
    - rewrite (inner_plus_l ip), (inner_plus_r ip), (sT _ w), (sQ _ w), (IH k u), (IH (S k) u),
        binp_op_commute, binp_op_commute_complement.
      reflexivity.
  Qed.

  (** * 2. Words and positivity *)

  (** [binp_op n k = c Tᵏ (I − T)ⁿ⁻ᵏ] with [c ≥ 0], for [k ≤ n]. *)
  Lemma binp_op_word (n k : nat) (h : (k <= n)%nat)
    : {c : R & prod (0 ≤ c)
        (forall v, binp_op n k v = scalar c (nat_iter k T (nat_iter (n - k)%nat Q v)))}.
  Proof.
    pose proof (inner_module (ip := ip)). pose proof ismodulehom_complement.
    revert k h. induction n as [| n IH]; intros [| k] h.
    - exists 1. split; [exact (Rlt_le_incl _ _ Rlt_0_1) |]. intro v. exact (scalar_one v)^.
    - destruct (not_lt_zero_r _ h).
    - destruct (IH O (leq_zero_l n)) as [c [c0 e]]. exists c. split; [exact c0 |]. intro v.
      cbn [binp_op]. rewrite (e v), (nat_sub_zero_r n), complement_scalar. reflexivity.
    - pose proof (leq_pred' h) as hk. destruct (IH k hk) as [c1 [c10 e1]].
      destruct (equiv_leq_lt_or_eq hk) as [lt | eq].
      + destruct (IH (S k) lt) as [c2 [c20 e2]].
        exists (c1 + c2). split; [linarith |]. intro v. cbn [binp_op].
        change (nat_sub (S n) (S k)) with (nat_sub n k).
        rewrite (e1 v), (e2 v), (modulehom_scalar (R := R) T), complement_scalar,
          <- (iter_commute T Q (commute_complement ip T) (S k)),
          (nat_sub_succ_l n (S k) lt : (n - k)%nat = S (n - S k)), (scalar_plus_l c1 c2).
        reflexivity.
      + destruct eq. exists c1. split; [exact c10 |]. intro v. cbn [binp_op].
        change (nat_sub (S k) (S k)) with (nat_sub k k).
        rewrite (e1 v), (binp_op_support k (S k) (leq_refl _) v), (modulehom_zero (R := R) Q),
          (modulehom_scalar (R := R) T).
        exact (monoid_unit_r (op := plus) _).
  Qed.

  Context (h0 : IsPositiveOp ip T) (h1 : IsPositiveOp ip Q).

  (** Each [binp_op n k] is positive. *)
  Theorem binp_op_positive (n k : nat) : IsPositiveOp ip (binp_op n k).
  Proof.
    destruct (leq_dichotomy k n) as [h | h].
    - destruct (binp_op_word n k h) as [c [c0 e]]. intro v. rewrite (e v), (inner_scalar_l ip).
      exact (Rmult_le_pos _ _ c0 (positive_word ip T sT h0 h1 k (n - k)%nat v)).
    - intro v. rewrite (binp_op_support n k h v), (inner_zero_l ip). exact (Rle_refl 0).
  Qed.

  (** * 3. Expectations and moments *)

  (** [Σ_{k ≤ n} g k ⟨binp_op n k u, w⟩], the operator form of [bin_expect]. *)
  Definition op_expect (n : nat) (g : nat -> R) (u w : V) : R
    := sum_f_R0 (fun k => g k * ip (binp_op n k u) w) n.

  Lemma op_expect_ext (n : nat) (g h : nat -> R) (e : forall k, g k = h k) (u w : V)
    : op_expect n g u w = op_expect n h u w.
  Proof. apply sum_eq. intros k _. rewrite (e k). reflexivity. Qed.

  Lemma op_expect_plus (n : nat) (g h : nat -> R) (u w : V)
    : op_expect n (fun k => g k + h k) u w = op_expect n g u w + op_expect n h u w.
  Proof.
    unfold op_expect. rewrite <- plus_sum. apply sum_eq. intros k _. cring_paths.
  Qed.

  Lemma op_expect_scal (n : nat) (c : R) (g : nat -> R) (u w : V)
    : op_expect n (fun k => c * g k) u w = c * op_expect n g u w.
  Proof.
    unfold op_expect. rewrite <- sum_f_R0_scal. apply sum_eq. intros k _. cring_paths.
  Qed.

  (** One step of the recursion, with [T] and [I − T] moved onto [w]. *)
  Theorem op_expect_succ (n : nat) (g : nat -> R) (u w : V)
    : op_expect (S n) g u w = op_expect n (fun k => g (S k)) u (T w) + op_expect n g u (Q w).
  Proof.
    pose proof (selfadjoint_complement ip T sT) as sQ.
    unfold op_expect.
    set (S' := sum_f_R0 (fun k => g k * ip (binp_op n k u) (Q w)) (S n)).
    assert (e1 : S' = g O * ip (binp_op n O u) (Q w)
                      + sum_f_R0 (fun i => g (S i) * ip (binp_op n (S i) u) (Q w)) n).
    { exact (decomp_sum _ (S n) (leq_succ (leq_zero_l n))). }
    assert (e2 : S' = sum_f_R0 (fun k => g k * ip (binp_op n k u) (Q w)) n).
    { unfold S'. rewrite tech5, (binp_op_support n (S n) (leq_refl _) u), (inner_zero_l ip).
      cring_paths. }
    assert (split : sum_f_R0 (fun i => g (S i) * ip (T (binp_op n i u) + Q (binp_op n (S i) u)) w) n
                    = sum_f_R0 (fun i => g (S i) * ip (binp_op n i u) (T w)) n
                      + sum_f_R0 (fun i => g (S i) * ip (binp_op n (S i) u) (Q w)) n).
    { rewrite <- plus_sum. apply sum_eq. intros i _.
      rewrite (inner_plus_l ip), (sT _ w), (sQ _ w). cring_paths. }
    rewrite (decomp_sum _ (S n) (leq_succ (leq_zero_l n))).
    change (g O * ip (Q (binp_op n O u)) w
            + sum_f_R0 (fun i => g (S i) * ip (T (binp_op n i u) + Q (binp_op n (S i) u)) w) n
            = sum_f_R0 (fun k => g (S k) * ip (binp_op n k u) (T w)) n
              + sum_f_R0 (fun k => g k * ip (binp_op n k u) (Q w)) n).
    rewrite split, <- e2, e1, (sQ _ w). cring_paths.
  Qed.

  Lemma inner_complement (u w : V) : ip u (Q w) = ip u w - ip u (T w).
  Proof. rewrite (inner_plus_r ip), (inner_neg_r ip). reflexivity. Qed.

  Lemma inner_T_complement (u w : V) : ip u (T (Q w)) = ip u (T w) - ip u (T (T w)).
  Proof.
    pose proof (inner_module (ip := ip)).
    rewrite (modulehom_minus (R := R) T). exact (inner_complement u (T w)).
  Qed.

  (** [Σ_k ⟨binp_op n k u, w⟩ = ⟨u, w⟩]. *)
  Theorem op_total (n : nat) (u w : V) : op_expect n (fun _ => 1) u w = ip u w.
  Proof.
    revert w. induction n as [| n IH]; intro w.
    - change (0 + 1 * ip u w = ip u w). cring_paths.
    - rewrite op_expect_succ, IH, IH, inner_complement. cring_paths.
  Qed.

  (** [Σ_k k ⟨binp_op n k u, w⟩ = n ⟨u, T w⟩]. *)
  Theorem op_mean (n : nat) (u w : V) : op_expect n INR u w = INR n * ip u (T w).
  Proof.
    revert w. induction n as [| n IH]; intro w.
    - change (0 + 0 * ip u w = 0 * ip u (T w)). cring_paths.
    - rewrite op_expect_succ.
      change (op_expect n (fun k => 1 + INR k) u (T w) + op_expect n INR u (Q w)
              = (1 + INR n) * ip u (T w)).
      rewrite op_expect_plus, op_total, IH, IH, inner_T_complement. cring_paths.
  Qed.

  (** [Σ_k k² ⟨binp_op n k u, w⟩ = n ⟨u, T w⟩ + n (n − 1) ⟨u, T² w⟩]. *)
  Theorem op_second (n : nat) (u w : V)
    : op_expect n (fun k => INR k * INR k) u w
      = INR n * ip u (T w) + INR n * (INR n - 1) * ip u (T (T w)).
  Proof.
    revert w. induction n as [| n IH]; intro w.
    - change (0 + 0 * 0 * ip u w = 0 * ip u (T w) + 0 * (0 - 1) * ip u (T (T w))). cring_paths.
    - rewrite op_expect_succ.
      assert (e : op_expect n (fun k => INR (S k) * INR (S k)) u (T w)
                  = op_expect n (fun k => INR k * INR k) u (T w) + 2 * op_expect n INR u (T w)
                    + op_expect n (fun _ => 1) u (T w)).
      { rewrite <- op_expect_scal, <- !op_expect_plus. apply op_expect_ext. intro k.
        change ((1 + INR k) * (1 + INR k) = INR k * INR k + 2 * INR k + 1). cring_paths. }
      pose proof (inner_module (ip := ip)).
      rewrite e, IH, IH, op_mean, op_total, inner_T_complement.
      rewrite (modulehom_minus (R := R) T w), (modulehom_minus (R := R) T (T w)),
        (inner_complement u (T (T w))).
      change (INR (S n)) with (1 + INR n). cring_paths.
  Qed.

  (** [y v − T v]. *)
  Definition dev_op (y : R) (v : V) : V := scalar y v - T v.

  (** The variance: [Σ_k ⟨binp_op n k (k/n − T) v, (k/n − T) v⟩
      = (⟨v, T v⟩ − ‖T v‖²) / n]. *)
  Theorem op_variance (m : nat) (v : V)
    : sum_f_R0 (fun k => ip (binp_op (S m) k (dev_op (INR k / INR (S m)) v))
                           (dev_op (INR k / INR (S m)) v)) (S m)
      = (ip v (T v) - ip (T v) (T v)) / INR (S m).
  Proof.
    pose proof (inner_module (ip := ip)).
    pose proof (Rlt_neq _ (INR_S_pos m)) as nz.
    set (N := INR (S m)).
    assert (termwise : forall k, ip (binp_op (S m) k (dev_op (INR k / N) v)) (dev_op (INR k / N) v)
                                 = / N * / N * (INR k * INR k * ip (binp_op (S m) k v) v)
                                   + - (2 : R) * / N * (INR k * ip (binp_op (S m) k v) (T v))
                                   + 1 * ip (binp_op (S m) k (T v)) (T v)).
    { intro k. pose proof (ismodulehom_binp_op (S m) k). unfold dev_op.
      rewrite (modulehom_minus (R := R) (binp_op (S m) k)),
        (modulehom_scalar (R := R) (binp_op (S m) k)).
      rewrite (inner_plus_l ip), (inner_neg_l ip), !(inner_plus_r ip), !(inner_neg_r ip),
        !(inner_scalar_l ip), !(inner_scalar_r ip).
      rewrite (binp_op_commute (S m) k v), (sT (binp_op (S m) k v) v).
      cring_paths. }
    transitivity (/ N * / N * op_expect (S m) (fun k => INR k * INR k) v v
                  + - (2 : R) * / N * op_expect (S m) INR v (T v)
                  + op_expect (S m) (fun _ => 1) (T v) (T v)).
    - unfold op_expect. rewrite <- !sum_f_R0_scal, <- !plus_sum. apply sum_eq. intros k _.
      rewrite termwise. cring_paths.
    - rewrite op_second, op_mean, op_total, <- (sT v (T v)). fold N. cfield_paths. exact nz.
  Qed.

  (** Hence the variance is at most [‖v‖² / n]. *)
  Corollary op_variance_le (m : nat) (v : V)
    : sum_f_R0 (fun k => ip (binp_op (S m) k (dev_op (INR k / INR (S m)) v))
                           (dev_op (INR k / INR (S m)) v)) (S m)
      ≤ ip v v / INR (S m).
  Proof.
    rewrite op_variance.
    apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos m))) |].
    pose proof (h1 v) as q. cbn beta in q.
    rewrite (inner_plus_l ip), (inner_neg_l ip), (inner_sym ip (T v) v) in q.
    pose proof (inner_self_nonneg ip (T v)). linarith.
  Qed.

  (** * 4. Examples *)

  (** [binp_op 1 1 = T ∘ I + (I − T) ∘ 0]. *)
  Example binp_op_1_1 (v : V) : binp_op 1 1 v = T v + (0 - T 0) := idpath.

  (** The expectation over one point. *)
  Example op_expect_0 (g : nat -> R) (u w : V) : op_expect 0 g u w = 0 + g O * ip u w := idpath.

  (** [dev_op 0] is [−T] after [0 v]. *)
  Example dev_op_0 (v : V) : dev_op 0 v = scalar 0 v - T v := idpath.

End BinomialOperator.
