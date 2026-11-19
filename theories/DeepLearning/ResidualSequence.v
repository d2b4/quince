(** A sequence of vectors bounded from summable increments. For any
    sequence [r(t)] of vectors,
    [‖r(t+1)‖² = ‖r(t+1) - r(t)‖² + 2 ⟨r(t+1) - r(t), r(t)⟩ + ‖r(t)‖²]
    ([dot_sq_step]) telescopes ([residual_sq_sum]), so [‖r(t)‖²] is
    bounded once the squared increments and the inner products have
    bounded partial sums ([residual_sq_le]), also when the bound on the
    inner products holds only from some [t₁] on
    ([residual_sq_le_from]); a bound on [‖v‖²] bounds [‖v‖]
    ([norm_le_of_sq_le]). Theorem 13's weaker form
    [⟨r(t+1) - r(t), r(t)⟩ ≤ κ₁(t) ‖r(t)‖ + κ₂(t)], with [κ₁, κ₂ ≥ 0]
    summable, also bounds it, by the discrete Grönwall bound (Analysis
    DiscreteGronwall) ([residual_sq_le_kappa],
    [residual_bounded_kappa]). Gradient descent's residual is the case
    of DeepLearning ResidualBound.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7: from the proof of Theorem 9 in Appendix
    A.2, eqs. 30-36 (pp. 17-18), eq. 30 and its sum over [t], with the
    inner products' bound taken as a hypothesis in summable form, and Appendix C.2's closing step,
    eqs. 69 and 73-76 (pp. 28-29), with Lemma 14's eq. 74 taken as a
    hypothesis; there for the residual of gradient descent, here for
    any sequence of vectors.

    Contents:
    1. A residual with summable increments

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Sqrt Exp DiscreteGronwall.
From Quince.Topology Require Import InnerNorm.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

(** * 1. A residual with summable increments *)

Section Residual.

  (** [‖b‖² = ‖b - a‖² + 2 ⟨b - a, a⟩ + ‖a‖²]: eq. 30. *)
  Lemma dot_sq_step `{ua : Univalence} `{H : Funext} {d : nat} (a b : fvec (R := R) d)
    : dot b b = dot (b - a) (b - a) + 2 * dot (b - a) a + dot a a.
  Proof.
    assert (k : forall u, dot (u + a) (u + a) = dot u u + 2 * dot u a + dot a a)
      by (intro u; rewrite dot_plus_l, !dot_plus_r, (dot_comm a u); cring_paths).
    assert (e : b = (b - a) + a)
      by (apply path_forall; intro j; change (b j = b j - a j + a j); cring_paths).
    rewrite <- k, <- e. reflexivity.
  Qed.

  (** Eq. 30 summed over [t < T]. *)
  Lemma residual_sq_sum `{ua : Univalence}
      `{H : Funext} {d : nat} (r : nat -> fvec (R := R) d) (T : nat)
    : dot (r T) (r T)
      = dot (r 0%nat) (r 0%nat) + sum_range (fun t => dot (r (S t) - r t) (r (S t) - r t)) T
        + 2 * sum_range (fun t => dot (r (S t) - r t) (r t)) T.
  Proof.
    induction T as [|T IH].
    - change (dot (r 0%nat) (r 0%nat) = dot (r 0%nat) (r 0%nat) + 0 + 2 * 0). cring_paths.
    - rewrite !sum_range_succ, (dot_sq_step (r T) (r (S T))), IH.
      cring_paths.
  Qed.

  (** If the squared increments sum to at most [C₀] and
      [⟨r(t+1) - r(t), r(t)⟩ ≤ f(t)] with [Σ_{t<T} f(t) ≤ F], then
      [‖r(T)‖² ≤ ‖r(0)‖² + C₀ + 2F]. *)
  Lemma residual_sq_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat} (r : nat -> fvec (R := R) d) (C0 F : R) (f : nat -> R)
    (hinc : forall T, sum_range (fun t => dot (r (S t) - r t) (r (S t) - r t)) T ≤ C0)
    (hin : forall t, dot (r (S t) - r t) (r t) ≤ f t)
    (hf : forall T, sum_range f T ≤ F) (T : nat)
    : dot (r T) (r T) ≤ dot (r 0%nat) (r 0%nat) + C0 + 2 * F.
  Proof.
    rewrite residual_sq_sum.
    pose proof (Rle_trans _ _ _ (sum_range_le _ _ T (fun t _ => hin t)) (hf T)) as k.
    pose proof (hinc T). linarith.
  Qed.

  (** [‖v‖ ≤ 1 + C] when [‖v‖² ≤ C], as [x ≤ 1 + x²]. *)
  Lemma norm_le_of_sq_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat} (v : fvec (R := R) d) (C : R) (h : dot v v ≤ C)
    : norm sqrt v ≤ 1 + C.
  Proof.
    change (inner_norm dot v ≤ 1 + C).
    rewrite <- (inner_norm_square dot v) in h.
    pose proof (inner_norm_nonneg dot v) as x0.
    set (x := inner_norm dot v) in *.
    pose proof (Rle_0_sqr (x - 1)) as q.
    assert (e : (x - 1) * (x - 1) = x * x - 2 * x + 1) by cring_paths.
    rewrite e in q. linarith.
  Qed.

  (** Theorem 13's closing step (Appendix C.2, eqs. 69 and 73-76): if
      the squared increments sum to at most [C₀] and
      [⟨r(t+1) - r(t), r(t)⟩ ≤ κ₁(t) ‖r(t)‖ + κ₂(t)] with
      [κ₁, κ₂ ≥ 0] of partial sums at most [C₁], [C₂] (Lemma 14's
      form), then [‖r(T)‖² ≤ e^{2C₁} (‖r(0)‖² + 2C₁ + C₀ + 2C₂)], by
      Lemma 15 ([discrete_gronwall]) with [φ = ‖r‖], [h = 2κ₁] and
      [z = ‖r(t+1) - r(t)‖² + 2κ₂]. *)
  Lemma residual_sq_le_kappa `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat} (r : nat -> fvec (R := R) d) (k1 k2 : nat -> R) (C0 C1 C2 : R)
    (hk1 : forall t, 0 ≤ k1 t) (hk2 : forall t, 0 ≤ k2 t)
    (hinc : forall T, sum_range (fun t => dot (r (S t) - r t) (r (S t) - r t)) T ≤ C0)
    (hs1 : forall T, sum_range k1 T ≤ C1) (hs2 : forall T, sum_range k2 T ≤ C2)
    (hin : forall t, dot (r (S t) - r t) (r t) ≤ k1 t * norm sqrt (r t) + k2 t) (T : nat)
    : dot (r T) (r T) ≤ exp (2 * C1) * (dot (r 0%nat) (r 0%nat) + 2 * C1 + (C0 + 2 * C2)).
  Proof.
    set (phi := fun t => inner_norm dot (r t)).
    assert (sq : forall t, phi t * phi t = dot (r t) (r t))
      by (intro t; exact (inner_norm_square dot (r t))).
    set (k0 := fun t => dot (r (S t) - r t) (r (S t) - r t)) in hinc.
    assert (k00 : forall t, 0 ≤ k0 t)
      by (intro t; unfold k0; rewrite <- (inner_norm_square dot); apply Rle_0_sqr).
    pose proof (discrete_gronwall phi (fun t => 2 * k1 t) (fun t => k0 t + 2 * k2 t)
      (fun t => ltac:(pose proof (hk1 t); linarith))
      (fun t => ltac:(pose proof (hk2 t); pose proof (k00 t); linarith))) as g.
    assert (st : forall t, phi (S t) * phi (S t)
                           ≤ (k0 t + 2 * k2 t) + 2 * k1 t * phi t + phi t * phi t).
    { intro t. rewrite !sq. pose proof (dot_sq_step (r t) (r (S t))) as e.
      pose proof (hin t) as i. change (norm sqrt (r t)) with (phi t) in i.
      unfold k0. assert (e2 : 2 * k1 t * phi t = 2 * (k1 t * phi t)) by cring_paths.
      rewrite e2. linarith. }
    assert (s1 : forall n, sum_range (fun t => 2 * k1 t) n ≤ 2 * C1).
    { intro n. rewrite <- (sum_range_mult_l 2 k1 n). pose proof (hs1 n). linarith. }
    pose proof (g st _ _ (2 * C1) s1 T) as b.
    rewrite !sq in b.
    assert (e3 : sum_range (fun t => k0 t + 2 * k2 t) T
                 = sum_range k0 T + sum_range (fun t => 2 * k2 t) T)
      by exact (fold_range_op k0 (fun t => 2 * k2 t) T).
    rewrite e3, <- (sum_range_mult_l 2 k2 T) in b.
    pose proof (hinc T). pose proof (hs2 T).
    assert (m : dot (r 0%nat) (r 0%nat) + 2 * C1 + (sum_range k0 T + 2 * sum_range k2 T)
                ≤ dot (r 0%nat) (r 0%nat) + 2 * C1 + (C0 + 2 * C2)) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos (2 * C1))) m).
    linarith.
  Qed.

  (** The same hypotheses bound [‖r(t)‖]: Theorem 13's bounded
      residual from Lemma 14's form. *)
  Lemma residual_bounded_kappa `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat} (r : nat -> fvec (R := R) d) (k1 k2 : nat -> R) (C0 C1 C2 : R)
    (hk1 : forall t, 0 ≤ k1 t) (hk2 : forall t, 0 ≤ k2 t)
    (hinc : forall T, sum_range (fun t => dot (r (S t) - r t) (r (S t) - r t)) T ≤ C0)
    (hs1 : forall T, sum_range k1 T ≤ C1) (hs2 : forall T, sum_range k2 T ≤ C2)
    (hin : forall t, dot (r (S t) - r t) (r t) ≤ k1 t * norm sqrt (r t) + k2 t)
    : {C : R & forall T, norm sqrt (r T) ≤ C}.
  Proof.
    exists (1 + exp (2 * C1) * (dot (r 0%nat) (r 0%nat) + 2 * C1 + (C0 + 2 * C2))).
    intro T. apply norm_le_of_sq_le.
    exact (residual_sq_le_kappa r k1 k2 C0 C1 C2 hk1 hk2 hinc hs1 hs2 hin T).
  Qed.

  (** [residual_sq_le] with the inner-product bound from [t₁] on and
      [f ≥ 0]: then [‖r(T)‖²] is at most the squares up to [t₁] plus
      the bound from [t₁]. *)
  Lemma residual_sq_le_from `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat} (r : nat -> fvec (R := R) d) (t1 : nat) (C0 F : R)
    (f : nat -> R) (f0 : forall t, 0 ≤ f t)
    (hinc : forall T, sum_range (fun t => dot (r (S t) - r t) (r (S t) - r t)) T ≤ C0)
    (hin : forall t, (t1 <= t)%nat -> dot (r (S t) - r t) (r t) ≤ f t)
    (hf : forall T, sum_range f T ≤ F) (T : nat)
    : dot (r T) (r T)
      ≤ sum_range (fun k => dot (r k) (r k)) t1 + (dot (r t1) (r t1) + C0 + 2 * F).
  Proof.
    pose proof (sum_range_nonneg (fun k => dot (r k) (r k)) t1 (fun k _ => dot_self_nonneg (r k)))
      as s0.
    set (r' := fun k => r (k + t1)%nat).
    assert (hinc' : forall T, sum_range (fun t => dot (r' (S t) - r' t) (r' (S t) - r' t)) T
                              ≤ C0).
    { intro T'. refine (Rle_trans _ _ _ _ (hinc (t1 + T')%nat)).
      rewrite sum_range_add.
      pose proof (sum_range_nonneg (fun t => dot (r (S t) - r t) (r (S t) - r t)) t1
                    (fun t _ => dot_self_nonneg (r (S t) - r t))).
      assert (e : sum_range (fun t => dot (r' (S t) - r' t) (r' (S t) - r' t)) T'
                  = sum_range (fun i => dot (r (S (t1 + i)) - r (t1 + i)%nat)
                                          (r (S (t1 + i)) - r (t1 + i)%nat)) T').
      { apply ap10. apply ap. apply path_forall; intro i.
        change (dot (r (S (i + t1)) - r (i + t1)%nat) (r (S (i + t1)) - r (i + t1)%nat)
                = dot (r (S (t1 + i)) - r (t1 + i)%nat) (r (S (t1 + i)) - r (t1 + i)%nat)).
        rewrite (nat_add_comm i t1). reflexivity. }
      rewrite e. linarith. }
    assert (hf' : forall T, sum_range (fun k => f (k + t1)%nat) T ≤ F).
    { intro T'. refine (Rle_trans _ _ _ _ (hf (t1 + T')%nat)).
      rewrite sum_range_add. pose proof (sum_range_nonneg f t1 (fun k _ => f0 k)).
      assert (e : sum_range (fun k => f (k + t1)%nat) T' = sum_range (fun i => f (t1 + i)%nat) T').
      { apply ap10. apply ap. apply path_forall; intro i. rewrite (nat_add_comm i t1).
        reflexivity. }
      rewrite e. linarith. }
    assert (hin' : forall t, dot (r' (S t) - r' t) (r' t) ≤ f (t + t1)%nat)
      by (intro t; exact (hin (t + t1)%nat (leq_add_l t1 t))).
    destruct (Rle_lt_dec (INR t1) (INR T)) as [h | h].
    - pose proof (residual_sq_le r' C0 F _ hinc' hin' hf' (T - t1)%nat) as k.
      unfold r' in k. rewrite (nat_add_sub_l_cancel (INR_le_inv _ _ h)) in k.
      change (dot (r t1) (r t1)) with (dot (r (0 + t1)%nat) (r (0 + t1)%nat)). linarith.
    - pose proof (INR_lt_inv _ _ h) as hT.
      pose proof (sum_range_le_length (fun k => dot (r k) (r k)) (fun k => dot_self_nonneg (r k))
                    (S T) t1 hT) as k.
      rewrite sum_range_succ in k.
      pose proof (sum_range_nonneg (fun k => dot (r k) (r k)) T (fun k _ => dot_self_nonneg (r k))).
      pose proof (residual_sq_le r' C0 F _ hinc' hin' hf' 0%nat) as k0.
      pose proof (dot_self_nonneg (r t1)).
      unfold r' in k0. change (dot (r t1) (r t1) ≤ dot (r t1) (r t1) + C0 + 2 * F) in k0.
      linarith.
  Qed.

End Residual.
