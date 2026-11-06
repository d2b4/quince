(** Orthonormal families in an inner product space over an ordered field, as
    sequences. For a family [e] and coefficients [a], the combination
    [ortho_combo e a n = Σ_{k<n} a k · e k] has
    [‖v - Σ a k · e k‖² = ‖v‖² - Σ ⟨v, e k⟩² + Σ (⟨v, e k⟩ - a k)²]
    ([ortho_combo_residual]), and three results follow from that one identity:
    the residual of the partial sum [ortho_partial], Bessel's inequality
    [bessel], and the partial sum as the best approximation among combinations
    of the first [n] vectors ([ortho_best_approx_square], [ortho_best_approx]).

    Original over [LinearAlgebra/InnerProduct]. Bessel's inequality is S. Axler,
    Measure, Integration & Real Analysis (GTM 282, 2020), author's PDF dated
    12 June 2026, 8.57, p. 241, stated here for the partial sums of a sequence,
    which bound his sum over the whole family. The statements hold over any
    ordered field, so no square root enters until the norm.

    Contents:
    1. Orthonormal families and combinations
    2. Inner products of combinations
    3. The residual, Bessel and best approximation
    4. The norm

    Layer: LinearAlgebra.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Ring Field
  OrderedRing OrderedSquares RangeSum.
From Quince.Algebra Require Import Module CRingTactic.
From Quince.LinearAlgebra Require Import InnerProduct InnerProductNorm.

Local Open Scope hierarchy_scope.

#[local] Existing Instance issemiring_isring.

Section Orthonormal.

  Context {F : Type} `{IsOrderedField F} {V : Type} `{Plus V, Zero V, Neg V, Scalar F V}
    (ip : V -> V -> F) `{!IsInnerProduct V ip}.

  (** * 1. Orthonormal families and combinations *)

  Definition orthonormal (e : nat -> V) : Type
    := forall m n : nat, ip (e m) (e n) = if dec (m = n) then 1 else 0.

  Definition ortho_combo (e : nat -> V) (a : nat -> F) (n : nat) : V
    := sum_range (fun k => scalar (a k) (e k)) n.

  Definition ortho_partial (e : nat -> V) (v : V) (n : nat) : V
    := ortho_combo e (fun k => ip v (e k)) n.

  Example ortho_combo_two (e : nat -> V) (a : nat -> F)
    : ortho_combo e a 2 = 0 + scalar (a 0%nat) (e 0%nat) + scalar (a 1%nat) (e 1%nat)
    := idpath.

  Example orthonormal_apart (e : nat -> V) (he : orthonormal e) : ip (e 0%nat) (e 1%nat) = 0
    := he 0%nat 1%nat.

  Example ortho_partial_one (e : nat -> V) (v : V)
    : ortho_partial e v 1 = 0 + scalar (ip v (e 0%nat)) (e 0%nat)
    := idpath.

  (** * 2. Inner products of combinations *)

  Lemma inner_combo_r (e : nat -> V) (a : nat -> F) (u : V) (n : nat)
    : ip u (ortho_combo e a n) = sum_range (fun k => a k * ip u (e k)) n.
  Proof.
    induction n as [| n IH].
    - exact (inner_zero_r ip u).
    - exact (inner_plus_r ip _ _ _ @ ap011 plus IH (inner_scalar_r ip _ _ _)).
  Qed.

  Local Lemma sum_succ (f : nat -> F) (n : nat) : sum_range f (S n) = sum_range f n + f n.
  Proof. reflexivity. Qed.

  Lemma sum_square_sub (c a : nat -> F) (n : nat)
    : sum_range (fun k => (c k - a k) * (c k - a k)) n
      = sum_range (fun k => c k * c k) n
        - (sum_range (fun k => a k * c k) n + sum_range (fun k => a k * c k) n)
        + sum_range (fun k => a k * a k) n.
  Proof.
    induction n as [| n IH].
    - cbn. cring_paths.
    - rewrite !sum_succ, IH. cring_paths.
  Qed.

  Context (e : nat -> V) (he : orthonormal e).

  Lemma inner_basis_combo (a : nat -> F) (n : nat) : ip (e n) (ortho_combo e a n) = 0.
  Proof.
    refine (inner_combo_r e a (e n) n @ sum_range_zeros (fun k => a k * ip (e n) (e k)) n _).
    intros k hk.
    rewrite (he n k).
    destruct (dec (n = k)) as [p | _].
    - destruct p. elim (lt_irrefl _ hk).
    - exact (ring_mult_0_r _).
  Qed.

  Lemma inner_combo_self (a : nat -> F) (n : nat)
    : ip (ortho_combo e a n) (ortho_combo e a n) = sum_range (fun k => a k * a k) n.
  Proof.
    induction n as [| n IH].
    - exact (inner_zero_r ip 0).
    - change (ortho_combo e a (S n)) with (plus (ortho_combo e a n) (scalar (a n) (e n))).
      rewrite sum_succ, <- IH.
      rewrite (inner_plus_l ip), !(inner_plus_r ip), !(inner_scalar_l ip), !(inner_scalar_r ip).
      rewrite (inner_sym ip (ortho_combo e a n) (e n)), inner_basis_combo, (he n n).
      destruct (dec (n = n)) as [_ | ne].
      + cring_paths.
      + elim (ne idpath).
  Qed.

  (** * 3. The residual, Bessel and best approximation *)

  Theorem ortho_combo_residual (v : V) (a : nat -> F) (n : nat)
    : ip (v - ortho_combo e a n) (v - ortho_combo e a n)
      = ip v v - sum_range (fun k => ip v (e k) * ip v (e k)) n
        + sum_range (fun k => (ip v (e k) - a k) * (ip v (e k) - a k)) n.
  Proof.
    rewrite (sum_square_sub (fun k => ip v (e k)) a n).
    rewrite (inner_plus_l ip), !(inner_plus_r ip), (inner_neg_l ip), !(inner_neg_r ip).
    rewrite (inner_sym ip (ortho_combo e a n) v), (inner_neg_l ip), inner_combo_self, inner_combo_r.
    cring_paths.
  Qed.

  Theorem ortho_partial_residual (v : V) (n : nat)
    : ip (v - ortho_partial e v n) (v - ortho_partial e v n)
      = ip v v - sum_range (fun k => ip v (e k) * ip v (e k)) n.
  Proof.
    refine (ortho_combo_residual v _ n @ _).
    rewrite (sum_range_zeros (fun k => (ip v (e k) - ip v (e k)) * (ip v (e k) - ip v (e k))) n).
    - cring_paths.
    - intros k _. cring_paths.
  Qed.

  Theorem bessel (v : V) (n : nat)
    : sum_range (fun k => ip v (e k) * ip v (e k)) n ≤ ip v v.
  Proof.
    apply le_of_sub_nonneg.
    rewrite <- ortho_partial_residual.
    exact (inner_self_nonneg ip _).
  Qed.

  Theorem ortho_best_approx_square (v : V) (a : nat -> F) (n : nat)
    : ip (v - ortho_partial e v n) (v - ortho_partial e v n)
      ≤ ip (v - ortho_combo e a n) (v - ortho_combo e a n).
  Proof.
    apply le_of_sub_nonneg.
    rewrite ortho_partial_residual, ortho_combo_residual.
    pose proof (sum_range_nonneg (fun k => (ip v (e k) - a k) * (ip v (e k) - a k)) n
      (fun k _ => square_nonneg _)) as hs.
    generalize dependent (sum_range (fun k => (ip v (e k) - a k) * (ip v (e k) - a k)) n).
    intros s hs.
    refine (transport (fun w => 0 ≤ w) _ hs).
    cring_paths.
  Qed.
End Orthonormal.

(** * 4. The norm *)

Section Norm.

  Context {F : Type} `{IsOrderedField F} (sqrt : F -> F)
    (sqrt_nonneg : forall x, 0 ≤ sqrt x) (sqrt_square : forall x, 0 ≤ x -> sqrt x * sqrt x = x)
    {V : Type} `{Plus V, Zero V, Neg V, Scalar F V} (ip : V -> V -> F) `{!IsInnerProduct V ip}
    (e : nat -> V) (he : orthonormal ip e).

  Theorem ortho_best_approx (v : V) (a : nat -> F) (n : nat)
    : ip_norm sqrt ip (v - ortho_partial ip e v n) ≤ ip_norm sqrt ip (v - ortho_combo e a n).
  Proof.
    apply le_of_square_le.
    - exact (ip_norm_nonneg sqrt sqrt_nonneg ip _).
    - rewrite !(ip_norm_square sqrt sqrt_square ip).
      exact (ortho_best_approx_square ip e he v a n).
  Qed.

End Norm.
