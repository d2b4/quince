(** Parseval's identity. The Fourier partial sums of a function of [L²] of
    [circle_measure] are its best approximations by combinations of the trigonometric
    system, and combinations are dense, so the partial sums converge to it in [L²].
    Hence the squares of its coefficients sum to [∫ f²], the products of two functions'
    coefficients to [∫ f g], and a function whose coefficients all vanish is zero almost
    everywhere: the system is complete.

    Original over [Fourier/CircleDense] and [LinearAlgebra/Orthonormal]. The statements
    are J. Lebl, Basic Analysis II, version 6.3, Theorem 11.8.13, p. 204, for real [L²]
    functions in place of Riemann integrable ones, and S. Axler, Measure, Integration &
    Real Analysis (GTM 282, 2020), author's PDF dated 12 June 2026, 11.30, p. 355, both
    read on the rendered page. The route through Fejér's theorem is Theorem 177 of
    C. Rodriguez's MIT 18.102 lecture notes by A. Lin (Spring 2021), p. 87, read on the
    rendered page; where the notes bound [σ_N] by their Proposition 176, this file uses
    best approximation.

    Contents:
    1. Combinations as classes
    2. Best approximation and the residual
    3. The partial sums converge in [L²]
    4. Parseval's identity and completeness
    5. Examples

    Layer: Fourier.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations OrderedSquares RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Series Sqrt.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProductNorm Orthonormal.
From Quince.Measure Require Import Borel AlmostEverywhere LpIntegrable LpSpace L2Inner L2Hilbert.
From Quince.Fourier Require Import CircleMeasure TrigSystem RiemannLebesgue FejerKernel
  PartialSums CircleDense.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Lemma pad_coef_sum_ge (a t : nat -> R) (N M : nat) (h : (N <= M)%nat)
  : sum_range (fun n => pad_coef a N n * t n) M = sum_range (fun n => a n * t n) N.
Proof.
  induction h as [| M h IH].
  - exact (pad_coef_sum a t N N (leq_refl N)).
  - rewrite sum_range_succ_r, IH, (pad_coef_ge a N M h). ring_paths.
Qed.

Section Parseval.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** * 1. Combinations as classes *)

  Definition trig_sum (a : nat -> R) (M : nat) (x : R) : R
    := sum_range (fun n => a n * trig n x) M.

  Global Instance islp_trig_sum (a : nat -> R) (M : nat) : IsLp circle_measure 2 (trig_sum a M)
    := islp_circle_continuous _ (continuity_pt_trig_sum a M).

  Lemma ortho_combo_class (a : nat -> R) (M : nat)
    : ortho_combo trig_class a M
      = lp_class circle_measure 2 (Build_LpFun circle_measure 2 (trig_sum a M) (islp_trig_sum a M)).
  Proof.
    induction M as [| M IH].
    - exact (lp_class_eq circle_measure 2 (lpf_zero circle_measure 2)
               (Build_LpFun circle_measure 2 (trig_sum a 0) (islp_trig_sum a 0))
               (ae_of_all circle_measure _ (fun _ => idpath))).
    - refine (ap (fun u => u + scalar (a M) (trig_class M)) IH @ _).
      exact (lp_class_eq circle_measure 2
               (lpf_plus circle_measure 2 one_le_two (Build_LpFun circle_measure 2 (trig_sum a M) (islp_trig_sum a M))
                  (lpf_scal circle_measure 2 (a M) (Build_LpFun circle_measure 2 (trig M) (islp_trig M))))
               (Build_LpFun circle_measure 2 (trig_sum a (S M)) (islp_trig_sum a (S M)))
               (ae_of_all circle_measure _ (fun _ => idpath))).
  Qed.

  Context (f : R -> R) `{lf : !IsLp circle_measure 2 f}.

  Local Notation v := (lp_class circle_measure 2 (Build_LpFun circle_measure 2 f lf)).

  Lemma norm_combo (a : nat -> R) (M : nat)
    : ip_norm sqrt (l2_qinner circle_measure) (v - ortho_combo trig_class a M)
      = lp_norm circle_measure 2 (fun x => f x - trig_sum a M x).
  Proof.
    rewrite ortho_combo_class. exact (l2_inner_dist circle_measure v _).
  Qed.

  (** * 2. Best approximation and the residual *)

  Theorem fourier_best (a : nat -> R) (M : nat)
    : lp_norm circle_measure 2 (fun x => f x - trig_sum (fourier_coef f) M x)
      ≤ lp_norm circle_measure 2 (fun x => f x - trig_sum a M x).
  Proof.
    rewrite <- !norm_combo.
    exact (ortho_best_approx sqrt sqrt_pos sqrt_sqrt (l2_qinner circle_measure) trig_class
             trig_class_orthonormal v a M).
  Qed.

  Theorem fourier_residual (M : nat)
    : lp_norm circle_measure 2 (fun x => f x - trig_sum (fourier_coef f) M x)
        * lp_norm circle_measure 2 (fun x => f x - trig_sum (fourier_coef f) M x)
      = l2_inner circle_measure f f - sum_range (fun n => fourier_coef f n * fourier_coef f n) M.
  Proof.
    refine (_ @ ortho_partial_residual (l2_qinner circle_measure) trig_class
                  trig_class_orthonormal v M).
    rewrite (lp_norm_square circle_measure).
    change (ortho_partial (l2_qinner circle_measure) trig_class v M)
      with (ortho_combo trig_class (fourier_coef f) M).
    rewrite ortho_combo_class. reflexivity.
  Qed.

  (** * 3. The partial sums converge in [L²] *)

  Theorem fourier_sum_l2 (eps : R) (he : 0 < eps)
    : merely {N : nat & forall M, (N <= M)%nat
        -> lp_norm circle_measure 2 (fun x => f x - trig_sum (fourier_coef f) M x) < eps}.
  Proof.
    pose proof (trig_poly_dense f eps he) as t.
    strip_truncations. destruct t as [N [a h]].
    refine (tr (N; fun M hM => _)).
    refine (Rle_lt_trans _ _ _ (fourier_best (pad_coef a N) M) _).
    assert (e : (fun x => f x - trig_sum (pad_coef a N) M x)
                = (fun x => f x - sum_range (fun n => a n * trig n x) N)).
    { apply path_forall. intros x. apply (ap (fun u => f x - u)).
      exact (pad_coef_sum_ge a (fun n => trig n x) N M hM). }
    rewrite e. exact h.
  Qed.

  Theorem fourier_partial_l2
    : Un_cv (fun N => lp_norm circle_measure 2 (fun x => f x - fourier_partial f N x)) 0.
  Proof.
    intros eps he.
    pose proof (fourier_sum_l2 eps he) as t.
    strip_truncations. destruct t as [N h].
    refine (tr (N; fun n hn => _)).
    rewrite Rdist_0_r, (Rabs_pos_eq _ (lp_norm_nonneg circle_measure 2 _)).
    exact (h (S (n + n))%nat (leq_succ_r (leq_trans hn (leq_add_r n n)))).
  Qed.

  (** * 4. Parseval's identity and completeness *)

  Theorem trig_parseval
    : infinite_sum (fun n => fourier_coef f n * fourier_coef f n) (l2_inner circle_measure f f).
  Proof.
    intros eps he.
    pose proof (sqrt_lt_pos _ he) as hr.
    pose proof (sqrt_sqrt eps (Rlt_le_incl _ _ he)) as er.
    pose proof (fourier_sum_l2 (sqrt eps) hr) as t.
    strip_truncations. destruct t as [N h].
    refine (tr (N; fun n hn => _)).
    pose proof (h (S n) (leq_succ_r hn)) as q.
    pose proof (fourier_residual (S n)) as e.
    pose proof (lp_norm_nonneg circle_measure 2 (fun x => f x - trig_sum (fourier_coef f) (S n) x)) as q0.
    change (Rdist (sum_range (fun k => fourier_coef f k * fourier_coef f k) (S n))
              (l2_inner circle_measure f f) < eps).
    pose (Q := lp_norm circle_measure 2 (fun x => f x - trig_sum (fourier_coef f) (S n) x)).
    change (Q < sqrt eps) in q. change (0 ≤ Q) in q0.
    change (Q * Q = l2_inner circle_measure f f
                    - sum_range (fun k => fourier_coef f k * fourier_coef f k) (S n)) in e.
    clearbody Q.
    pose proof (Rmult_le_compat_l _ _ _ q0 (Rlt_le_incl _ _ q)) as m1.
    pose proof (Rmult_lt_compat_r _ _ _ hr q) as m2.
    pose proof (square_nonneg Q) as s0.
    apply Rdist_lt_of_bounds; linarith.
  Qed.

End Parseval.

Section Consequences.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Theorem trig_parseval_inner (f g : R -> R) `{!IsLp circle_measure 2 f} `{!IsLp circle_measure 2 g}
    : infinite_sum (fun n => fourier_coef f n * fourier_coef g n) (l2_inner circle_measure f g).
  Proof.
    pose proof Rlt_0_2 as h2.
    pose proof (islp_plus circle_measure 2 one_le_two f g) as lp.
    assert (ec : forall n, fourier_coef (fun x => f x + g x) n = fourier_coef f n + fourier_coef g n).
    { intros n. exact (l2_inner_plus_l circle_measure f g (trig n)). }
    assert (ei : l2_inner circle_measure (fun x => f x + g x) (fun x => f x + g x)
                 = l2_inner circle_measure f f + l2_inner circle_measure f g
                   + (l2_inner circle_measure f g + l2_inner circle_measure g g)).
    { rewrite (l2_inner_plus_l circle_measure f g (fun x => f x + g x)).
      rewrite (l2_inner_sym circle_measure f (fun x => f x + g x)),
        (l2_inner_sym circle_measure g (fun x => f x + g x)),
        (l2_inner_plus_l circle_measure f g f), (l2_inner_plus_l circle_measure f g g),
        (l2_inner_sym circle_measure g f).
      ring_paths. }
    pose proof (trig_parseval (fun x => f x + g x)) as pa.
    rewrite ei in pa.
    pose proof (infinite_sum_minus _ _ _ _
                  (infinite_sum_minus _ _ _ _ pa (trig_parseval f)) (trig_parseval g)) as pm.
    pose proof (infinite_sum_scal (/ 2) _ _ pm) as ps.
    refine (transport (infinite_sum _) _
              (infinite_sum_ext _ _ _ (fun n => _) ps)).
    - field_lra.
    - cbn beta. rewrite (ec n). field_lra.
  Qed.

  Corollary trig_complete (f : R -> R) `{lf : !IsLp circle_measure 2 f}
    (h0 : forall n, fourier_coef f n = 0)
    : ae_eq circle_measure f (fun _ => 0).
  Proof.
    pose proof (trig_parseval f) as pa.
    assert (z : l2_inner circle_measure f f = 0).
    { refine (infinite_sum_unique _ _ _ pa (infinite_sum_ext (fun _ => 0) _ 0 (fun n => _) infinite_sum_zero)).
      rewrite (h0 n). ring_paths. }
    assert (nz : lp_norm circle_measure 2 f = 0).
    { apply Rle_antisym; [| exact (lp_norm_nonneg circle_measure 2 f)].
      apply le_of_square_le; [exact (Rle_refl 0) |].
      rewrite (lp_norm_square circle_measure), z.
      refine (transport (fun u => 0 ≤ u) _ (Rle_refl 0)). ring_paths. }
    refine (ae_eq_of_lp_class circle_measure 2 one_le_two (Build_LpFun circle_measure 2 f lf)
              (lpf_zero circle_measure 2) _).
    exact (lp_qnorm_eq_zero circle_measure 2 one_le_two
             (lp_class circle_measure 2 (Build_LpFun circle_measure 2 f lf)) nz).
  Qed.

End Consequences.

(** * 5. Examples *)

Example trig_sum_one_at `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (a : nat -> R) (x : R)
  : trig_sum a 1%nat x = 0 + a 0%nat * trig 0%nat x := idpath.
