(** The coefficients of a uniformly convergent trigonometric series. A trigonometric
    polynomial [Σ_{k<M} b k · trig k] has coefficient [b n] at [n < M] and [0] beyond, by
    orthonormality. A series [g x = Σ_k b k · trig k x] with [|b k| ≤ M k] and
    [Σ M k] convergent converges at every [x], uniformly by the M-test, so [g] is
    continuous; and its coefficients are the [b n]: the coefficient [n] of
    [g − Σ_{k≤N} b k trig k] is at most [(1/√π) · 2π · sup |g − Σ_{k≤N} …|]
    ([RiemannLebesgue.fourier_coef_l1_bound]), and the supremum tends to [0].

    A continuous periodic function whose coefficients are absolutely summable is the
    sum of its Fourier series at every point: the series' partial sums converge, so their
    Cesàro means, which are the Fejér means, converge to the same sum, and the Fejér
    means converge to the function ([Fourier/Fejer]).

    Original. The integration of a uniformly convergent Fourier series term by term is
    J. Lebl, Basic Analysis II (version 6.3, 2026), Corollary 11.2.12 and Example 11.2.13,
    p. 149; the M-test is Theorem 11.2.4, p. 146.

    Contents:
    1. Trigonometric polynomials
    2. Uniformly convergent series
    3. Absolutely convergent Fourier series

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Dist.
From Quince.Reals Require Import Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import PositivityFunctions.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Pi.
From Quince.Analysis Require Import Sqrt.
From Quince.Analysis Require Import UniformConvergence.
From Quince.Analysis Require Import SeriesValue.
From Quince.Analysis Require Import Cesaro.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import Integrable.
From Quince.Measure Require Import IntegralLinear.
From Quince.Measure Require Import L2Inner.
From Quince.Fourier Require Import CircleMeasure.
From Quince.Fourier Require Import TrigFunctions.
From Quince.Fourier Require Import TrigSystem.
From Quince.Fourier Require Import RiemannLebesgue.
From Quince.Fourier Require Import Periodic.
From Quince.Fourier Require Import PartialSums.
From Quince.Fourier Require Import Fejer.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Trigonometric polynomials *)

Section TrigPolynomial.
  Context `{HasTrChoice 0 nat}.

  Lemma fourier_coef_trig_sum `{lem : ExcludedMiddle} `{ua : Univalence} (b : nat -> R)
      (M n : nat)
    : fourier_coef (trig_sum b M) n = if dec (n < M)%nat then b n else 0.
  Proof.
    induction M as [| M IH].
    - destruct (dec (n < 0)%nat) as [l | _]; [destruct (not_lt_zero_r _ l) |].
      rewrite fourier_coef_at.
      refine (ap (integral circle_measure) (path_forall _ (fun _ => 0) (fun x => _))
                @ integral_zero circle_measure).
      unfold trig_sum. cbn. cring_paths.
    - change (fourier_coef (fun x => trig_sum b M x + b M * trig M x) n
              = if dec (n < M.+1)%nat then b n else 0).
      unfold fourier_coef.
      pose proof (islp_trig_sum b M) as l1.
      pose proof (islp_circle_continuous _
                    (fun x => continuity_pt_scal (b M) _ _ (continuity_pt_trig M x))) as l2.
      pose proof (islp_circle_continuous _ (continuity_pt_trig M)) as l3.
      pose proof (islp_circle_continuous _ (continuity_pt_trig n)) as l4.
      rewrite (l2_inner_plus_l circle_measure (trig_sum b M) (fun x => b M * trig M x) (trig n)).
      rewrite (l2_inner_scal_l circle_measure (b M) (trig M) (trig n)).
      change (l2_inner circle_measure (trig_sum b M) (trig n)) with (fourier_coef (trig_sum b M) n).
      rewrite IH, trig_orthonormal.
      destruct (dec (M = n)) as [e | ne].
      + destruct e. destruct (dec (M < M)%nat) as [l | _]; [destruct (lt_irrefl _ l) |].
        destruct (dec (M < M.+1)%nat) as [_ | l]; [cring_paths | destruct (l (leq_refl _))].
      + destruct (dec (n < M)%nat) as [l | l]; destruct (dec (n < M.+1)%nat) as [l' | l'].
        * cring_paths.
        * destruct (l' (leq_succ_r l)).
        * destruct (ne (leq_antisym (fst geq_iff_not_lt l) (leq_pred' l'))).
        * cring_paths.
  Qed.
End TrigPolynomial.

(** * 2. Uniformly convergent series *)

(** The sum of [b k · trig k x]; it converges for the [b] of this section. *)
Definition trig_series `{lem : ExcludedMiddle} `{ua : Univalence} (b : nat -> R) (x : R) : R
  := series_value (fun k => b k * trig k x).

Example trig_series_zero `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
  : trig_series (fun _ => 0) x = 0.
Proof. apply series_value_pointwise_zero. intros k. cring_paths. Qed.

Section UniformSeries.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (b M : nat -> R) (Ms : R)
    (hM : infinite_sum M Ms) (hb : forall k, Rabs (b k) ≤ M k).

  Lemma trig_series_term_bound (k : nat) (x : R) : Rabs (b k * trig k x) ≤ / sqrt pi * M k.
  Proof.
    rewrite (Rmult_comm (/ sqrt pi)).
    exact (Rabs_mult_le _ _ _ _ (hb k) (trig_bound k x)).
  Qed.

  Lemma trig_series_sum (x : R) : infinite_sum (fun k => b k * trig k x) (trig_series b x).
  Proof.
    exact (series_value_dominated _ _ _ (infinite_sum_scal _ _ _ hM)
             (fun k => trig_series_term_bound k x)).
  Qed.

  (** The partial sum [N] is within the tail of [Σ M/√π] of the sum, at every [x]. *)
  Lemma trig_series_tail (x : R) (N : nat)
    : Rdist (trig_sum b N.+1 x) (trig_series b x)
      ≤ / sqrt pi * Ms - sum_f_R0 (fun k => / sqrt pi * M k) N.
  Proof.
    exact (tail_bound (fun k x => b k * trig k x) _ _ x _ (infinite_sum_scal _ _ _ hM)
             (fun k => trig_series_term_bound k x) (trig_series_sum x) N).
  Qed.

  Lemma continuity_pt_trig_series (x : R) : continuity_pt (trig_series b) x.
  Proof.
    refine (cvu_continuity (fun N => trig_sum b N.+1) (trig_series b) (x - 1) (x + 1) _ x
              (fun N => continuity_pt_trig_sum b _ x) _ _).
    - exact (weierstrass_m (fun k x => b k * trig k x) _ (x - 1) (x + 1) _
               (infinite_sum_scal _ _ _ hM) (fun k y _ _ => trig_series_term_bound k y) _
               (fun y _ _ => trig_series_sum y)).
    - linarith.
    - linarith.
  Qed.

  Theorem fourier_coef_trig_series `{HasTrChoice 0 nat} (n : nat)
    : fourier_coef (trig_series b) n = b n.
  Proof.
    pose proof continuity_pt_trig_series as cg.
    apply cond_eq. intros eps he.
    set (K := / sqrt pi * (2 * pi)).
    assert (hK : 0 < K).
    { pose proof (inv_sqrt_pos _ pi_pos). pose proof pi_pos. unfold K. positivity. }
    refine (Trunc_rec _ (infinite_sum_scal (/ sqrt pi) _ _ hM _ (Rdiv_pos _ _ he hK))).
    intros [N0 hN0].
    set (N := (N0 + n)%nat).
    pose proof (hN0 N (leq_add_r _ _)) as hN.
    set (S := trig_sum b N.+1).
    set (r := / sqrt pi * Ms - sum_f_R0 (fun k => / sqrt pi * M k) N).
    assert (hr : r < eps / K).
    { exact (Rle_lt_trans _ _ _ (Rle_abs _) (Rlt_rewrite_l (Rdist_sym _ _) hN)). }
    assert (pt : forall x, Rabs (trig_series b x - S x) ≤ r).
    { intros x. exact (Rle_rewrite_l (Rdist_sym _ _) (trig_series_tail x N)). }
    assert (bn : fourier_coef S n = b n).
    { unfold S. rewrite fourier_coef_trig_sum.
      destruct (dec (n < N.+1)%nat) as [_ | l]; [reflexivity |].
      destruct (l (leq_succ (leq_add_l _ _))). }
    pose proof (integrable_circle_continuous _ cg) as ig.
    pose proof (integrable_circle_continuous S (continuity_pt_trig_sum b _)) as iS.
    pose proof (integrable_circle_continuous (fun x => trig_series b x - S x)
                  (fun x => continuity_pt_minus _ _ _ (cg x) (continuity_pt_trig_sum b _ x))) as id.
    pose proof (integrable_circle_continuous (fun _ => r) (fun x => continuity_pt_const r x)) as ic.
    pose proof (integrable_abs circle_measure (fun x => trig_series b x - S x)) as ia.
    rewrite <- bn. unfold Rdist. rewrite <- (fourier_coef_minus S (trig_series b)).
    refine (Rle_lt_trans _ _ _ (fourier_coef_l1_bound _ n) _).
    refine (Rle_lt_trans _ (/ sqrt pi * (r * (2 * pi))) _ _ _).
    - apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (inv_sqrt_pos _ pi_pos)) |].
      rewrite <- circle_const. exact (integral_mono circle_measure _ _ pt).
    - assert (e : / sqrt pi * (r * (2 * pi)) = K * r) by (unfold K; cring_paths).
      assert (e' : eps = K * (eps / K)) by (cfield_paths; exact (Rlt_neq _ hK)).
      rewrite e, e'. exact (Rmult_lt_compat_l _ _ _ hK hr).
  Qed.
End UniformSeries.

(** * 3. Absolutely convergent Fourier series *)

(** A continuous periodic [f] whose coefficients are absolutely summable is the sum of
    its Fourier series at every [x]: the partial sums [Σ_{k≤2N} a k trig k x] converge to
    the series' sum, so their Cesàro means, the Fejér means, converge to it as well, and
    the Fejér means converge to [f x]. *)
Theorem trig_series_fourier `{HasTrChoice 0 nat} `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (hf : forall x, continuity_pt f x) (hp : periodic f) (s : R)
    (hs : infinite_sum (fun k => Rabs (fourier_coef f k)) s) (x : R)
  : trig_series (fourier_coef f) x = f x.
Proof.
  set (a := fourier_coef f).
  pose proof (trig_series_sum a (fun k => Rabs (a k)) s hs (fun k => Rle_refl _) x) as h0.
  (* the partial sums of odd length are a subsequence *)
  assert (h1 : Un_cv (fun k => fourier_partial f k x) (trig_series a x))
    by exact (Un_cv_subseq _ _ (fun k => (k + k)%nat) (fun k => leq_add_r k k) h0).
  pose proof (cvu_pointwise _ _ (x - 1) (x + 1) x (fejer f hf hp (x - 1) (x + 1))) as h3.
  refine (UL_sequence _ _ _ (cesaro _ _ h1) (Un_cv_ext _ _ _ (fun N => _) (h3 _ _))).
  - unfold fejer_mean, average. cring_paths.
  - linarith.
  - linarith.
Qed.
