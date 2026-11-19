(** Simple functions are dense in [Lᵖ]. The [n]-th simple approximant
    of a real [y] is [approx_real y n], the approximant of its positive
    part less that of its negative part (SimpleFunction's [approx]); it
    lies between [0] and [y] and tends to [y]. For a measurable
    [f : X -> R] the functions [simple_approx f n] are differences of
    two simple functions, each bounded by [|f|], so in [Lᵖ] with [f]
    ([islp_simple_approx]). Since [|f - simple_approx f n|ᵖ] is bounded
    by [|f|ᵖ] and tends to [0] pointwise, dominated convergence gives
    [‖f - simple_approx f n‖ₚ → 0] for every [0 < p]
    ([lp_norm_simple_approx_cv]), and so a difference of two simple
    functions in [Lᵖ] within any [ε] of [f] ([simple_dense_lp]).

    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026), 3.44
    (p. 96) and Exercise 7A.17 (p. 200), which allows [p = ∞] and
    complex-valued [f] as well, read on the rendered pages; here [f] is
    real.

    Contents:
    1. Real approximants
    2. Density in [Lᵖ]
    3. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra Continuity RealPower PowerContinuity.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSup ExtendedSeries ExtendedIncreasing Measure MeasurableReal
  MeasurableExtended SimpleFunction SimpleApproximation SimpleRep Integral Integrable
  DominatedConvergence LpIntegrable.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. Real approximants *)

Section Approximants.


  Lemma approx_real_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) (hy : 0 ≤ y) (n : nat) : approx (of_real y) n ≤ y.
  Proof.
    assert (q : of_real (approx (of_real y) n) ≤ fin y hy).
    { rewrite <- (of_real_fin y hy). exact (approx_le _ n). }
    rewrite (of_real_fin _ (approx_nonneg _ n)) in q. exact q.
  Qed.

  Lemma approx_real_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) (hy : 0 ≤ y) : Un_cv (fun n => approx (of_real y) n) y.
  Proof.
    refine (cv_of_is_sup_of_real _ (approx_nonneg _) (approx_succ _) y hy _).
    exact (transport (is_sup _) (sup_seq_approx (of_real y)) (sup_exists _).2).
  Qed.

  Lemma approx_real_nonpos `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) (hy : y ≤ 0) (n : nat) : approx (of_real y) n = 0.
  Proof.
    rewrite (of_real_nonpos y hy), <- of_real_zero.
    exact (Rle_antisym _ _ (approx_real_le 0 (Rle_refl 0) n) (approx_nonneg _ n)).
  Qed.

  Lemma approx_of_real_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) (n : nat) : Rabs (approx (of_real y) n) ≤ Rabs y.
  Proof.
    rewrite (Rabs_pos_eq _ (approx_nonneg _ n)).
    destruct (Rle_lt_dec 0 y) as [hy | hy].
    - rewrite (Rabs_pos_eq y hy). exact (approx_real_le y hy n).
    - rewrite (approx_real_nonpos y (Rlt_le_incl _ _ hy) n). exact (Rabs_pos y).
  Qed.

  (** The [n]-th approximant of a real: that of its positive part less
      that of its negative part. *)
  Definition approx_real `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) (n : nat) : R
    := approx (of_real y) n - approx (of_real (- y)) n.

  Lemma approx_real_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) (hy : 0 ≤ y) (n : nat) : approx_real y n = approx (of_real y) n.
  Proof.
    unfold approx_real. rewrite (approx_real_nonpos (- y) ltac:(linarith) n). cring_paths.
  Qed.

  Lemma approx_real_neg `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) (hy : y ≤ 0) (n : nat)
    : approx_real y n = - approx (of_real (- y)) n.
  Proof.
    unfold approx_real. rewrite (approx_real_nonpos y hy n). cring_paths.
  Qed.

  Lemma approx_real_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) (n : nat) : Rabs (approx_real y n) ≤ Rabs y.
  Proof.
    destruct (Rle_lt_dec 0 y) as [hy | hy].
    - rewrite (approx_real_pos y hy n), (Rabs_pos_eq y hy), (Rabs_pos_eq _ (approx_nonneg _ n)).
      exact (approx_real_le y hy n).
    - rewrite (approx_real_neg y (Rlt_le_incl _ _ hy) n), Rabs_Ropp, (Rabs_left y hy),
        (Rabs_pos_eq _ (approx_nonneg _ n)).
      exact (approx_real_le (- y) ltac:(linarith) n).
  Qed.

  Lemma approx_real_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) (n : nat) : Rabs (y - approx_real y n) ≤ Rabs y.
  Proof.
    destruct (Rle_lt_dec 0 y) as [hy | hy].
    - rewrite (approx_real_pos y hy n), (Rabs_pos_eq y hy).
      pose proof (approx_real_le y hy n). pose proof (approx_nonneg (of_real y) n).
      rewrite Rabs_pos_eq; linarith.
    - rewrite (approx_real_neg y (Rlt_le_incl _ _ hy) n), (Rabs_left y hy).
      pose proof (approx_real_le (- y) ltac:(linarith) n).
      pose proof (approx_nonneg (of_real (- y)) n).
      rewrite Rabs_left1; linarith.
  Qed.

  Lemma approx_real_cv_signed `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) : Un_cv (approx_real y) y.
  Proof.
    destruct (Rle_lt_dec 0 y) as [hy | hy].
    - exact (Un_cv_ext _ _ _ (fun n => (approx_real_pos y hy n)^) (approx_real_cv y hy)).
    - refine (Un_cv_ext _ _ _ (fun n => (approx_real_neg y (Rlt_le_incl _ _ hy) n)^) _).
      pose proof (CV_opp _ _ (approx_real_cv (- y) ltac:(linarith))) as c.
      assert (e : - - y = y) by cring_paths. rewrite e in c. exact c.
  Qed.

End Approximants.

(** * 2. Density in [Lᵖ] *)

Section Dense.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal).

  (** A measurable function bounded by one in [Lᵖ] is in [Lᵖ]. *)
  Lemma islp_dominated `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : R) (hp : 0 < p) (f g : X -> R) `{!IsMeasurableMap g}
    `{!IsLp mu p f} (h : forall x, Rabs (g x) ≤ Rabs (f x))
    : IsLp mu p g.
  Proof.
    split; [exact _ |].
    pose proof (measurable_power p hp g).
    apply (integrable_dominated mu _ (fun x => power (Rabs (f x)) p)).
    intros x. rewrite !(Rabs_pos_eq _ (power_nonneg _ _)).
    exact (power_le_base _ _ _ (Rlt_le_incl _ _ hp) (h x)).
  Qed.

  (** The [n]-th simple approximant of [f]. *)
  Definition simple_approx `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> R) (n : nat) (x : X) : R := approx_real (f x) n.

  Global Instance measurable_simple_approx `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> R) `{!IsMeasurableMap f} (n : nat)
    : IsMeasurableMap (simple_approx f n).
  Proof. unfold simple_approx, approx_real. exact _. Qed.

  Lemma islp_simple_approx `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : R) (hp : 0 < p) (f : X -> R) `{!IsLp mu p f} (n : nat)
    : IsLp mu p (simple_approx f n).
  Proof. exact (islp_dominated p hp f _ (fun x => approx_real_abs (f x) n)). Qed.

  (** [|f - simple_approx f n|ᵖ] is bounded by [|f|ᵖ] and tends to [0]
      pointwise, so its integral tends to [0]. *)
  Theorem lp_norm_simple_approx_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (p : R) (hp : 0 < p) (f : X -> R) `{!IsLp mu p f}
    : Un_cv (fun n => lp_norm mu p (fun x => f x - simple_approx f n x)) 0.
  Proof.
    pose (u := fun n x => power (Rabs (f x - simple_approx f n x)) p).
    assert (hu : forall n, IsMeasurableMap (u n)) by (intro n; exact (measurable_power p hp _)).
    assert (c : forall x, Un_cv (fun n => u n x) 0).
    { intros x.
      assert (d : Un_cv (fun n => Rabs (f x - simple_approx f n x)) 0).
      { intros eps pe. pose proof (approx_real_cv_signed (f x) eps pe) as t. strip_truncations.
        destruct t as [N t]. refine (tr (N; fun n q => _)).
        rewrite Rdist_0_r, (Rabs_pos_eq _ (Rabs_pos _)), Rabs_minus_sym. exact (t n q). }
      pose proof (continuity_seq (fun b => power b p) _ 0 (continuity_power p hp 0) d) as e.
      cbv beta in e. rewrite (power_nonpos_base 0 p (Rle_refl 0)) in e. exact e. }
    assert (b : forall n x, Rabs (u n x) ≤ power (Rabs (f x)) p).
    { intros n x. unfold u. rewrite (Rabs_pos_eq _ (power_nonneg _ _)).
      exact (power_le_base _ _ _ (Rlt_le_incl _ _ hp) (approx_real_dist (f x) n)). }
    pose proof (dominated_convergence mu u hu (fun _ => 0) c (fun x => power (Rabs (f x)) p) b)
      as dc.
    rewrite (integral_zero mu) in dc.
    pose proof (continuity_seq (fun b => power b (/ p)) _ 0
                  (continuity_power (/ p) (Rinv_pos p hp) 0) dc) as e.
    cbv beta in e. rewrite (power_nonpos_base 0 (/ p) (Rle_refl 0)) in e. exact e.
  Qed.

  (** Axler's Exercise 7A.17, for real [f] and [0 < p < ∞]: a difference of two
      simple functions in [Lᵖ] lies within [ε] of [f]. *)
  Corollary simple_dense_lp `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (p : R) (hp : 0 < p) (f : X -> R) `{!IsLp mu p f} (eps : R)
    (he : 0 < eps)
    : merely {s : X -> R & {t : X -> R & (IsSimple s * IsSimple t * IsLp mu p s * IsLp mu p t
                * (lp_norm mu p (fun x => f x - (s x - t x)) < eps))%type}}.
  Proof.
    pose proof (lp_norm_simple_approx_cv p hp f eps he) as c. strip_truncations.
    destruct c as [N c]. pose proof (c N (leq_refl N)) as cN.
    rewrite Rdist_0_r, (Rabs_pos_eq _ (lp_norm_nonneg mu _ _)) in cN.
    refine (tr (fun x => approx (of_real (f x)) N; (fun x => approx (of_real (- f x)) N; _))).
    refine (_, _, islp_dominated p hp f _ (fun x => approx_of_real_abs (f x) N),
            islp_dominated p hp f _ (fun x => _), cN).
    rewrite <- (Rabs_Ropp (f x)). exact (approx_of_real_abs (- f x) N).
  Qed.

End Dense.

(** * 3. Examples *)

Example approx_real_zero `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : approx_real 0 n = 0.
Proof.
  rewrite (approx_real_pos 0 (Rle_refl 0) n). exact (approx_real_nonpos 0 (Rle_refl 0) n).
Qed.

Example simple_approx_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (f : X -> R) (n : nat)
  (x : X)
  : simple_approx f n x = approx (of_real (f x)) n - approx (of_real (- f x)) n
  := idpath.
