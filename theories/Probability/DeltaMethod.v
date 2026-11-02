(** The delta method. If [r n (T n - θ)] converges in law to [Q0] with
    [r n → ∞], and [g] is differentiable at [θ] with derivative [d],
    then [r n (g (T n) - g θ)] converges in law to the image of [Q0]
    under [y ↦ d y] ([delta_method]).

    The proof follows Gentle's: [T n → θ] in probability, since
    [r n (T n - θ)] is tight (Slutsky's [tight_of_weak_conv]) and
    [r n] grows ([converges_in_probability_of_scaled]). Near [θ],
    [|g (θ + h) - g θ - d h| ≤ c |h|] ([derivative_remainder]), so the
    remainder [r n (g (T n) - g θ) - d r n (T n - θ)] is at most [c]
    times a tight sequence wherever [T n] is near [θ]: the two
    sequences are close in probability ([delta_remainder]). The
    continuous mapping theorem carries [Q0] to its image under
    [y ↦ d y], and closeness preserves the limit
    ([weak_conv_of_close]).

    Original, following Gentle, Theory of Statistics (the author's PDF,
    © 2000–2025), Theorem 1.46 (printed p. 94), there for k-vectors with
    [aₙ (Xₙ - bₙ)], [bₙ → b] and [g] continuously differentiable at each
    [bₙ]; here in one dimension with [bₙ = θ] constant and [g]
    differentiable at [θ] only.

    Contents:
    1. The first-order remainder
    2. Consistency of a scaled estimator
    3. The remainder is small in probability
    4. The delta method

    Layer: Probability.
    Dependencies: ProbabilityMeasure, RandomVariable, LebesgueExpectation,
    WeakConvergence, ConvergenceInProbability, Slutsky; Measure SigmaAlgebra,
    MeasurableMap, Borel, MeasureMonotone, FiniteMeasure,
    MeasurableReal; Analysis Sequences, FunctionLimits, Continuity,
    Derivatives; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    AbsTriangle, MinMax, Dist; Numbers Linarith; Hierarchy Operations,
    Notations, Orders, HPropLattice; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle MinMax Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences FunctionLimits Continuity Derivatives.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasureMonotone FiniteMeasure
  MeasurableReal.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable LebesgueExpectation WeakConvergence
  ConvergenceInProbability Slutsky.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The first-order remainder *)

(** Differentiability at [θ] bounds the first-order remainder by any
    [c > 0] times [|h|] for small [h]. *)
Lemma derivative_remainder (g : R -> R) (theta d : R) (hd : derivable_pt_lim g theta d)
  (c : R) (hc : 0 < c)
  : merely {delta : R & prod (0 < delta)
      (forall h, Rabs h < delta -> Rabs (g (theta + h) - g theta - d * h) ≤ c * Rabs h)}.
Proof.
  refine (Trunc_rec _ (hd c hc)). intros [delta [pd hdelta]].
  refine (tr (delta; (pd, fun h hh => _))).
  assert (key : h <> 0 -> Rabs (g (theta + h) - g theta - d * h) ≤ c * Rabs h).
  { intros nz.
    assert (hh' : Rdist h 0 < delta)
      by (unfold Rdist; rewrite (ltac:(ring_paths) : h - 0 = h); exact hh).
    pose proof (hdelta h nz hh') as q. unfold Rdist in q.
    rewrite (ltac:(field_paths; exact (neq_not_Req _ _ nz))
      : g (theta + h) - g theta - d * h = h * ((g (theta + h) - g theta) / h - d)).
    rewrite Rabs_mult, (Rmult_comm c).
    exact (Rmult_le_compat_l _ _ _ (Rabs_pos h) (Rlt_le_incl _ _ q)). }
  destruct (Rle_lt_dec h 0) as [l0 | l0]; [destruct (Rle_lt_dec 0 h) as [l1 | l1] |].
  - rewrite (Rle_antisym _ _ l0 l1), (ltac:(ring_paths) : theta + 0 = theta).
    rewrite (ltac:(ring_paths) : g theta - g theta - d * 0 = 0), Rabs_R0.
    rewrite (ltac:(ring_paths) : c * 0 = 0). exact (Rle_refl 0).
  - apply key. intros e. rewrite e in l1. exact (Rlt_irrefl 0 l1).
  - apply key. intros e. rewrite e in l0. exact (Rlt_irrefl 0 l0).
Qed.

Section Delta.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}.

  (** * 2. Consistency of a scaled estimator *)

  (** If [r n (T n - θ)] converges in law and [r n → ∞], then [T n → θ]
      in probability. *)
  Lemma converges_in_probability_of_scaled (T : nat -> X -> R) `{forall n, IsMeasurableMap (T n)}
    (theta : R) (r : nat -> R) (hr : forall M, merely {N : nat & forall n, (N <= n)%nat -> M ≤ r n})
    (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
    (w : weak_conv (fun n => law P (fun x => r n * (T n x - theta))) Q0)
    : converges_in_probability P T (fun _ => theta).
  Proof.
    intros eta he eps pe.
    refine (Trunc_rec _ (tight_of_weak_conv P (fun n x => r n * (T n x - theta)) Q0 w eps pe)).
    intros [M [pM [N1 k1]]].
    refine (Trunc_rec _ (hr (M / eta))). intros [N2 k2].
    refine (tr (nat_max N1 N2; fun n hn => _)).
    pose proof (k1 n (leq_trans (leq_nat_max_l N1 N2) hn)) as e1.
    pose proof (k2 n (leq_trans (leq_nat_max_r N1 N2) hn)) as e2.
    pose proof (Rdiv_pos _ _ pM he) as pq.
    assert (pr : 0 < r n) by linarith.
    assert (sub : P (level_gt (fun x => Rdist (T n x) theta) eta)
                  ≤ P (level_gt (fun x => Rabs (r n * (T n x - theta))) M)).
    { refine (measure_mono P _ _ (measurable_far _ _ _ _ eta) (measurable_abs_gt _ _ M) _).
      intros x hx. change (eta < Rdist (T n x) theta) in hx.
      change (M < Rabs (r n * (T n x - theta))).
      rewrite Rabs_mult, (Rabs_pos_eq (r n) (Rlt_le_incl _ _ pr)). unfold Rdist in hx.
      refine (Rle_lt_trans _ _ _ _ (Rmult_lt_compat_l _ _ _ pr hx)).
      refine (Rle_trans _ (M / eta * eta) _ (Rle_of_eq _ _ _)
                (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ he) e2)).
      field_paths. exact (Rlt_Req_neq' _ he). }
    pose proof (measure_nonneg _ (measurable_far (T n) (fun _ => theta) _ _ eta)).
    apply Rdist_lt_of_bounds; linarith.
  Qed.

  (** * 3. The remainder is small in probability *)

  Lemma delta_remainder (T : nat -> X -> R) `{forall n, IsMeasurableMap (T n)}
    (theta : R) (r : nat -> R) (hr : forall M, merely {N : nat & forall n, (N <= n)%nat -> M ≤ r n})
    (g : R -> R) `{!IsMeasurableMap g} (d : R) (hd : derivable_pt_lim g theta d)
    (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
    (w : weak_conv (fun n => law P (fun x => r n * (T n x - theta))) Q0)
    : close_in_probability P (fun n x => d * (r n * (T n x - theta)))
        (fun n x => r n * (g (T n x) - g theta)).
  Proof.
    intros eta he eps pe.
    assert (pe2 : 0 < eps / 2) by linarith.
    (* A bound [M] for the tight sequence, then [δ] for the remainder at [η / M]. *)
    refine (Trunc_rec _ (tight_of_weak_conv P (fun n x => r n * (T n x - theta)) Q0 w _ pe2)).
    intros [M [pM [N1 k1]]].
    refine (Trunc_rec _ (derivative_remainder g theta d hd (eta / M) (Rdiv_pos _ _ he pM))).
    intros [delta [pd hdel]].
    assert (pd2 : 0 < delta / 2) by linarith.
    refine (Trunc_rec _ (converges_in_probability_of_scaled T theta r hr Q0 w _ pd2 _ pe2)).
    intros [N2 k2].
    refine (Trunc_rec _ (hr 0)). intros [K k3].
    refine (tr (nat_max (nat_max N1 N2) K; fun n hn => _)).
    pose proof (k1 n (leq_trans (leq_trans (leq_nat_max_l N1 N2) (leq_nat_max_l _ _)) hn)) as e1.
    pose proof (k2 n (leq_trans (leq_trans (leq_nat_max_r N1 N2) (leq_nat_max_l _ _)) hn)) as e2.
    pose proof (k3 n (leq_trans (leq_nat_max_r _ _) hn)) as e3.
    destruct (Rdist_lt_bounds _ _ _ e2) as [_ e2'].
    (* Far apart means [|r n (T n - θ)| > M] or [|T n - θ| > δ / 2]. *)
    assert (sub : P (level_gt (fun x => Rdist (d * (r n * (T n x - theta)))
                                              (r n * (g (T n x) - g theta))) eta)
                  ≤ P (level_gt (fun x => Rabs (r n * (T n x - theta))) M)
                    + P (level_gt (fun x => Rdist (T n x) theta) (delta / 2))).
    { refine (Rle_trans _ _ _ (measure_mono P _ _ (measurable_far _ _ _ _ eta)
                (measurable_join _ _ (measurable_abs_gt _ _ M) (measurable_far _ _ _ _ _)) _)
                (prob_join_le P _ _ (measurable_abs_gt _ _ M) (measurable_far _ _ _ _ _))).
      intros x hx.
      change (eta < Rdist (d * (r n * (T n x - theta))) (r n * (g (T n x) - g theta))) in hx.
      destruct (Rle_lt_dec (Rabs (r n * (T n x - theta))) M) as [l1 | l1];
        [| exact (tr (inl l1))].
      destruct (Rle_lt_dec (Rdist (T n x) theta) (delta / 2)) as [l2 | l2];
        [| exact (tr (inr l2))].
      elim (Rlt_not_le _ _ hx).
      assert (l3 : Rabs (T n x - theta) < delta) by (unfold Rdist in l2; linarith).
      pose proof (hdel (T n x - theta) l3) as q.
      rewrite (ltac:(ring_paths) : theta + (T n x - theta) = T n x) in q.
      rewrite Rabs_mult, (Rabs_pos_eq _ e3) in l1.
      unfold Rdist.
      rewrite (ltac:(ring_paths) : d * (r n * (T n x - theta)) - r n * (g (T n x) - g theta)
                                   = r n * - (g (T n x) - g theta - d * (T n x - theta))).
      rewrite Rabs_mult, Rabs_Ropp, (Rabs_pos_eq _ e3).
      refine (Rle_trans _ (r n * (eta / M * Rabs (T n x - theta))) _
                (Rmult_le_compat_l _ _ _ e3 q) _).
      rewrite (ltac:(ring_paths) : r n * (eta / M * Rabs (T n x - theta))
                                   = eta / M * (r n * Rabs (T n x - theta))).
      refine (Rle_trans _ (eta / M * M) _
                (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rdiv_pos _ _ he pM)) l1)
                (Rle_of_eq _ _ _)).
      field_paths. exact (Rlt_Req_neq' _ pM). }
    pose proof (measure_nonneg _ (measurable_far (T n) (fun _ => theta) _ _ (delta / 2))).
    pose proof (measure_nonneg _ (measurable_abs_gt (fun x => r n * (T n x - theta)) _ M)).
    pose proof (measure_nonneg _ (measurable_far (fun x => d * (r n * (T n x - theta)))
                                    (fun x => r n * (g (T n x) - g theta)) _ _ eta)).
    apply Rdist_lt_of_bounds; linarith.
  Qed.

End Delta.

(** * 4. The delta method *)

Theorem delta_method `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
  (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
  (T : nat -> X -> R) `{forall n, IsMeasurableMap (T n)}
  (theta : R) (r : nat -> R) (hr : forall M, merely {N : nat & forall n, (N <= n)%nat -> M ≤ r n})
  (g : R -> R) `{!IsMeasurableMap g} (d : R) (hd : derivable_pt_lim g theta d)
  (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
  (w : weak_conv (fun n => law P (fun x => r n * (T n x - theta))) Q0)
  : weak_conv (fun n => law P (fun x => r n * (g (T n x) - g theta))) (law Q0 (fun y => d * y)).
Proof.
  refine (weak_conv_of_close P (fun n x => d * (r n * (T n x - theta))) _ _ _
            (delta_remainder P T theta r hr g d hd Q0 w)).
  (* The continuous mapping step, by [expectation_law] on each side:
     [continuous_mapping] itself does not accept [w], whose [Q0] is a law
     on [R] at a universe of its own (pitfalls.md, Universes). *)
  intros k ck c bk.
  assert (ch : forall y, continuity_pt (fun y => d * y) y)
    by (intros y; exact (continuity_pt_scal d _ y (continuity_pt_id y))).
  pose proof (measurable_continuous_R k ck).
  pose proof (measurable_continuous_R (fun y => d * y) ch).
  pose proof (measurable_continuous_R (fun y => k (d * y))
                (fun y => continuity_pt_comp _ k y (ch y) (ck _))).
  rewrite (expectation_law Q0 (fun y => d * y) k).
  refine (transport (fun s => Un_cv s _) (path_forall _ _ (fun n => _))
            (w (fun y => k (d * y)) (fun y => continuity_pt_comp _ k y (ch y) (ck _)) c
               (fun y => bk _))).
  cbn beta. exact (expectation_law P _ (fun y => k (d * y)) @ (expectation_law P _ k)^).
Qed.
