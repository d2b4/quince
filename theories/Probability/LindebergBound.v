(** Stein's bound for one row of the Lindeberg central limit theorem.
    Let [X 0, ..., X (n-1)] be independent with [E Xᵢ = 0] and
    [Σ E Xᵢ² = 1], and [W = X 0 + ... + X (n-1)]. For [ε > 0] write
    [L (ε) = Σ E [Xᵢ² 1[|Xᵢ| > ε]]] ([lindeberg_sum]). For a bounded [h]
    with a derivative bounded by [H₁] and [c] its normal expectation,
    [|E h (W) - c| ≤ B₂ (3 ε / 2 + L (ε) / ε) + 2 B₁ L (ε)], where
    [B₁ = 3 (H + |c|)] and [B₂ = 3 (2 (H + |c|) + H₁)] bound the first
    two derivatives of the Stein solution ([row_bound]).

    SteinRow's row step, with the Taylor remainder [r] of [g] at [Wᵢ]
    split at [ε]: [|Xᵢ r| ≤ |g''| ε Xᵢ² / 2] where
    [|Xᵢ| ≤ ε], and [|Xᵢ r| ≤ 2 |g'| Xᵢ²] where [|Xᵢ| > ε]
    ([taylor_remainder_split]); and [E |Xᵢ| ≤ ε + E [Xᵢ² 1[|Xᵢ| > ε]] / ε]
    ([abs_le_tail]) replaces the third moment.

    Original. The condition is (3.34) of Ross, Fundamentals of Stein's
    method, Probability Surveys 8 (2011), arXiv 1109.1880v1, section
    3.5.2 (page 30), stated there for triangular arrays with
    [Var Wₙ = 1]; Ross proves the theorem by zero-biasing, which is not
    followed here.

    Contents:
    1. The tail of one term
    2. One term
    3. The row
    4. Examples

    Layer: Probability.
    Dependencies: SteinRow, SteinTransfer, SteinSolution, IndependentLeaveOut,
    IndependentProduct, Independence, LebesgueExpectation,
    ProbabilityMeasure, VarianceSum, Density, NormalDensity; Measure
    MeasurableReal, MeasurableMap, Integrable, IntegrableSets,
    IndicatorReal, Borel, SigmaAlgebra; Analysis Continuity,
    Derivatives, DerivativeBound, AbsoluteSeries; Reals Axioms, Derived, Ring,
    Order, Inequalities, Abs, AbsTriangle; Numbers Linarith; Hierarchy
    Operations, Notations, Orders, RangeSum; HoTT Basics,
    Types, Truncations, ExcludedMiddle, Spaces.Nat.Core, Projective.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core Projective.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  IntegrableSets IndicatorReal.
From Quince.Analysis Require Import Continuity Derivatives DerivativeBound AbsoluteSeries.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  IndependentProduct VarianceSum IndependentLeaveOut Density NormalDensity SteinSolution
  SteinRow SteinTransfer.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The tail of one term *)

(** The event [|f| > ε]. *)
Definition abs_exceeds {X : Type} (f : X -> R) (eps : R) : X -> HProp
  := fun x => Build_HProp (eps < Rabs (f x)).

Section Row.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}.

  (** [Σ E [Xᵢ² 1[|Xᵢ| > ε]]]. *)
  Definition lindeberg_sum (f : nat -> X -> R) (n : nat) (eps : R) : R
    := sum_range (fun k => expectation P (fun x => f k x * f k x * rind (abs_exceeds (f k) eps) x)) n.

  (** [|y| ≤ ε + y² 1[|y| > ε] / ε]. *)
  Lemma abs_le_tail (f : X -> R) (eps : R) (he : 0 < eps) (x : X)
    : Rabs (f x) ≤ eps + / eps * (f x * f x * rind (abs_exceeds f eps) x).
  Proof.
    assert (sq : f x * f x = Rabs (f x) * Rabs (f x))
      by (rewrite <- Rabs_mult; symmetry; exact (Rabs_pos_eq _ (Rle_0_sqr _))).
    pose proof (Rinv_pos _ he) as ie.
    destruct (Rle_lt_dec (Rabs (f x)) eps) as [a | a].
    - pose proof (Rmult_le_pos _ _ (Rle_0_sqr (f x)) (rind_nonneg (abs_exceeds f eps) x)) as p.
      pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ ie) p). linarith.
    - rewrite (rind_in _ x a), sq.
      assert (d : 0 ≤ Rabs (f x) - eps) by linarith.
      pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rabs_pos (f x)) d) (Rlt_le_incl _ _ ie)) as p.
      assert (e : / eps * (Rabs (f x) * Rabs (f x) * 1)
                  = Rabs (f x) + Rabs (f x) * (Rabs (f x) - eps) * / eps)
        by (field_paths; apply Rlt_Req_neq'; exact he).
      rewrite e. linarith.
  Qed.

  (** The remainder of Taylor's bound, split at [ε]. *)
  Lemma taylor_remainder_split (g g1 g2 : R -> R) (B1 B2 : R)
    (hd0 : forall w, derivable_pt_lim g w (g1 w)) (hd1 : forall w, derivable_pt_lim g1 w (g2 w))
    (b1 : forall w, Rabs (g1 w) ≤ B1) (b2 : forall w, Rabs (g2 w) ≤ B2)
    (eps : R) (he : 0 < eps) (w t I : R) (hI : eps < Rabs t -> I = 1) (hI0 : 0 ≤ I)
    : Rabs (t * (g (w + t) - g w - g1 w * t)) ≤ B2 * eps / 2 * (t * t) + 2 * B1 * (t * t * I).
  Proof.
    assert (B1p : 0 ≤ B1) by exact (Rle_trans _ _ _ (Rabs_pos _) (b1 0)).
    assert (B2p : 0 ≤ B2) by exact (Rle_trans _ _ _ (Rabs_pos _) (b2 0)).
    assert (sq : t * t = Rabs t * Rabs t)
      by (rewrite <- Rabs_mult; symmetry; exact (Rabs_pos_eq _ (Rle_0_sqr _))).
    pose proof (taylor1_bound g g1 g2 B2 hd0 hd1 b2 w t) as tb.
    rewrite Rabs_mult.
    pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ Rlt_0_2) B1p)
                                    (Rle_0_sqr t)) hI0) as p0.
    assert (e0 : 2 * B1 * (t * t * I) = 2 * B1 * (t * t) * I) by ring_paths.
    destruct (Rle_lt_dec (Rabs t) eps) as [a | a].
    - pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos t) tb) as c1.
      assert (q : 0 ≤ B2 * (t * t) / 2)
        by (apply Rmult_le_pos; [exact (Rmult_le_pos _ _ B2p (Rle_0_sqr t))
                                | exact (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2))]).
      pose proof (Rmult_le_compat_r _ _ _ q a) as c2.
      assert (e : eps * (B2 * (t * t) / 2) = B2 * eps / 2 * (t * t)) by ring_paths.
      rewrite e in c2. rewrite e0. linarith.
    - rewrite (hI a).
      pose proof (abs_increment_le g g1 B1 hd0 b1 w (w + t)) as ai.
      assert (e1 : w + t - w = t) by ring_paths. rewrite e1 in ai.
      pose proof (Rabs_triang (g (w + t) - g w) (- (g1 w * t))) as tr.
      rewrite Rabs_Ropp, Rabs_mult in tr.
      pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos t) (b1 w)) as c3.
      assert (e4 : 2 * B1 * Rabs t = B1 * Rabs t + B1 * Rabs t) by ring_paths.
      assert (r : Rabs (g (w + t) - g w - g1 w * t) ≤ 2 * B1 * Rabs t) by (rewrite e4; linarith).
      pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos t) r) as c4.
      assert (e3 : Rabs t * (2 * B1 * Rabs t) = 2 * B1 * (t * t * 1)) by (rewrite sq; ring_paths).
      rewrite e3 in c4.
      assert (q : 0 ≤ B2 * eps / 2 * (t * t))
        by (apply Rmult_le_pos; [apply Rmult_le_pos; [exact (Rmult_le_pos _ _ B2p (Rlt_le_incl _ _ he))
                                                     | exact (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2))]
                                | exact (Rle_0_sqr t)]).
      linarith.
  Qed.

  (** * 2. One term *)

  Section Step.

    Context (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentRVSeq P f)
      (hint1 : forall k, IsIntegrable (pmeasure P) (f k))
      (hint2 : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x))
      (hmean : forall k, expectation P (f k) = 0)
      (g g1 g2 : R -> R) (B0 B1 B2 : R)
      (hd0 : forall w, derivable_pt_lim g w (g1 w)) (hd1 : forall w, derivable_pt_lim g1 w (g2 w))
      (b0 : forall w, Rabs (g w) ≤ B0) (b1 : forall w, Rabs (g1 w) ≤ B1)
      (b2 : forall w, Rabs (g2 w) ≤ B2) (n : nat) (eps : R) (he : 0 < eps).

    Lemma row_term_bound (i : nat) (lt : (i < n)%nat)
      (hv1 : expectation P (fun x => f i x * f i x) ≤ 1)
      : Rabs (expectation P (fun x => f i x * g (row_sum f n x))
              - expectation P (fun x => f i x * f i x) * expectation P (fun x => g1 (row_sum f n x)))
        ≤ B2 * eps / 2 * expectation P (fun x => f i x * f i x)
          + 2 * B1 * expectation P (fun x => f i x * f i x * rind (abs_exceeds (f i) eps) x)
          + B2 * (eps * expectation P (fun x => f i x * f i x)
                  + / eps * expectation P (fun x => f i x * f i x * rind (abs_exceeds (f i) eps) x)).
    Proof.
      assert (B2p : 0 ≤ B2) by exact (Rle_trans _ _ _ (Rabs_pos _) (b2 0)).
      pose proof (hint1 i). pose proof (hint2 i).
      assert (mT : is_measurable (abs_exceeds (f i) eps))
        by exact (measurable_real_gt (fun x => Rabs (f i x)) eps).
      pose proof (integrable_mult_rind (pmeasure P) (fun x => f i x * f i x) _ mT) as iT.
      pose proof (integrable_scal (pmeasure P) (B2 * eps / 2) (fun x => f i x * f i x)) as iD1.
      pose proof (integrable_scal (pmeasure P) (2 * B1) _ (IsIntegrable0 := iT)) as iD2.
      pose proof (integrable_plus (pmeasure P) _ _ (IsIntegrable0 := iD1) (IsIntegrable1 := iD2)).
      (* Taylor's bound for [g] at [Wᵢ] with step [Xᵢ], split at [ε]. *)
      pose proof (stein_row_term P f hm hi hint1 hint2 hmean g g1 g2 B0 B1 B2 hd0 hd1 b0 b1 b2 n
                    i lt (fun x => B2 * eps / 2 * (f i x * f i x)
                                   + 2 * B1 * (f i x * f i x * rind (abs_exceeds (f i) eps) x))
                    (fun w x => taylor_remainder_split g g1 g2 B1 B2 hd0 hd1 b1 b2 eps he _ _ _
                                  (fun a => rind_in _ x a) (rind_nonneg _ x))) as t.
      rewrite (expectation_plus P _ _ (IsIntegrable0 := iD1) (IsIntegrable1 := iD2)),
        (expectation_scal P (B2 * eps / 2) _), (expectation_scal P (2 * B1) _) in t.
      set (v := expectation P (fun x => f i x * f i x)) in *.
      set (L := expectation P (fun x => f i x * f i x * rind (abs_exceeds (f i) eps) x)) in *.
      assert (Lp : 0 ≤ L)
        by exact (expectation_nonneg P _ (fun x => Rmult_le_pos _ _ (Rle_0_sqr _) (rind_nonneg _ x))).
      assert (vp : 0 ≤ v) by exact (expectation_nonneg P _ (fun x => Rle_0_sqr _)).
      (* [E |Xᵢ| ≤ ε + Lᵢ / ε]. *)
      pose proof (integrable_abs (pmeasure P) (f i)).
      pose proof (integrable_scal (pmeasure P) (/ eps) _ (IsIntegrable0 := iT)) as iTs.
      assert (ea : expectation P (fun x => Rabs (f i x)) ≤ eps + / eps * L).
      { refine (Rle_trans _ _ _ (expectation_mono P _ _ (abs_le_tail (f i) eps he)) _).
        rewrite (expectation_plus P (fun _ => eps) _), expectation_const, expectation_scal.
        1: apply Rle_refl. all: exact _. }
      (* [v B₂ E |Xᵢ| ≤ B₂ (ε v + Lᵢ / ε)], as [v ≤ 1]. *)
      pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ vp B2p) ea) as c1.
      pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rmult_le_pos _ _ B2p
                                                        (Rlt_le_incl _ _ (Rinv_pos _ he))) Lp)
                    (ltac:(linarith) : 0 ≤ 1 - v)) as q.
      assert (e1 : B2 * (eps * v + / eps * L) - v * B2 * (eps + / eps * L)
                   = B2 * / eps * L * (1 - v)) by ring_paths.
      assert (e2 : v * (B2 * expectation P (fun x => Rabs (f i x)))
                   = v * B2 * expectation P (fun x => Rabs (f i x))) by ring_paths.
      rewrite e2 in t. linarith.
    Qed.

    (** * 3. The row *)

    Theorem row_step (hvar : sum_range (fun k => expectation P (fun x => f k x * f k x)) n = 1)
      : Rabs (expectation P (fun x => g1 (row_sum f n x))
              - expectation P (fun x => row_sum f n x * g (row_sum f n x)))
        ≤ B2 * (3 * eps / 2 + / eps * lindeberg_sum f n eps) + 2 * B1 * lindeberg_sum f n eps.
    Proof.
      set (V := fun k => expectation P (fun x => f k x * f k x)) in *.
      (* Each variance is at most their sum [1]. *)
      assert (vle : forall k, (k < n)%nat -> V k ≤ 1).
      { intros k lk. rewrite <- hvar, (leave_out_split V n k lk).
        assert (nn : 0 ≤ sum_range (fun j => if all_but k j then V j else 0) n).
        { apply sum_range_nonneg. intros j _. destruct (all_but k j);
            [exact (expectation_nonneg P _ (fun x => Rle_0_sqr _)) | apply Rle_refl]. }
        linarith. }
      set (T := fun k => expectation P (fun x => f k x * f k x * rind (abs_exceeds (f k) eps) x)).
      change (lindeberg_sum f n eps) with (sum_range T n).
      set (al := B2 * eps / 2 + B2 * eps). set (be := 2 * B1 + B2 * / eps).
      assert (er : forall p q, B2 * eps / 2 * p + 2 * B1 * q + B2 * (eps * p + / eps * q)
                               = al * p + be * q) by (intros p q; unfold al, be; ring_paths).
      pose proof (stein_row_sum P f hm hint1 g g1 B0 hd0 b0 n (fun k => al * V k + be * T k)
                    (fun k lk => transport (fun r => _ ≤ r) (er _ _) (row_term_bound k lk (vle k lk))))
        as t.
      fold V in t. rewrite hvar in t.
      unfold sum_range in t. rewrite fold_range_op in t.
      fold (sum_range (fun k => al * V k) n) (sum_range (fun k => be * T k) n) in t.
      rewrite <- !sum_range_mult_l, hvar in t.
      assert (e1 : 1 * expectation P (fun x => g1 (row_sum f n x))
                   = expectation P (fun x => g1 (row_sum f n x))) by ring_paths.
      rewrite e1 in t.
      assert (e2 : B2 * (3 * eps / 2 + / eps * sum_range T n) + 2 * B1 * sum_range T n
                   = al * 1 + be * sum_range T n)
        by (unfold al, be; field_paths; constructor; apply Rlt_Req_neq'; [exact he | exact Rlt_0_2]).
      rewrite e2. exact t.
    Qed.

  End Step.

  (** The bound for [E h (W)]. *)
  Theorem row_bound (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
    (hi : IndependentRVSeq P f)
    (hint1 : forall k, IsIntegrable (pmeasure P) (f k))
    (hint2 : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x))
    (hmean : forall k, expectation P (f k) = 0) (n : nat)
    (hvar : sum_range (fun k => expectation P (fun x => f k x * f k x)) n = 1)
    (h h' : R -> R) (hd : forall x, derivable_pt_lim h x (h' x))
    (Hb Hd : R) (hb : forall x, Rabs (h x) ≤ Hb) (hb1 : forall x, Rabs (h' x) ≤ Hd)
    (c : R) (hN : is_expectation (normal_density 0 1 Rlt_0_1) h c) (eps : R) (he : 0 < eps)
    : Rabs (expectation P (fun x => h (row_sum f n x)) - c)
      ≤ 3 * (2 * (Hb + Rabs c) + Hd) * (3 * eps / 2 + / eps * lindeberg_sum f n eps)
        + 2 * (3 * (Hb + Rabs c)) * lindeberg_sum f n eps.
  Proof.
    pose proof (measurable_sum_range f hm n).
    pose proof (integrable_sum_range P f hint1 n).
    exact (stein_transfer P (row_sum f n) h h' hd Hb Hd hb hb1 c hN _
             (fun g g1 g2 d0 d1 b0 b1 b2 => row_step f hm hi hint1 hint2 hmean g g1 g2 _ _ _
                                              d0 d1 b0 b1 b2 n eps he hvar)).
  Qed.

End Row.

(** * 4. Examples *)

(** The zero variable never exceeds a level [ε ≥ 0]. *)
Example rind_exceeds_zero `{ExcludedMiddle} {X : Type} (eps : R) (he : 0 ≤ eps) (x : X)
  : rind (abs_exceeds (fun _ : X => 0) eps) x = 0.
Proof. apply rind_out. intro a. change (eps < Rabs 0) in a. rewrite Rabs_R0 in a.
  exact (Rlt_not_le _ _ a he). Qed.

(** An empty row has no tail. *)
Example lindeberg_sum_nil `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type}
  `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
  (f : nat -> X -> R) (eps : R)
  : lindeberg_sum P f 0 eps = 0
  := idpath.
