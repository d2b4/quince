(** Cramér's theorem on the real line: the tilted second moment. The
    factors [pick] that put [y - b] at a marked
    index, and the tilted second moment [V = E[e^{λg}(g - b)²] / M(λ)]
    about [b], integrable when every exponential moment is finite,
    through [t² ≤ 4(eᵗ + e⁻ᵗ)]
    (Analysis/ExpBounds' [square_le_exp]). [CramerLower] uses them to compute
    [E[e^{λSₙ}(Sₙ - nb)²]].

    Original, following Poisat, *Introduction to Large Deviations*
    (lecture notes, Université Paris-Dauphine PSL, dated December 19,
    2025), Theorem 1.1 and its proof
    (pp. 3-4), read and rendered.

    Contents:
    1. The tilted second moment and its integrability

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp ExpBounds InfiniteProduct.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation MarkovIntegral.
From Quince.Statistics Require Import CramerUpper.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The tilted second moment and its integrability *)

(** [y - b] at the indices [j] and [k], [1] elsewhere: the factors whose
    product over [i < n] is [(y_j - b)(y_k - b)]. *)
Definition pick (b : R) (j i : nat) (y : R) : R := if dec (i = j) then y - b else 1.

Example pick_here (b y : R) (j : nat) : pick b j j y = y - b.
Proof. unfold pick. destruct (dec (j = j)) as [_ | ne]; [reflexivity | destruct (ne idpath)]. Qed.

Lemma pick_pair_bound `{lem : ExcludedMiddle} `{ua : Univalence} (b y : R) (j k i : nat)
  : Rabs (pick b j i y * pick b k i y) ≤ 1 + (y - b) * (y - b).
Proof.
  pose proof (Rle_0_sqr (y - b)). unfold pick.
  destruct (dec (i = j)), (dec (i = k)).
  - rewrite Rabs_pos_eq; [linarith | exact (Rle_0_sqr _)].
  - rewrite Rabs_mult, Rabs_R1. pose proof (abs_le_one_plus_square (y - b)). linarith.
  - rewrite Rabs_mult, Rabs_R1. pose proof (abs_le_one_plus_square (y - b)). linarith.
  - rewrite Rabs_mult, Rabs_R1. linarith.
Qed.

(** The second moment about [b] under the law tilted by [e^{λ g}]. *)
Definition tilted_spread `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (g : X -> R) (lam b : R) : R
  := expectation P (fun x => exp (lam * g x) * ((g x - b) * (g x - b))) / mgf P g lam.

Section Cramer.

  (** Untilted, [V] is the second moment about [b]. *)
  Example tilted_spread_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (g : X -> R) (b : R)
    : tilted_spread P g 0 b = expectation P (fun x => (g x - b) * (g x - b)).
  Proof.
    unfold tilted_spread. rewrite mgf_zero; [| exact _].
    transitivity (expectation P (fun x => (g x - b) * (g x - b)) / 1).
    - apply (ap (fun t => t / 1)). apply ap. apply path_forall. intros x.
      assert (q : 0 * g x = 0) by cring_paths. rewrite q, exp_0. cring_paths.
    - cfield_paths.
  Qed.

  Lemma integrable_exp_square `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (g : X -> R) `{!IsMeasurableMap g}
    (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * g x))) (lam b : R)
    : IsIntegrable (pmeasure P) (fun x => exp (lam * g x) * ((g x - b) * (g x - b))).
  Proof.
    pose proof (hexp (lam + 1)). pose proof (hexp (lam - 1)).
    pose proof (integrable_scal (pmeasure P) (4 * exp (- b)) (fun x => exp ((lam + 1) * g x))).
    pose proof (integrable_scal (pmeasure P) (4 * exp b) (fun x => exp ((lam - 1) * g x))).
    assert (i : IsIntegrable (pmeasure P)
      (fun x => 4 * exp (- b) * exp ((lam + 1) * g x) + 4 * exp b * exp ((lam - 1) * g x)))
      by exact (integrable_plus _ _ _).
    refine (integrable_dominated _ _
      (fun x => 4 * exp (- b) * exp ((lam + 1) * g x) + 4 * exp b * exp ((lam - 1) * g x)) _).
    intros x. pose proof (exp_pos (lam * g x)) as p0.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ p0) (square_le_exp (g x - b))) as sq.
    assert (e1 : exp (lam * g x) * (4 * (exp (g x - b) + exp (- (g x - b))))
                 = 4 * exp (- b) * exp ((lam + 1) * g x) + 4 * exp b * exp ((lam - 1) * g x)).
    { assert (u : exp (lam * g x) * exp (g x - b) = exp (- b) * exp ((lam + 1) * g x))
        by (rewrite <- !exp_plus; apply ap; cring_paths).
      assert (v : exp (lam * g x) * exp (- (g x - b)) = exp b * exp ((lam - 1) * g x))
        by (rewrite <- !exp_plus; apply ap; cring_paths).
      transitivity (4 * (exp (lam * g x) * exp (g x - b))
                    + 4 * (exp (lam * g x) * exp (- (g x - b)))); [cring_paths |].
      rewrite u, v. cring_paths. }
    rewrite e1 in sq.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ p0) (Rle_0_sqr (g x - b))) as q0.
    assert (z : exp (lam * g x) * 0 = 0) by cring_paths. rewrite z in q0.
    rewrite (Rabs_pos_eq _ q0), Rabs_pos_eq; [exact sq |].
    exact (Rle_trans _ _ _ q0 sq).
  Qed.

End Cramer.
