(** Cramér's theorem on the real line: the tilted second moment. The
    products and sums over [i < n] whose factors are [1] (or terms [0])
    off one marked index, the factors [pick] that put [y - b] at a marked
    index, and the tilted second moment [V = E[e^{λg}(g - b)²] / M(λ)]
    about [b], integrable when every exponential moment is finite,
    through [t² ≤ 4(eᵗ + e⁻ᵗ)]. [CramerLower] uses them to compute
    [E[e^{λSₙ}(Sₙ - nb)²]].

    Original, following Poisat, *Introduction to Large Deviations*
    (lecture notes, Université Paris-Dauphine PSL, 2025), Theorem 1.1,
    as `docs/hints/22-statistics.md` records it.

    Contents:
    1. Products and sums over [i < n] with one marked index
    2. The tilted second moment and its integrability

    Layer: Statistics.
    Dependencies: Statistics CramerUpper; Probability ProbabilityMeasure,
    LebesgueExpectation, MarkovIntegral; Measure SigmaAlgebra,
    MeasurableMap, Borel, MeasurableReal, Integrable; Analysis Exp,
    InfiniteProduct, ExpPolyDecay; Numbers Linarith; Reals Axioms, Derived, Ring, Order,
    Inequalities, Abs, AbsTriangle; Hierarchy Operations, Notations,
    RangeSum; HoTT Basics, Types, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp InfiniteProduct ExpPolyDecay.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation MarkovIntegral.
From Quince.Statistics Require Import CramerUpper.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Products and sums over [i < n] with one marked index *)

(** [Π_{i<n} (a i c i) = Π_{i<n} a i Π_{i<n} c i]. *)
Lemma prod_range_mult (a c : nat -> R) (n : nat)
  : prod_range (fun i => a i * c i) n = prod_range a n * prod_range c n.
Proof.
  induction n as [|n IH]; [cbn; ring_paths | rewrite !prod_range_S, IH; ring_paths].
Qed.

Lemma prod_range_all_one (a : nat -> R) (n : nat) (h1 : forall i, (i < n)%nat -> a i = 1)
  : prod_range a n = 1.
Proof.
  induction n as [|m IH]; [reflexivity |].
  rewrite prod_range_S, IH, h1; [ring_paths | exact (leq_refl _) |].
  intros i hi. exact (h1 i (lt_succ_r hi)).
Qed.

(** A product whose factors are [1] off [j < n] is its [j]-th factor. *)
Lemma prod_range_pick (y : nat -> R) (j n : nat) (hj : (j < n)%nat)
  : prod_range (fun i => if dec (i = j) then y i else 1) n = y j.
Proof.
  induction n as [|m IH]; [destruct (not_lt_zero_r _ hj) |].
  rewrite prod_range_S. destruct (leq_succ_dichotomy hj) as [e | l].
  - pose proof (path_nat_succ _ _ e) as e'. destruct e'.
    rewrite prod_range_all_one.
    + destruct (dec (j = j)) as [_ | ne]; [ring_paths | destruct (ne idpath)].
    + intros i hi. destruct (dec (i = j)) as [p | _]; [| reflexivity].
      destruct p. destruct (lt_irrefl _ hi).
  - rewrite (IH l). destruct (dec (m = j)) as [p | _]; [| ring_paths].
    destruct p. destruct (lt_irrefl _ l).
Qed.

Lemma prod_range_zero (a : nat -> R) (j n : nat) (hj : (j < n)%nat) (h0 : a j = 0)
  : prod_range a n = 0.
Proof.
  induction n as [|m IH]; [destruct (not_lt_zero_r _ hj) |].
  rewrite prod_range_S. destruct (leq_succ_dichotomy hj) as [e | l].
  - pose proof (path_nat_succ _ _ e) as e'. destruct e'. rewrite h0. ring_paths.
  - rewrite (IH l). ring_paths.
Qed.

Lemma prod_range_off (u v : R) (j n : nat) (hj : (n <= j)%nat)
  : prod_range (fun i => if dec (i = j) then u else v) n = prod_range (fun _ => v) n.
Proof.
  apply fold_range_ext. intros i hi. destruct (dec (i = j)) as [p | _]; [| reflexivity].
  destruct p. destruct (lt_irrefl _ (leq_trans hi hj)).
Qed.

(** Trading the [j]-th factor [u] of a product of [v]s for a [v]. *)
Lemma prod_range_swap (u v : R) (j n : nat) (hj : (j < n)%nat)
  : prod_range (fun i => if dec (i = j) then u else v) n * v = u * prod_range (fun _ => v) n.
Proof.
  induction n as [|m IH]; [destruct (not_lt_zero_r _ hj) |].
  rewrite !prod_range_S. destruct (leq_succ_dichotomy hj) as [e | l].
  - pose proof (path_nat_succ _ _ e) as e'. destruct e'.
    rewrite (prod_range_off u v j j (leq_refl _)).
    destruct (dec (j = j)) as [_ | ne]; [ring_paths | destruct (ne idpath)].
  - destruct (dec (m = j)) as [p | _].
    + destruct p. destruct (lt_irrefl _ l).
    + transitivity ((prod_range (fun i => if dec (i = j) then u else v) m * v) * v);
        [ring_paths |].
      rewrite (IH l). ring_paths.
Qed.

Lemma sum_range_pick (u : R) (j n : nat) (hj : (j < n)%nat)
  : sum_range (fun k => if dec (k = j) then u else 0) n = u.
Proof.
  induction n as [|m IH]; [destruct (not_lt_zero_r _ hj) |].
  change (sum_range (fun k => if dec (k = j) then u else 0) m
          + (if dec (m = j) then u else 0) = u).
  destruct (leq_succ_dichotomy hj) as [e | l].
  - pose proof (path_nat_succ _ _ e) as e'. destruct e'.
    assert (z : sum_range (fun k => if dec (k = j) then u else 0) j = 0).
    { transitivity (sum_range (fun _ => 0) j).
      - apply fold_range_ext. intros i hi. destruct (dec (i = j)) as [p | _]; [| reflexivity].
        destruct p. destruct (lt_irrefl _ hi).
      - rewrite sum_range_const. ring_paths. }
    rewrite z. destruct (dec (j = j)) as [_ | ne]; [ring_paths | destruct (ne idpath)].
  - rewrite (IH l). destruct (dec (m = j)) as [p | _]; [| ring_paths].
    destruct p. destruct (lt_irrefl _ l).
Qed.

(** [t² ≤ 4 (eᵗ + e⁻ᵗ)], from [(y/2)² ≤ e^y] for [y ≥ 0]. *)
(** * 2. The tilted second moment and its integrability *)

Lemma square_le_exp (t : R) : t * t ≤ 4 * (exp t + exp (- t)).
Proof.
  assert (k : forall y, 0 ≤ y -> y * y ≤ 4 * exp y).
  { intros y hy. pose proof (exp_ge_pow y 1 hy) as e. cbn in e.
    assert (q2 : y / (1 + (1 + 0)) * (y / (1 + (1 + 0)) * 1) = / 4 * (y * y)).
    { field_paths. split; apply Rlt_Req_neq'; [apply Rmult_lt_0_compat; exact Rlt_0_2 | exact Rlt_0_2]. }
    rewrite q2 in e. pose proof (Rmult_le_compat_l 4 _ _ ltac:(linarith) e) as e2.
    assert (q3 : 4 * (/ 4 * (y * y)) = y * y).
    { field_paths. apply Rlt_Req_neq'. apply Rmult_lt_0_compat; exact Rlt_0_2. }
    rewrite q3 in e2. exact e2. }
  pose proof (exp_pos t). pose proof (exp_pos (- t)).
  destruct (Rle_lt_dec 0 t) as [ht | ht].
  - pose proof (k t ht). linarith.
  - assert (ht' : 0 ≤ - t) by linarith. pose proof (k (- t) ht') as kk.
    assert (q : - t * - t = t * t) by ring_paths. rewrite q in kk. linarith.
Qed.

(** [y - b] at the indices [j] and [k], [1] elsewhere: the factors whose
    product over [i < n] is [(y_j - b)(y_k - b)]. *)
Definition pick (b : R) (j i : nat) (y : R) : R := if dec (i = j) then y - b else 1.

Example pick_here (b y : R) (j : nat) : pick b j j y = y - b.
Proof. unfold pick. destruct (dec (j = j)) as [_ | ne]; [reflexivity | destruct (ne idpath)]. Qed.

Lemma pick_pair_bound (b y : R) (j k i : nat)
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
Definition tilted_spread `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (g : X -> R) (lam b : R) : R
  := expectation P (fun x => exp (lam * g x) * ((g x - b) * (g x - b))) / mgf P g lam.

Section Cramer.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}.

  (** Untilted, [V] is the second moment about [b]. *)
  Example tilted_spread_zero (g : X -> R) (b : R)
    : tilted_spread P g 0 b = expectation P (fun x => (g x - b) * (g x - b)).
  Proof.
    unfold tilted_spread. rewrite mgf_zero; [| exact _].
    transitivity (expectation P (fun x => (g x - b) * (g x - b)) / 1).
    - apply (ap (fun t => t / 1)). apply ap. apply path_forall. intros x.
      assert (q : 0 * g x = 0) by ring_paths. rewrite q, exp_0. ring_paths.
    - field_paths. exact (Rlt_Req_neq' _ Rlt_0_1).
  Qed.

  Lemma integrable_exp_square (g : X -> R) `{!IsMeasurableMap g}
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
        by (rewrite <- !exp_plus; apply ap; ring_paths).
      assert (v : exp (lam * g x) * exp (- (g x - b)) = exp b * exp ((lam - 1) * g x))
        by (rewrite <- !exp_plus; apply ap; ring_paths).
      transitivity (4 * (exp (lam * g x) * exp (g x - b))
                    + 4 * (exp (lam * g x) * exp (- (g x - b)))); [ring_paths |].
      rewrite u, v. ring_paths. }
    rewrite e1 in sq.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ p0) (Rle_0_sqr (g x - b))) as q0.
    assert (z : exp (lam * g x) * 0 = 0) by ring_paths. rewrite z in q0.
    rewrite (Rabs_pos_eq _ q0), Rabs_pos_eq; [exact sq |].
    exact (Rle_trans _ _ _ q0 sq).
  Qed.

End Cramer.
