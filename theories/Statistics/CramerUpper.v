(** Cramér's theorem on the real line, the upper bound. For an
    independent sequence [f] of real variables with one law and every
    exponential moment [M(λ) = E e^{λ f 0}] finite, the sum
    [Sₙ = Σ_{k < n} f k] has [E e^{λ Sₙ} = M(λ)ⁿ], written
    [e^{n ln M(λ)}], so Chernoff's bound gives
    [P (Sₙ ≥ n a) ≤ e^{-n (a λ - ln M(λ))}] for every [λ ≥ 0]
    ([cramer_upper]). Jensen's inequality through the tangent line of
    [exp], [e^{λ E f 0} ≤ M(λ)], makes every [λ < 0] useless when
    [E f 0 ≤ a], so the bound holds at the least upper bound [I(a)] of
    the whole rate set [{a λ - ln M(λ)}]:
    [P (Sₙ ≥ n a) ≤ e^{-n I(a)}] ([cramer_upper_rate]). The statements
    avoid the logarithm of a probability; the lower bound, through the
    tilted law, is the map row's second part.

    Original, following Poisat, *Introduction to Large Deviations*
    (lecture notes, Université Paris-Dauphine PSL, dated December 19,
    2025), Theorem 1.1 and the upper bound of
    its proof (pp. 3-4), read and rendered. Poisat's [I(a)] lies in
    [[0, ∞]]; here it is a real least upper bound, so an unbounded rate
    set is left out (map row Large deviations (b3)).

    Contents:
    1. The moment generating function and the rate set
    2. Integrability and Jensen's bound
    3. The upper bound for one [λ] and at the rate

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln InfiniteProduct.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  FiniteMeasure MeasureMonotone.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable LebesgueExpectation
  Independence MarkovIntegral SubGaussian IndependentBlock.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The moment generating function and the rate set *)

(** [M(λ) = E e^{λ f}]. *)
Definition mgf `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (f : X -> R) (lam : R) : R
  := expectation P (fun x => exp (lam * f x)).

(** The points [a λ - ln M(λ)]; Cramér's rate [I(a)] is their least
    upper bound. *)
Definition rate_set `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (f : X -> R) (a : R) : R -> HProp
  := fun s => merely {lam : R & s = a * lam - ln (mgf P f lam)}.

Section Cramer.

  Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R).

  (** At [λ = 0] the moment generating function is [1], so [0] is a
      point of every rate set. *)
  Example mgf_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (g : X -> R) : mgf P g 0 = 1.
  Proof.
    unfold mgf. transitivity (expectation P (fun _ : X => 1)).
    - apply ap. apply path_forall. intros x.
      assert (q : 0 * g x = 0) by cring_paths. rewrite q. exact exp_0.
    - exact (expectation_const P 1).
  Qed.

  Example rate_set_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (g : X -> R) (a : R) : rate_set P g a 0.
  Proof.
    apply tr. exists 0. rewrite mgf_zero, ln_1. cring_paths.
  Qed.

  (** * 2. Integrability and Jensen's bound *)

  (** [|g| ≤ e^g + e^{-g}]. *)
  Lemma integrable_of_exp `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (g : X -> R) `{!IsMeasurableMap g}
    (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * g x)))
    : IsIntegrable (pmeasure P) g.
  Proof.
    pose proof (hexp 1). pose proof (hexp (-1)).
    assert (i : IsIntegrable (pmeasure P) (fun x => exp (1 * g x) + exp ((-1) * g x)))
      by exact (integrable_plus _ _ _).
    refine (integrable_dominated _ g (fun x => exp (1 * g x) + exp ((-1) * g x)) _).
    intros x. pose proof (exp_pos (1 * g x)). pose proof (exp_pos ((-1) * g x)).
    assert (e : Rabs (exp (1 * g x) + exp ((-1) * g x)) = exp (1 * g x) + exp ((-1) * g x))
      by (apply Rabs_pos_eq; linarith).
    assert (q1 : 1 * g x = g x) by cring_paths. assert (q2 : (-1) * g x = - g x) by cring_paths.
    rewrite e, q1, q2. exact (abs_le_exp_plus_exp_neg (g x)).
  Qed.

  Lemma mgf_ge_exp_mean `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (g : X -> R) `{!IsMeasurableMap g}
    (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * g x))) (lam : R)
    : exp (lam * expectation P g) ≤ mgf P g lam.
  Proof.
    pose proof (integrable_of_exp g hexp) as ig.
    pose (c := lam * expectation P g).
    pose (u := fun x => exp c * (1 - c) + exp c * lam * g x).
    assert (iu : IsIntegrable (pmeasure P) u).
    { unfold u. pose proof (integrable_scal (pmeasure P) (exp c * lam) g). exact _. }
    assert (eu : expectation P u = exp c).
    { unfold u. rewrite (expectation_plus P (fun _ => exp c * (1 - c)) (fun x => exp c * lam * g x)).
      rewrite (expectation_const P), (expectation_scal P); [| exact _]. unfold c. cring_paths. }
    rewrite <- eu. unfold mgf. refine (expectation_mono P _ _ _). intros x.
    pose proof (exp_tangent c (lam * g x)) as t. unfold u. refine (Rle_trans _ _ _ _ t).
    assert (q : exp c * (1 - c) + exp c * lam * g x = exp c * (1 + (lam * g x - c))) by cring_paths.
    rewrite q. exact (Rle_refl _).
  Qed.

  Lemma mgf_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (g : X -> R) `{!IsMeasurableMap g}
    (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * g x))) (lam : R)
    : 0 < mgf P g lam.
  Proof.
    exact (Rlt_le_trans _ _ _ (exp_pos _) (mgf_ge_exp_mean g hexp lam)).
  Qed.

  (** * 3. The upper bound for one [λ] and at the rate *)

  Section Sequence.

    Context (f : nat -> X -> R) (hlaw : forall k, law P (f k) = law P (f 0%nat)).

    Lemma exp_sum_moment `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
        (hi : IndependentRVSeq P f)
        (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * f 0%nat x)))
        (n : nat) (lam : R)
      : IsIntegrable (pmeasure P) (fun x => exp (lam * sum_range (fun k => f k x) n))
        * (expectation P (fun x => exp (lam * sum_range (fun k => f k x) n))
           = exp (INR n * ln (mgf P (f 0%nat) lam))).
    Proof.
      pose (h := fun (_ : nat) (y : R) => exp (lam * y)).
      assert (hh : forall k, IsMeasurableMap (h k))
        by (intros k; exact (measurable_exp_scal lam (fun y : R => y))).
      assert (hint : forall k, IsIntegrable (pmeasure P) (fun x => h k (f k x))).
      { intros k. refine (@integrable_of_law _ _ _ _ _ P _ (f k) _ (h k) _). rewrite hlaw.
        exact (@integrable_law _ _ _ _ _ P _ (f 0%nat) _ (h k) _ (hexp lam)). }
      assert (hk : forall k, expectation P (fun x => h k (f k x)) = mgf P (f 0%nat) lam).
      { intros k.
        rewrite <- (expectation_law P (f k) (h k)), hlaw, (expectation_law P (f 0%nat) (h k)).
        reflexivity. }
      pose proof (expectation_block_prod P f hm hi h hh hint n) as [i e].
      assert (q : block_prod f h n = (fun x => exp (lam * sum_range (fun k => f k x) n))).
      { apply path_forall. intros x. unfold block_prod, h.
        rewrite sum_range_mult_l, exp_sum_range. reflexivity. }
      rewrite q in i, e. refine (i, _). rewrite e.
      assert (q2 : (fun k => expectation P (fun x => h k (f k x)))
                   = (fun _ => exp (ln (mgf P (f 0%nat) lam)))).
      { apply path_forall. intros k. rewrite hk, exp_ln; [reflexivity |].
        exact (mgf_pos _ hexp lam). }
      rewrite q2, <- exp_sum_range, sum_range_const, INR_of_nat. reflexivity.
    Qed.

    Lemma mgf_sum `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
        (hi : IndependentRVSeq P f)
        (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * f 0%nat x)))
        (n : nat) (lam : R)
      : expectation P (fun x => exp (lam * sum_range (fun k => f k x) n))
        = exp (INR n * ln (mgf P (f 0%nat) lam)).
    Proof.
      exact (snd (exp_sum_moment hm hi hexp n lam)).
    Qed.

    Theorem cramer_upper `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
        (hi : IndependentRVSeq P f)
        (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * f 0%nat x)))
        (a lam : R) (hl : 0 ≤ lam) (n : nat)
      : P (ge_event (fun x => sum_range (fun k => f k x) n) (INR n * a))
        ≤ exp (- (INR n * (a * lam - ln (mgf P (f 0%nat) lam)))).
    Proof.
      pose (S := fun x => sum_range (fun k => f k x) n).
      assert (mS : IsMeasurableMap S) by exact (measurable_sum_range f hm n).
      destruct (exp_sum_moment hm hi hexp n lam) as [i e].
      pose proof (@chernoff _ _ _ _ _ P _ S mS lam (INR n * a) hl i) as c.
      change (fun x => exp (lam * S x))
        with (fun x => exp (lam * sum_range (fun k => f k x) n)) in c.
      rewrite e in c.
      assert (q : P (ge_event S (INR n * a))
                  = exp (- (lam * (INR n * a)))
                    * (exp (lam * (INR n * a)) * P (ge_event S (INR n * a)))).
      { transitivity ((exp (- (lam * (INR n * a))) * exp (lam * (INR n * a)))
                      * P (ge_event S (INR n * a))); [| cring_paths].
        rewrite <- exp_plus.
        assert (z : - (lam * (INR n * a)) + lam * (INR n * a) = 0) by cring_paths.
        rewrite z, exp_0. cring_paths. }
      rewrite q.
      refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos _)) c) _).
      rewrite <- exp_plus. apply exp_le.
      assert (z : - (lam * (INR n * a)) + INR n * ln (mgf P (f 0%nat) lam)
                  = - (INR n * (a * lam - ln (mgf P (f 0%nat) lam)))) by cring_paths.
      rewrite z. exact (Rle_refl _).
    Qed.

    Theorem cramer_upper_rate `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
        (hi : IndependentRVSeq P f)
        (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * f 0%nat x)))
        (a I : R) (hI : is_lub (rate_set P (f 0%nat) a) I)
      (ha : expectation P (f 0%nat) ≤ a) (n : nat)
      : P (ge_event (fun x => sum_range (fun k => f k x) n) (INR n * a)) ≤ exp (- (INR n * I)).
    Proof.
      pose (S := fun x => sum_range (fun k => f k x) n).
      assert (mS : IsMeasurableMap S) by exact (measurable_sum_range f hm n).
      pose (E := ge_event S (INR n * a)).
      assert (mE : is_measurable E) by exact (measurable_ge_event S _).
      assert (p1 : P E ≤ 1) by (rewrite <- probability_top; exact (measure_le_top P E mE)).
      assert (p0 : 0 ≤ P E) by exact (measure_nonneg E mE).
      assert (hn : 0 ≤ INR n) by exact (INR_nonneg n).
      (* Each point of the rate set bounds the tail: by [cramer_upper] for
         [λ ≥ 0], and for [λ < 0] because the point is then at most [0]. *)
      assert (hs : forall s, rate_set P (f 0%nat) a s -> P E ≤ exp (- (INR n * s))).
      { intros s hs. strip_truncations. destruct hs as [lam q]. rewrite q.
        destruct (Rle_lt_dec 0 lam) as [hl | hl].
        - exact (cramer_upper hm hi hexp a lam hl n).
        - refine (Rle_trans _ _ _ p1 _). rewrite <- exp_0. apply exp_le.
          pose proof (mgf_ge_exp_mean (f 0%nat) hexp lam) as j.
          pose proof (ln_le _ _ (exp_pos _) j) as j'. rewrite ln_exp in j'.
          assert (k : lam * a ≤ lam * expectation P (f 0%nat)).
          { pose proof (Rmult_le_compat_l (- lam) _ _ ltac:(linarith) ha). linarith. }
          assert (k2 : a * lam - ln (mgf P (f 0%nat) lam) ≤ 0) by linarith.
          pose proof (Rmult_le_compat_l (INR n) _ _ hn k2). linarith. }
      change (P E ≤ exp (- (INR n * I))).
      destruct (Rle_lt_dec (P E) 0) as [z | pp].
      { exact (Rle_trans _ _ _ z (Rlt_le_incl _ _ (exp_pos _))). }
      destruct (Rle_lt_dec (INR n) 0) as [z | np].
      { assert (e0 : INR n = 0) by exact (Rle_antisym _ _ z hn). rewrite e0.
        assert (e1 : - (0 * I) = 0) by cring_paths. rewrite e1, exp_0. exact p1. }
      (* Otherwise [-ln P(E) / n] bounds the rate set, so it bounds [I]. *)
      pose (b := - ln (P E) * / INR n).
      assert (ub : forall s, rate_set P (f 0%nat) a s -> s ≤ b).
      { intros s h. pose proof (ln_le _ _ pp (hs s h)) as l. rewrite ln_exp in l.
        assert (l2 : INR n * s ≤ - ln (P E)) by linarith.
        pose proof (Rmult_le_compat_l (/ INR n) _ _ (Rlt_le_incl _ _ (Rinv_pos _ np)) l2) as l3.
        assert (e : / INR n * (INR n * s) = s) by (cfield_paths; exact (Rlt_neq _ np)).
        rewrite e in l3. unfold b.
        assert (e2 : - ln (P E) * / INR n = / INR n * - ln (P E)) by cring_paths.
        rewrite e2. exact l3. }
      pose proof (Rmult_le_compat_l (INR n) _ _ hn (snd hI b ub)) as l.
      assert (e : INR n * b = - ln (P E)) by (unfold b; cfield_paths; exact (Rlt_neq _ np)).
      rewrite e in l. refine (Rle_trans _ (exp (ln (P E))) _ _ _).
      - rewrite (exp_ln (P E) pp). exact (Rle_refl _).
      - apply exp_le. linarith.
    Qed.

  End Sequence.

End Cramer.
