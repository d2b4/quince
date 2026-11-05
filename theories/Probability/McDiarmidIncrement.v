(** The increment of the Doob martingale for a fixed past and its
    moment generating function, the step of McDiarmid's inequality
    with the sharp constant (Probability/McDiarmidSharp). For an
    independent sequence [f] of variables in a measurable space [Z], a
    point [z0] of [Z], and a measurable [g] that reads only the
    coordinates below [n] and changes by at most [c i > 0] when
    coordinate [i] alone changes, fix the first [k] variables at [y]:
    the increment of the Doob martingale ([DoobProcess],
    [DoobMartingale]) at [k] is then a function of the [k]-th variable
    with mean zero ([doob_at_step]) whose values lie within [c k] of
    each other, so in an interval [[a, a + c k]]
    ([Analysis/BoundedOscillation]'s [oscillation_interval]), and
    Hoeffding's lemma bounds its moment generating function by
    [e^{λ² c_k² / 8}] ([increment_subgaussian]). The freezing lemma
    integrates this over the past ([mgf_step]). The interval for a fixed
    past stands in for van Handel's predictable bounds, conditional
    expectations of an infimum over the [k]-th coordinate.

    Original, following van Handel, Probability in High Dimension (APC
    550 notes, Princeton, version of 2016-12-21), section 3.2,
    Corollary 3.9 and Theorem 3.11 (p. 52).

    Contents:
    1. The increment for a fixed past
    2. The moment generating function

    Layer: Probability.
    Dependencies: DoobProcess, DoobMartingale, Freezing, SubGaussian,
    IndependentComplements, IndependentSelection, Independence,
    MarkovIntegral, LebesgueExpectation, ProbabilityMeasure; Measure
    DominatedConvergence, IntegralLinear, Integrable, MeasurableConst, MeasurableReal, ProductSigma,
    SequenceSigma, SigmaGenerated, MeasurableMap, Borel, SigmaAlgebra;
    Analysis Exp, HoeffdingBound, BoundedOscillation, BoundedDifferences; Numbers Linarith;
    Reals Axioms, Derived, Ring, Order, Inequalities, Abs; Hierarchy
    Operations, Notations, Orders, RangeSum, Projective, Update; HoTT Basics,
    Types, Truncations, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum Projective Update.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp HoeffdingBound BoundedOscillation BoundedDifferences.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel SigmaGenerated SequenceSigma
  ProductSigma MeasurableReal MeasurableConst Integrable IntegralLinear DominatedConvergence.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation MarkovIntegral
  Independence IndependentSelection IndependentComplements Freezing SubGaussian DoobProcess
  DoobMartingale.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.
#[local] Existing Instance measurable_seq.
#[local] Existing Instance issigmaalgebra_seq.

Section Increment.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    {Z : Type} `{IsSigmaAlgebra Z}
    (f : nat -> X -> Z) (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentSeq P f) (z0 : Z)
    (n : nat) (c : nat -> R) (g : (nat -> Z) -> R)
    (mg : IsMeasurableMap g)
    (gn : forall y y', (forall j, (j < n)%nat -> y j = y' j) -> g y = g y')
    (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i)
    (hc : forall k, 0 < c k).

  Local Notation mu := (pmeasure P).
  Local Notation gB := (Rabs (g (fun _ => z0)) + sum_range c n).
  Local Notation D := (doob P f g).
  Local Notation EZ := (expectation P (fun w => g (sample f w))).

  (** * 1. The increment for a fixed past *)

  Section Step.

    Context (k : nat).

    Local Notation next := (doob_next P f g k).

    Local Instance measurable_next : IsMeasurableMap next
      := measurable_doob_next P f hm z0 n c g mg gn gc k.

    Lemma next_bounded (p : (nat -> Z) * Z) : Rabs (next p) ≤ gB.
    Proof. exact (doob_at_bounded P f hm z0 n c g mg gn gc (S k) _). Qed.

    (** [D_{k+1}] from the past and the [k]-th variable. *)
    Lemma next_sample (x : X) : D (S k) x = next (first_terms f z0 k x, f k x).
    Proof.
      unfold doob_next; cbn. apply doob_at_agree. intros j l. unfold sample, update.
      destruct (dec_paths k j) as [e | e]; [destruct e; reflexivity |].
      unfold first_terms. rewrite splice_below; [reflexivity |].
      destruct (equiv_leq_lt_or_eq (leq_pred' l)) as [l' | l']; [exact l' | destruct (e l'^)].
    Qed.

    Local Instance measurable_next_at (y : nat -> Z) : IsMeasurableMap (fun w => next (y, f k w))
      := measurable_compose (fun w => (y, f k w)) next
           (IsMeasurableMap0 := measurable_pair (fun _ : X => y) (f k)
                                  (IsMeasurableMap0 := measurable_const_map y)
                                  (IsMeasurableMap1 := hm k)).

    Local Instance integrable_next_at (y : nat -> Z) : IsIntegrable mu (fun w => next (y, f k w))
      := integrable_bounded P _ gB (fun w => next_bounded _).

    (** The increment at [k] for the past [y], as a function of the
        [k]-th variable. *)
    Definition increment_at (y : nat -> Z) (w : X) : R := next (y, f k w) - doob_at P f g k y.

    Example increment_at_def (y : nat -> Z) (w : X)
      : increment_at y w = doob_at P f g (S k) (update y k (f k w)) - doob_at P f g k y
      := idpath.

    Local Instance measurable_increment_at (y : nat -> Z) : IsMeasurableMap (increment_at y).
    Proof. unfold increment_at. exact _. Qed.

    Lemma increment_mean (y : nat -> Z) : expectation P (increment_at y) = 0.
    Proof.
      unfold increment_at.
      rewrite (expectation_plus P (fun w => next (y, f k w)) (fun _ => - doob_at P f g k y)
                 (IsIntegrable1 := integrable_const _ _)).
      rewrite (expectation_const P), (doob_at_step P f hm hi z0 n c g mg gn gc k y).
      unfold expectation. ring_paths.
    Qed.

    Lemma next_close (y : nat -> Z) (u u' : Z) : Rabs (next (y, u) - next (y, u')) ≤ c k.
    Proof.
      unfold doob_next, doob_at; cbn.
      refine (Rle_trans _ _ _ (expectation_dist_le P _ _ (fun _ => c k)
                (IsIntegrable0 := integrable_g_splice P f hm z0 n c g mg gn gc _ (S k))
                (IsIntegrable1 := integrable_g_splice P f hm z0 n c g mg gn gc _ (S k))
                (IsIntegrable2 := integrable_const _ _) _) _).
      - intros w. apply gc. intros j q. unfold splice, update.
        destruct (dec (j < S k)%nat); [| reflexivity].
        destruct (dec_paths k j) as [e | _]; [destruct (q e^) | reflexivity].
      - rewrite (expectation_const P). exact (Rle_refl _).
    Qed.

    Lemma increment_subgaussian (y : nat -> Z)
      : SubGaussian P (increment_at y) (c k * c k / 4).
    Proof.
      assert (hB : forall w, increment_at y w ≤ gB + gB).
      { intros w. unfold increment_at.
        pose proof (Rle_abs (next (y, f k w))). pose proof (next_bounded (y, f k w)).
        pose proof (Rle_abs (- doob_at P f g k y)).
        pose proof (doob_at_bounded P f hm z0 n c g mg gn gc k y).
        rewrite Rabs_Ropp in *. linarith. }
      assert (ho : forall w w', increment_at y w - increment_at y w' ≤ c k).
      { intros w w'. unfold increment_at.
        pose proof (Rle_abs (next (y, f k w) - next (y, f k w'))).
        pose proof (next_close y (f k w) (f k w')). linarith. }
      destruct (oscillation_interval (increment_at y) _ (c k) hB ho) as [a ha].
      assert (lt : a < a + c k) by (pose proof (hc k); linarith).
      pose proof (hoeffding_lemma P (increment_at y) a (a + c k) lt ha (increment_mean y)) as s.
      assert (z : (a + c k - a) * (a + c k - a) / 4 = c k * c k / 4) by ring_paths.
      rewrite z in s. exact s.
    Qed.

    (** * 2. The moment generating function *)

    (** [e^{λ (D_{k+1} - E g)}] from the past and the [k]-th variable. *)
    Definition mgf_phi (lam : R) (p : (nat -> Z) * Z) : R := exp (lam * (next p - EZ)).

    Example mgf_phi_at (lam : R) (y : nat -> Z) (u : Z)
      : mgf_phi lam (y, u) = exp (lam * (doob_at P f g (S k) (update y k u) - EZ)) := idpath.

    Local Instance measurable_mgf_phi (lam : R) : IsMeasurableMap (mgf_phi lam)
      := measurable_exp_scal lam (fun p : (nat -> Z) * Z => next p - EZ).

    Local Instance measurable_mgf_phi_at (lam : R) (y : nat -> Z)
      : IsMeasurableMap (fun w => mgf_phi lam (y, f k w))
      := measurable_exp_scal lam (fun w => next (y, f k w) - EZ).

    Lemma mgf_phi_between (lam : R) (p : (nat -> Z) * Z)
      : (0 ≤ mgf_phi lam p) * (mgf_phi lam p ≤ exp (lam * (- gB - EZ)) + exp (lam * (gB - EZ))).
    Proof.
      pose proof (next_bounded p). pose proof (Rle_abs (next p)). pose proof (Rle_abs (- next p)).
      rewrite Rabs_Ropp in *.
      split; [exact (Rlt_le_incl _ _ (exp_pos _)) |]. unfold mgf_phi. apply exp_between; linarith.
    Qed.

    (** For a fixed past the [k]-th variable multiplies the moment
        generating function by at most [e^{λ² c_k² / 8}]. *)
    Lemma inner_le (lam : R) (y : nat -> Z)
      : integral mu (fun w => mgf_phi lam (y, f k w))
        ≤ exp (lam * lam * (c k * c k / 4) / 2) * exp (lam * (doob_at P f g k y - EZ)).
    Proof.
      assert (e : (fun w => mgf_phi lam (y, f k w))
                  = (fun w => exp (lam * (doob_at P f g k y - EZ)) * exp (lam * increment_at y w))).
      { apply path_forall. intros w. unfold mgf_phi, increment_at. rewrite <- exp_plus. apply ap.
        ring_paths. }
      rewrite e, (integral_scal mu _ (fun w => exp (lam * increment_at y w))).
      rewrite (Rmult_comm (exp (lam * lam * (c k * c k / 4) / 2))).
      apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (exp_pos _)) |].
      exact (snd (increment_subgaussian y lam)).
    Qed.

    (** The freezing lemma takes the nonnegative difference
        [K e^{λ (D_k - E g)} - e^{λ (D_{k+1} - E g)}] to its average over
        the [k]-th variable for each past, which [inner_le] bounds;
        nothing on [X] is measured through [g] beside [freeze], whose
        universes that would pin. *)
    Theorem mgf_step (lam : R)
      : expectation P (fun x => exp (lam * (D (S k) x - EZ)))
        ≤ exp (lam * lam * (c k * c k / 4) / 2) * expectation P (fun x => exp (lam * (D k x - EZ))).
    Proof.
      set (K := exp (lam * lam * (c k * c k / 4) / 2)).
      set (lo := exp (lam * (- gB - EZ)) + exp (lam * (gB - EZ))).
      pose (phi2 := fun p : (nat -> Z) * Z
                      => K * exp (lam * (doob_at P f g k (fst p) - EZ)) - mgf_phi lam p).
      pose proof (measurable_compose (fun p : (nat -> Z) * Z => fst p) (doob_at P f g k)
                    (IsMeasurableMap0 := measurable_fst)
                    (IsMeasurableMap1 := measurable_doob_at P f hm z0 n c g mg gn gc k)) as m0.
      pose proof (measurable_real_scal K _
                    (IsMeasurableMap0 := measurable_exp_scal lam
                                           (fun p : (nat -> Z) * Z => doob_at P f g k (fst p) - EZ)))
        as m1.
      pose proof (measurable_real_plus _ (fun p => - mgf_phi lam p) (IsMeasurableMap0 := m1)) as mphi2.
      pose proof (measurable_exp_scal lam (fun x => D (S k) x - EZ)
                    (IsMeasurableMap0 := measurable_real_plus _ _
                       (IsMeasurableMap0 := measurable_doob P f hm z0 n c g mg gn gc (S k)))) as mA.
      pose proof (measurable_exp_scal lam (fun x => D k x - EZ)
                    (IsMeasurableMap0 := measurable_real_plus _ _
                       (IsMeasurableMap0 := measurable_doob P f hm z0 n c g mg gn gc k))) as mB.
      assert (bA : forall x, (0 ≤ exp (lam * (D (S k) x - EZ))) * (exp (lam * (D (S k) x - EZ)) ≤ lo)).
      { intros x. rewrite next_sample. exact (mgf_phi_between lam _). }
      assert (bB : forall x, (0 ≤ exp (lam * (D k x - EZ))) * (exp (lam * (D k x - EZ)) ≤ lo)).
      { intros x. pose proof (doob_at_bounded P f hm z0 n c g mg gn gc k (sample f x)).
        pose proof (Rle_abs (D k x)). pose proof (Rle_abs (- D k x)). rewrite Rabs_Ropp in *.
        split; [exact (Rlt_le_incl _ _ (exp_pos _)) |]. apply exp_between; unfold doob in *; linarith. }
      pose proof (integrable_between P _ 0 lo bA) as iA.
      pose proof (integrable_between P _ 0 lo bB) as iB.
      assert (e : (fun x => K * exp (lam * (D k x - EZ)) - exp (lam * (D (S k) x - EZ)))
                  = (fun x => phi2 (first_terms f z0 k x, f k x))).
      { apply path_forall. intros x. unfold phi2, mgf_phi; cbn.
        rewrite (doob_past P f z0 g k x), next_sample. reflexivity. }
      assert (iD : IsIntegrable mu
                     (fun x => K * exp (lam * (D k x - EZ)) - exp (lam * (D (S k) x - EZ))))
        by exact _.
      pose proof (transport (fun h => IsIntegrable mu h) e iD) as i.
      assert (nn : 0 ≤ expectation P (fun x => phi2 (first_terms f z0 k x, f k x))).
      { unfold expectation.
        rewrite (freeze P f hm hi (fun _ => true) k k (leaves_out_ge _ k k (leq_refl k))
                   (first_terms f z0 k) (measurable_past f z0 k) phi2 mphi2 i).
        refine (expectation_nonneg P _ _). intros x. unfold phi2; cbn.
        set (y := first_terms f z0 k x).
        rewrite (integral_minus mu (fun w => K * exp (lam * (doob_at P f g k y - EZ)))
                   (fun w => mgf_phi lam (y, f k w))
                   (IsIntegrable0 := integrable_const _ _)
                   (IsIntegrable1 := integrable_between P _ 0 lo (fun w => mgf_phi_between lam _))).
        pose proof (expectation_const P (K * exp (lam * (doob_at P f g k y - EZ)))) as q.
        unfold expectation in q. rewrite q.
        pose proof (inner_le lam y). linarith. }
      rewrite <- e in nn.
      rewrite (expectation_plus P (fun x => K * exp (lam * (D k x - EZ)))
                 (fun x => - exp (lam * (D (S k) x - EZ)))) in nn.
      rewrite (expectation_scal P K _), (expectation_opp P _) in nn. linarith.
    Qed.

  End Step.

End Increment.
