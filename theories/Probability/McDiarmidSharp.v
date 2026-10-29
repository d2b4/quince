(** McDiarmid's bounded-differences inequality with the sharp constant.
    For an independent sequence [f] and a measurable [g] that reads only
    the coordinates below [n] and changes by at most [c i > 0] when
    coordinate [i] alone changes,
    [P (g (f ·) - E g (f ·) ≥ t) ≤ e^{-2t² / Σ_{i<n} c_i²}]. Fix the
    first [k] variables at [y]: the increment of the Doob martingale
    ([DoobMartingale]) at [k] is then a function of the [k]-th variable
    with mean zero ([doob_at_step]) whose values lie within [c k] of each
    other, so in an interval [[a, a + c k]] ([oscillation_interval], [a]
    from the least upper bound of its values), and Hoeffding's lemma
    bounds its moment generating function by [e^{λ² c_k² / 8}]. The
    freezing lemma integrates this over the past ([mgf_step]); by
    induction [g (f ·) - E g (f ·)] is sub-Gaussian with proxy
    [Σ c_i² / 4] ([mcdiarmid_subgaussian]), and its tail bound is the
    theorem ([mcdiarmid]). The interval for a fixed past stands in for
    van Handel's predictable bounds, conditional expectations of an
    infimum over the [k]-th coordinate.

    Original, following van Handel, Probability in High Dimension (APC
    550 notes, Princeton, version of 2016-12-21), section 3.2,
    Corollary 3.9 and Theorem 3.11 (p. 52).

    Contents:
    1. An interval for a bounded oscillation
    2. The increment for a fixed past
    3. The moment generating function
    4. McDiarmid's inequality

    Layer: Probability.
    Dependencies: McDiarmid, DoobMartingale, Freezing, SubGaussian,
    IndependentComplements, IndependentSelection, Independence,
    MarkovIntegral, LebesgueExpectation, ProbabilityMeasure; Measure
    DominatedConvergence, IntegralLinear, Integrable, MeasurableReal, ProductSigma,
    SequenceSigma, SigmaGenerated, MeasurableMap, Borel, SigmaAlgebra;
    Analysis Exp, HoeffdingBound; Numbers Linarith; Reals Axioms,
    Derived, Ring, Order, Inequalities, Abs, Completeness; Hierarchy Operations,
    Notations, Orders, RangeSum, Projective; HoTT Basics, Types,
    Truncations, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp HoeffdingBound.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel SigmaGenerated SequenceSigma
  ProductSigma MeasurableReal Integrable IntegralLinear DominatedConvergence.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation MarkovIntegral
  Independence IndependentSelection IndependentComplements Freezing SubGaussian DoobMartingale
  McDiarmid.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.
#[local] Existing Instance measurable_seq.
#[local] Existing Instance issigmaalgebra_seq.

(** * 1. An interval for a bounded oscillation *)

(** A real function bounded above whose values lie within [c] of each
    other takes them in an interval [[a, a + c]]: [a + c] is the least
    upper bound of its values. *)
Lemma oscillation_interval `{ExcludedMiddle} {X : Type} (D : X -> R) (B c : R)
  (hB : forall w, D w ≤ B) (hc : forall w w', D w - D w' ≤ c)
  : {a : R & forall w, (a ≤ D w) * (D w ≤ a + c)}.
Proof.
  destruct (LEM (merely X) _) as [i | ni].
  - pose (E := fun v : R => Build_HProp (merely {w : X & D w = v})).
    assert (bE : bound E).
    { refine (tr (B; _)). intros v e. strip_truncations. destruct e as [w p].
      destruct p. exact (hB w). }
    assert (iE : merely {v : R & E v}).
    { strip_truncations. exact (tr (D i; tr (i; idpath))). }
    destruct (completeness E bE iE) as [s [ub lub]].
    exists (s - c). intros w. split.
    + assert (l : s ≤ D w + c).
      { apply lub. intros v e. strip_truncations. destruct e as [w' p]. destruct p.
        pose proof (hc w' w). linarith. }
      linarith.
    + pose proof (ub (D w) (tr (w; idpath))). linarith.
  - exists 0. intros w. destruct (ni (tr w)).
Qed.

Example oscillation_interval_const `{ExcludedMiddle} (c : R) (hc : 0 ≤ c)
  : {a : R & forall w : Unit, (a ≤ 0) * (0 ≤ a + c)}.
Proof.
  refine (oscillation_interval (fun _ : Unit => 0) 0 c (fun _ => Rle_refl 0) _).
  intros w w'. linarith.
Qed.

Section Sharp.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentRVSeq P f)
    (n : nat) (c : nat -> R) (g : (nat -> R) -> R)
    (mg : IsMeasurableMap g)
    (gn : forall y y', (forall j, (j < n)%nat -> y j = y' j) -> g y = g y')
    (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i)
    (hc : forall k, 0 < c k).

  Local Notation mu := (pmeasure P).
  Local Notation gB := (Rabs (g (fun _ => 0)) + sum_range c n).
  Local Notation Z := (doob P f g).
  Local Notation EZ := (expectation P (fun w => g (sample f w))).

  (** * 2. The increment for a fixed past *)

  Section Step.

    Context (k : nat).

    Local Notation next := (doob_next P f g k).

    Local Instance measurable_next : IsMeasurableMap next
      := measurable_doob_next P f hm n c g mg gn gc k.

    Lemma next_bounded (p : (nat -> R) * R) : Rabs (next p) ≤ gB.
    Proof. exact (doob_at_bounded P f hm n c g mg gn gc (S k) _). Qed.

    (** [Z_{k+1}] from the past and the [k]-th variable. *)
    Lemma next_sample (x : X) : Z (S k) x = next (first_terms f k x, f k x).
    Proof.
      unfold doob_next; cbn. apply doob_at_agree. intros j l. unfold sample, seq_update.
      destruct (dec (j = k)) as [e | e]; [exact (ap (fun i => f i x) e) |].
      unfold first_terms. rewrite splice_below; [reflexivity |].
      destruct (equiv_leq_lt_or_eq (leq_pred' l)) as [l' | l']; [exact l' | destruct (e l')].
    Qed.

    Local Instance measurable_next_at (y : nat -> R) : IsMeasurableMap (fun w => next (y, f k w))
      := measurable_compose (fun w => (y, f k w)) next
           (IsMeasurableMap0 := measurable_pair (fun _ : X => y) (f k)
                                  (IsMeasurableMap0 := measurable_const_map y)
                                  (IsMeasurableMap1 := hm k)).

    Local Instance integrable_next_at (y : nat -> R) : IsIntegrable mu (fun w => next (y, f k w))
      := integrable_bounded P _ gB (fun w => next_bounded _).

    (** The increment at [k] for the past [y], as a function of the
        [k]-th variable. *)
    Definition increment_at (y : nat -> R) (w : X) : R := next (y, f k w) - doob_at P f g k y.

    Example increment_at_def (y : nat -> R) (w : X)
      : increment_at y w = doob_at P f g (S k) (seq_update y k (f k w)) - doob_at P f g k y
      := idpath.

    Local Instance measurable_increment_at (y : nat -> R) : IsMeasurableMap (increment_at y).
    Proof. unfold increment_at. exact _. Qed.

    Lemma increment_mean (y : nat -> R) : expectation P (increment_at y) = 0.
    Proof.
      unfold increment_at.
      rewrite (expectation_plus P (fun w => next (y, f k w)) (fun _ => - doob_at P f g k y)
                 (IsIntegrable1 := integrable_const _ _)).
      rewrite (expectation_const P), (doob_at_step P f hm hi n c g mg gn gc k y).
      unfold expectation. ring_paths.
    Qed.

    Lemma next_close (y : nat -> R) (u u' : R) : Rabs (next (y, u) - next (y, u')) ≤ c k.
    Proof.
      unfold doob_next, doob_at; cbn.
      refine (Rle_trans _ _ _ (expectation_dist_le P _ _ (fun _ => c k)
                (IsIntegrable0 := integrable_g_splice P f hm n c g mg gn gc _ (S k))
                (IsIntegrable1 := integrable_g_splice P f hm n c g mg gn gc _ (S k))
                (IsIntegrable2 := integrable_const _ _) _) _).
      - intros w. apply gc. intros j q. unfold splice, seq_update.
        destruct (dec (j < S k)%nat); [| reflexivity].
        destruct (dec (j = k)) as [e | _]; [destruct (q e) | reflexivity].
      - rewrite (expectation_const P). exact (Rle_refl _).
    Qed.

    Lemma increment_subgaussian (y : nat -> R)
      : SubGaussian P (increment_at y) (c k * c k / 4).
    Proof.
      assert (hB : forall w, increment_at y w ≤ gB + gB).
      { intros w. unfold increment_at.
        pose proof (Rle_abs (next (y, f k w))). pose proof (next_bounded (y, f k w)).
        pose proof (Rle_abs (- doob_at P f g k y)).
        pose proof (doob_at_bounded P f hm n c g mg gn gc k y).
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

    (** * 3. The moment generating function *)

    (** [e^{λ (Z_{k+1} - E g)}] from the past and the [k]-th variable. *)
    Definition mgf_phi (lam : R) (p : (nat -> R) * R) : R := exp (lam * (next p - EZ)).

    Example mgf_phi_at (lam : R) (y : nat -> R) (u : R)
      : mgf_phi lam (y, u) = exp (lam * (doob_at P f g (S k) (seq_update y k u) - EZ)) := idpath.

    Local Instance measurable_mgf_phi (lam : R) : IsMeasurableMap (mgf_phi lam)
      := measurable_exp_scal lam (fun p : (nat -> R) * R => next p - EZ).

    Local Instance measurable_mgf_phi_at (lam : R) (y : nat -> R)
      : IsMeasurableMap (fun w => mgf_phi lam (y, f k w))
      := measurable_exp_scal lam (fun w => next (y, f k w) - EZ).

    Lemma mgf_phi_between (lam : R) (p : (nat -> R) * R)
      : (0 ≤ mgf_phi lam p) * (mgf_phi lam p ≤ exp (lam * (- gB - EZ)) + exp (lam * (gB - EZ))).
    Proof.
      pose proof (next_bounded p). pose proof (Rle_abs (next p)). pose proof (Rle_abs (- next p)).
      rewrite Rabs_Ropp in *.
      split; [exact (Rlt_le_incl _ _ (exp_pos _)) |]. unfold mgf_phi. apply exp_between; linarith.
    Qed.

    (** For a fixed past the [k]-th variable multiplies the moment
        generating function by at most [e^{λ² c_k² / 8}]. *)
    Lemma inner_le (lam : R) (y : nat -> R)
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
        [K e^{λ (Z_k - E g)} - e^{λ (Z_{k+1} - E g)}] to its average over
        the [k]-th variable for each past, which [inner_le] bounds;
        nothing on [X] is measured through [g] beside [freeze], whose
        universes that would pin. *)
    Theorem mgf_step (lam : R)
      : expectation P (fun x => exp (lam * (Z (S k) x - EZ)))
        ≤ exp (lam * lam * (c k * c k / 4) / 2) * expectation P (fun x => exp (lam * (Z k x - EZ))).
    Proof.
      set (K := exp (lam * lam * (c k * c k / 4) / 2)).
      set (lo := exp (lam * (- gB - EZ)) + exp (lam * (gB - EZ))).
      pose (phi2 := fun p : (nat -> R) * R
                      => K * exp (lam * (doob_at P f g k (fst p) - EZ)) - mgf_phi lam p).
      pose proof (measurable_compose (fun p : (nat -> R) * R => fst p) (doob_at P f g k)
                    (IsMeasurableMap0 := measurable_fst)
                    (IsMeasurableMap1 := measurable_doob_at P f hm n c g mg gn gc k)) as m0.
      pose proof (measurable_real_scal K _
                    (IsMeasurableMap0 := measurable_exp_scal lam
                                           (fun p : (nat -> R) * R => doob_at P f g k (fst p) - EZ)))
        as m1.
      pose proof (measurable_real_plus _ (fun p => - mgf_phi lam p) (IsMeasurableMap0 := m1)) as mphi2.
      pose proof (measurable_exp_scal lam (fun x => Z (S k) x - EZ)
                    (IsMeasurableMap0 := measurable_real_plus _ _
                       (IsMeasurableMap0 := measurable_doob P f hm n c g mg gn gc (S k)))) as mA.
      pose proof (measurable_exp_scal lam (fun x => Z k x - EZ)
                    (IsMeasurableMap0 := measurable_real_plus _ _
                       (IsMeasurableMap0 := measurable_doob P f hm n c g mg gn gc k))) as mB.
      assert (bA : forall x, (0 ≤ exp (lam * (Z (S k) x - EZ))) * (exp (lam * (Z (S k) x - EZ)) ≤ lo)).
      { intros x. rewrite next_sample. exact (mgf_phi_between lam _). }
      assert (bB : forall x, (0 ≤ exp (lam * (Z k x - EZ))) * (exp (lam * (Z k x - EZ)) ≤ lo)).
      { intros x. pose proof (doob_at_bounded P f hm n c g mg gn gc k (sample f x)).
        pose proof (Rle_abs (Z k x)). pose proof (Rle_abs (- Z k x)). rewrite Rabs_Ropp in *.
        split; [exact (Rlt_le_incl _ _ (exp_pos _)) |]. apply exp_between; unfold doob in *; linarith. }
      pose proof (integrable_between P _ 0 lo bA) as iA.
      pose proof (integrable_between P _ 0 lo bB) as iB.
      assert (e : (fun x => K * exp (lam * (Z k x - EZ)) - exp (lam * (Z (S k) x - EZ)))
                  = (fun x => phi2 (first_terms f k x, f k x))).
      { apply path_forall. intros x. unfold phi2, mgf_phi; cbn.
        rewrite (doob_past P f g k x), next_sample. reflexivity. }
      assert (iD : IsIntegrable mu
                     (fun x => K * exp (lam * (Z k x - EZ)) - exp (lam * (Z (S k) x - EZ))))
        by exact _.
      pose proof (transport (fun h => IsIntegrable mu h) e iD) as i.
      assert (nn : 0 ≤ expectation P (fun x => phi2 (first_terms f k x, f k x))).
      { unfold expectation.
        rewrite (freeze P f hm hi (fun _ => true) k k (leaves_out_ge _ k k (leq_refl k))
                   (first_terms f k) (measurable_past f k) phi2 mphi2 i).
        refine (expectation_nonneg P _ _). intros x. unfold phi2; cbn.
        set (y := first_terms f k x).
        rewrite (integral_minus mu (fun w => K * exp (lam * (doob_at P f g k y - EZ)))
                   (fun w => mgf_phi lam (y, f k w))
                   (IsIntegrable0 := integrable_const _ _)
                   (IsIntegrable1 := integrable_between P _ 0 lo (fun w => mgf_phi_between lam _))).
        pose proof (expectation_const P (K * exp (lam * (doob_at P f g k y - EZ)))) as q.
        unfold expectation in q. rewrite q.
        pose proof (inner_le lam y). linarith. }
      rewrite <- e in nn.
      rewrite (expectation_plus P (fun x => K * exp (lam * (Z k x - EZ)))
                 (fun x => - exp (lam * (Z (S k) x - EZ)))) in nn.
      rewrite (expectation_scal P K _), (expectation_opp P _) in nn. linarith.
    Qed.

  End Step.

  (** * 4. McDiarmid's inequality *)

  Local Notation width m := (sum_range (fun k => c k * c k) m).

  Theorem mcdiarmid_mgf (lam : R) (m : nat)
    : expectation P (fun x => exp (lam * (Z m x - EZ))) ≤ exp (lam * lam * (width m / 4) / 2).
  Proof.
    induction m as [| m IH].
    - assert (q : (fun x => exp (lam * (Z 0 x - EZ))) = (fun _ : X => 1)).
      { apply path_forall. intros x. rewrite (doob_zero P f g x).
        assert (z : lam * (EZ - EZ) = 0) by ring_paths. rewrite z. exact exp_0. }
      rewrite q, (expectation_const P).
      assert (z : lam * lam * (width 0 / 4) / 2 = 0).
      { change (lam * lam * (0 / 4) / 2 = 0). ring_paths. }
      rewrite z, exp_0. exact (Rle_refl _).
    - refine (Rle_trans _ _ _ (mgf_step m lam) _).
      refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos _)) IH) _).
      rewrite <- exp_plus.
      assert (z : lam * lam * (c m * c m / 4) / 2 + lam * lam * (width m / 4) / 2
                  = lam * lam * (width (S m) / 4) / 2).
      { change (width (S m)) with (width m + c m * c m). ring_paths. }
      rewrite z. exact (Rle_refl _).
  Qed.

  Lemma deviation_end (x : X) : deviation P f g x = Z n x - EZ.
  Proof. unfold deviation. rewrite (doob_end P f n g gn x). reflexivity. Qed.

  Local Instance measurable_deviation : IsMeasurableMap (deviation P f g).
  Proof.
    rewrite (path_forall _ _ deviation_end).
    exact (measurable_real_plus _ _ (IsMeasurableMap0 := measurable_doob P f hm n c g mg gn gc n)).
  Qed.

  Theorem mcdiarmid_subgaussian : SubGaussian P (deviation P f g) (width n / 4).
  Proof.
    intros lam. rewrite (path_forall _ _ deviation_end).
    pose proof (measurable_exp_scal lam (fun x => Z n x - EZ)
                  (IsMeasurableMap0 := measurable_real_plus _ _
                     (IsMeasurableMap0 := measurable_doob P f hm n c g mg gn gc n))) as m.
    refine (integrable_between P _ 0 (exp (lam * (- gB - EZ)) + exp (lam * (gB - EZ))) _,
            mcdiarmid_mgf lam n).
    intros x. pose proof (doob_at_bounded P f hm n c g mg gn gc n (sample f x)).
    pose proof (Rle_abs (Z n x)). pose proof (Rle_abs (- Z n x)). rewrite Rabs_Ropp in *.
    split; [exact (Rlt_le_incl _ _ (exp_pos _)) |]. apply exp_between; unfold doob in *; linarith.
  Qed.

  (** McDiarmid's inequality: [P (g (f ·) - E g (f ·) ≥ t) ≤ e^{-2t² / Σ c_i²}]. *)
  Theorem mcdiarmid (hw : 0 < width n) (t : R) (ht : 0 ≤ t)
    : P (ge_event (deviation P f g) t) ≤ exp (- (2 * (t * t)) / width n).
  Proof.
    assert (p4 : (0 : R) < 4) by linarith.
    assert (h4 : 0 < width n / 4) by exact (Rmult_lt_0_compat _ _ hw (Rinv_pos _ p4)).
    pose proof (subgaussian_tail P _ _ h4 mcdiarmid_subgaussian t ht) as q.
    assert (z : - (t * t) / (2 * (width n / 4)) = - (2 * (t * t)) / width n).
    { field_paths. repeat split; first [exact (Rlt_Req_neq' _ hw) | apply Rlt_Req_neq';
        repeat apply Rmult_lt_0_compat; first [exact Rlt_0_2 | exact p4]]. }
    rewrite z in q. exact q.
  Qed.

End Sharp.
