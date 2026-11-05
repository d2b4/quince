(** The Doob martingale of a function of independent variables is a
    martingale. [Probability/DoobProcess] defines it,
    [D_k x = E_w g (splice (f · x) (f · w) k)], and measures it on the
    σ-algebra of the first [k] variables. Its one step,
    [D_k = E_v D_{k+1}] with the [k]-th variable integrated out
    ([doob_at_step]), is Freezing's [freeze_r] with the terms other
    than the [k]-th frozen ([others]). Over a set [A] of the past,
    Freezing's [freeze] with the past and the indicator of [A] frozen
    turns [∫_A D_{k+1}] into [∫_A E_v D_{k+1}], which is [∫_A D_k]
    ([doob_step]); so [Z] is a martingale ([ismartingale_doob]).

    Original, following van Handel, Probability in High Dimension (APC
    550 notes, Princeton, version of 2016-12-21), section 3.2, the proof
    of Theorem 3.11 (p. 52), which writes the same martingale with
    conditional expectations.

    Contents:
    1. The martingale step
    2. The martingale

    Layer: Probability.
    Dependencies: Measure SigmaAlgebra, MeasurableMap, Borel,
    SigmaGenerated, Integrable, IndicatorReal, ProductSigma,
    SequenceSigma, MeasurableConst, MeasurableReal, IntegralLinear, IntegrableSets;
    Probability ProbabilityMeasure, LebesgueExpectation, Independence,
    FiniteSelection, IndependentSelection, Filtration, Martingale, Freezing,
    IndependentComplements, DoobProcess; Analysis BoundedDifferences;
    Reals Axioms, Derived, Ring, Abs; Hierarchy Operations, Notations,
    Orders, HPropLattice, Subsets, RangeSum, Projective, Update; HoTT Basics,
    Types, Truncations, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets RangeSum
  Projective Update.
From Quince.Reals Require Import Axioms Derived Ring Abs.
From Quince.Analysis Require Import BoundedDifferences.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel SigmaGenerated Integrable
  IndicatorReal ProductSigma SequenceSigma MeasurableReal MeasurableConst IntegralLinear IntegrableSets.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  FiniteSelection IndependentSelection Filtration Martingale Freezing IndependentComplements DoobProcess.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.
#[local] Existing Instance measurable_seq.
#[local] Existing Instance issigmaalgebra_seq.

Section Doob.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    {Z : Type} `{IsSigmaAlgebra Z}
    (f : nat -> X -> Z) (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentSeq P f) (z0 : Z)
    (n : nat) (c : nat -> R) (g : (nat -> Z) -> R)
    (mg : IsMeasurableMap g)
    (gn : forall y y', (forall j, (j < n)%nat -> y j = y' j) -> g y = g y')
    (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i).

  Local Notation mu := (pmeasure P).

  (** The σ-algebra of the first [k] variables. *)
  Local Notation past_sigma k := (measurable_generated (select_event f (fun _ => true) k)).

  Local Instance measurable_doob_at_here (k : nat) : IsMeasurableMap (doob_at P f g k)
    := measurable_doob_at P f hm z0 n c g mg gn gc k.

  Local Instance integrable_doob_here (k : nat) : IsIntegrable mu (doob P f g k)
    := integrable_doob P f hm z0 n c g mg gn gc k.

  (** * 1. The martingale step *)

  Section Step.

    Context (k : nat).

    (** The value at [S k] of the past [y] with [u] as its [k]-th term. *)
    Definition doob_next (p : (nat -> Z) * Z) : R := doob_at P f g (S k) (update (fst p) k (snd p)).

    Example doob_next_at (y : nat -> Z) (u : Z)
      : doob_next (y, u) = doob_at P f g (S k) (update y k u) := idpath.

    Local Instance measurable_update
      : IsMeasurableMap (fun p : (nat -> Z) * Z => update (fst p) k (snd p) : nat -> Z).
    Proof.
      apply measurable_into_seq. intros j. unfold update. destruct (dec_paths k j) as [e | _]; [destruct e |].
      - exact measurable_snd.
      - exact (measurable_compose fst (fun h : nat -> Z => h j)
                 (IsMeasurableMap0 := measurable_fst) (IsMeasurableMap1 := measurable_coord j)).
    Qed.

    Local Instance measurable_doob_next : IsMeasurableMap doob_next
      := measurable_compose (fun p : (nat -> Z) * Z => update (fst p) k (snd p) : nat -> Z) (doob_at P f g (S k)).

    (** The terms below [n] other than the [k]-th, and [z0] elsewhere. *)
    Definition others (w : X) : nat -> Z
      := fun j => if dec (j < n)%nat then (if dec (j = k) then z0 else f j w) else z0.

    Example others_at (w : X) (j : nat)
      : others w j = if dec (j < n)%nat then (if dec (j = k) then z0 else f j w) else z0 := idpath.

    Lemma drop_at : sel_drop (fun _ => true) k k = false.
    Proof. unfold sel_drop. destruct (dec (k = k)) as [_ | q]; [reflexivity | destruct (q idpath)]. Qed.

    Lemma measurable_others
      : @IsMeasurableMap X (nat -> Z) (measurable_generated (select_event f (sel_drop (fun _ => true) k) n))
          _ others.
    Proof.
      pose proof (issigmaalgebra_generated (select_event f (sel_drop (fun _ => true) k) n)) as sG.
      refine (@measurable_into_seq Z _ X _ sG others _). intros j.
      unfold others. destruct (dec (j < n)%nat) as [l | _]; [destruct (dec (j = k)) as [_ | q] |].
      - exact (@measurable_const_map _ _ X Z _ sG _ z0).
      - exact (measurable_select_term f _ n j l (sel_drop_ne _ k j q)).
      - exact (@measurable_const_map _ _ X Z _ sG _ z0).
    Qed.

    (** [g] with [y] below [k], [u] at [k] and [z] above. *)
    Definition frozen (y : nat -> Z) (p : (nat -> Z) * Z) : R
      := g (splice (update y k (snd p)) (fst p) (S k)).

    Example frozen_pair (y z : nat -> Z) (u : Z)
      : frozen y (z, u) = g (splice (update y k u) z (S k)) := idpath.

    Local Instance measurable_frozen (y : nat -> Z) : IsMeasurableMap (frozen y).
    Proof.
      assert (ms : IsMeasurableMap
                     (fun p : (nat -> Z) * Z => splice (update y k (snd p)) (fst p) (S k))).
      { apply measurable_into_seq. intros j. unfold splice, update.
        destruct (dec (j < S k)%nat); [destruct (dec_paths k j) as [e | _]; [destruct e |] |].
        - exact measurable_snd.
        - exact (measurable_const_map (y j)).
        - exact (measurable_compose fst (fun h : nat -> Z => h j)
                   (IsMeasurableMap0 := measurable_fst) (IsMeasurableMap1 := measurable_coord j)). }
      exact (measurable_compose _ g (IsMeasurableMap0 := ms) (IsMeasurableMap1 := mg)).
    Qed.

    Lemma others_ne (w : X) (j : nat) (l : (j < n)%nat) (q : j <> k) : others w j = f j w.
    Proof.
      unfold others. destruct (dec (j < n)%nat) as [_ | q']; [| destruct (q' l)].
      destruct (dec (j = k)) as [e | _]; [destruct (q e) | reflexivity].
    Qed.

    Lemma frozen_at (y : nat -> Z) (w : X) : frozen y (others w, f k w) = g (splice y (sample f w) k).
    Proof.
      apply gn. intros j l. unfold frozen; cbn.
      destruct (nat_trichotomy j k) as [[lt | e] | gt].
      - rewrite (splice_below _ _ k j lt), (splice_below _ _ (S k) j (leq_succ_r lt)).
        apply (update_other (fun _ => Z)). intros e. destruct e. exact (lt_irrefl _ lt).
      - destruct e^.
        rewrite (splice_below _ _ (S k) k (leq_refl _)), (splice_above _ _ k k (leq_refl _)).
        exact (update_same _ y k _).
      - rewrite (splice_above _ _ (S k) j gt), (splice_above _ _ k j (leq_succ_l gt)).
        apply others_ne; [exact l |]. intros e. destruct e. exact (lt_irrefl _ gt).
    Qed.

    Lemma frozen_next (y : nat -> Z) (u : Z)
      : integral mu (fun w => frozen y (others w, u)) = doob_next (y, u).
    Proof.
      unfold doob_next, doob_at, expectation. apply ap. apply path_forall. intros w.
      apply gn. intros j l. unfold frozen; cbn.
      destruct (dec (j < S k)%nat) as [l1 | l1].
      - rewrite (splice_below _ _ _ j l1), (splice_below _ _ _ j l1). reflexivity.
      - pose proof (fst geq_iff_not_lt l1) as l2.
        rewrite (splice_above _ _ _ j l2), (splice_above _ _ _ j l2).
        apply others_ne; [exact l |]. intros e. destruct e. exact (lt_irrefl _ l2).
    Qed.

    (** [D_k] is the average of [D_{k+1}] over the [k]-th variable. *)
    Lemma doob_at_step (y : nat -> Z)
      : doob_at P f g k y = integral mu (fun v => doob_next (y, f k v)).
    Proof.
      pose proof (transport (fun h => IsIntegrable mu h) (path_forall _ _ (frozen_at y))^
                    (integrable_g_splice P f hm z0 n c g mg gn gc y k)) as i.
      unfold doob_at, expectation.
      rewrite <- (path_forall _ _ (frozen_at y)).
      refine (freeze_r P f hm hi (sel_drop (fun _ => true) k) n k
                (leaves_out_false _ n k drop_at) others measurable_others (frozen y) _ i @ _).
      apply ap. apply path_forall. intros v. exact (frozen_next y (f k v)).
    Qed.

    (** The martingale property over a set of the past: freeze the
        past, with the indicator of [A], and integrate out [f k]. *)
    Lemma doob_step (A : X -> HProp) (a : past_sigma k A)
      : sint mu A (doob P f g (S k)) = sint mu A (doob P f g k).
    Proof.
      pose proof (issigmaalgebra_generated (select_event f (fun _ => true) k)) as sG.
      pose proof (@measurable_rind _ _ X (past_sigma k) sG A a) as mA.
      pose proof (@measurable_pair _ _ X R (nat -> Z) (past_sigma k) sG _ _ (rind A) (first_terms f z0 k)
                    mA (measurable_past f z0 k)) as mW.
      pose proof (generated_least _ (measurable_select_event f hm _ k) A a) as mAX.
      set (phi := fun q : (R * (nat -> Z)) * Z => doob_next (snd (fst q), snd q) * fst (fst q)).
      pose proof (measurable_compose (fun q : (R * (nat -> Z)) * Z => fst q) snd
                    (IsMeasurableMap0 := measurable_fst) (IsMeasurableMap1 := measurable_snd)) as m0.
      pose proof (measurable_pair (fun q : (R * (nat -> Z)) * Z => snd (fst q)) snd
                    (IsMeasurableMap0 := m0) (IsMeasurableMap1 := measurable_snd)) as mp.
      pose proof (measurable_compose (fun q : (R * (nat -> Z)) * Z => (snd (fst q), snd q)) doob_next
                    (IsMeasurableMap0 := mp) (IsMeasurableMap1 := measurable_doob_next)) as m1.
      pose proof (measurable_compose (fun q : (R * (nat -> Z)) * Z => fst q) fst
                    (IsMeasurableMap0 := measurable_fst) (IsMeasurableMap1 := measurable_fst)) as m2.
      pose proof (measurable_real_mult _ _ (IsMeasurableMap0 := m1) (IsMeasurableMap1 := m2)) as mphi.
      assert (e1 : forall x, doob P f g (S k) x * rind A x = phi ((rind A x, first_terms f z0 k x), f k x)).
      { intros x. unfold phi, doob_next; cbn. apply (ap (fun t => t * rind A x)).
        apply (doob_at_agree P f g). intros j l. unfold sample, update.
        destruct (dec_paths k j) as [e | e]; [destruct e; reflexivity |].
        unfold first_terms. rewrite splice_below; [reflexivity |].
        destruct (equiv_leq_lt_or_eq (leq_pred' l)) as [l' | l']; [exact l' | destruct (e l'^)]. }
      pose proof (transport (fun h => IsIntegrable mu h) (path_forall _ _ e1)
                    (integrable_mult_rind mu (doob P f g (S k)) A mAX)) as i.
      unfold sint. rewrite (path_forall _ _ e1).
      refine (freeze P f hm hi (fun _ => true) k k (leaves_out_ge _ k k (leq_refl k))
                (fun x => (rind A x, first_terms f z0 k x)) mW phi mphi i @ _).
      apply ap. apply path_forall. intros x. unfold phi; cbn.
      rewrite (doob_past P f z0 g k x), (doob_at_step (first_terms f z0 k x)).
      pose proof (measurable_pair (fun _ : X => first_terms f z0 k x) (f k)
                    (IsMeasurableMap0 := measurable_const_map (first_terms f z0 k x))
                    (IsMeasurableMap1 := hm k)) as mq.
      pose proof (measurable_compose (fun v => (first_terms f z0 k x, f k v)) doob_next
                    (IsMeasurableMap0 := mq) (IsMeasurableMap1 := measurable_doob_next)) as mv.
      rewrite Rmult_comm, <- (integral_scal mu (rind A x) (fun v => doob_next (first_terms f z0 k x, f k v))).
      apply ap. apply path_forall. intros v. exact (Rmult_comm _ _).
    Qed.

  End Step.

  (** * 2. The martingale *)

  Global Instance ismartingale_doob : IsMartingale mu (fun k => past_sigma k) (doob P f g).
  Proof.
    constructor.
    - constructor; [exact (measurable_doob_sigma P f hm z0 n c g mg gn gc) | exact _].
    - exact doob_step.
  Qed.

End Doob.
