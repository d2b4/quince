(** The Doob martingale of a function of independent variables and
    its measurability. Let
    [f] be an independent sequence of variables in a measurable space
    [Z] (real random variables are the case [Z := R]) and
    [g : (nat -> Z) -> R] a measurable function that reads only the
    coordinates below [n] and changes by at most [c i] when coordinate
    [i] alone changes. The Doob martingale takes the first [k] variables
    from the sample and integrates out the rest:
    [D_k x = E_w g (splice (f · x) (f · w) k)], the sequence [splice y y' k]
    agreeing with [y] below [k] and with [y'] from [k] on
    (Analysis/BoundedDifferences, with the bounds on [g]). No conditional
    expectation is needed: [D_0] is the constant [E g (f ·)], [D_n] is
    [g (f ·)], and [|D_{k+1} - D_k| ≤ c k] pointwise, since the two
    splices differ only at [k]. [D_k] is a function of the first [k]
    variables ([doob_past]), measurable by Fubini against a point mass
    ([measurable_doob_at]), and the σ-algebras of the first [k]
    variables are a filtration; it is bounded, so integrable
    ([integrable_doob]). Every composite of [g] is measured on a product
    ([measurable_g_splice_prod]), so that one universe instance of [g]'s
    measurability serves all of them. [Probability/DoobMartingale]
    proves that [Z] is a martingale.

    Original, following van Handel, Probability in High Dimension (APC
    550 notes, Princeton, version of 2016-12-21), section 3.2, the proof
    of Theorem 3.11 (p. 52), which writes the same martingale with
    conditional expectations.

    Contents:
    1. The Doob martingale
    2. Measurability

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets RangeSum
  Projective.
From Quince.Reals Require Import Axioms Derived Order Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import BoundedDifferences.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel SigmaGenerated ExtendedReal
  ExtendedSeries Measure Integrable IndicatorReal SigmaFinite ProductSigma ProductMeasure ProductSigmaFinite
  Fubini SequenceSigma MeasurableReal MeasurableConst.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  FiniteSelection IndependentSelection Filtration.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.
#[local] Existing Instance measurable_seq.

#[local] Instance issigmaalgebra_seq `{Funext} {A : Type} `{Measurable A}
  : @IsSigmaAlgebra (nat -> A) measurable_seq
  := issigmaalgebra_generated _.

(** * 1. The Doob martingale *)

Section Doob.

  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) {Z : Type}
    `{IsSigmaAlgebra Z} (f : nat -> X -> Z) (hm : forall k, IsMeasurableMap (f k))
    (hi : IndependentSeq P f) (z0 : Z) (n : nat) (c : nat -> R) (g : (nat -> Z) -> R)
    (gn : forall y y', (forall j, (j < n)%nat -> y j = y' j) -> g y = g y').

  Local Notation mu := (pmeasure P).

  (** The bound on [g], from its value at the constant sequence [z0]. *)
  Local Notation gB := (Rabs (g (fun _ => z0)) + sum_range c n).

  Definition sample (x : X) : nat -> Z := fun k => f k x.

  Example sample_at (x : X) (k : nat) : sample x k = f k x := idpath.

  Local Instance measurable_sample : IsMeasurableMap sample
    := measurable_into_seq sample hm.

  (** Every composite of [g] here is measured on a product, as in
      [measurable_doob_at]: [g] after a map from [X] itself would fix
      the universes of [mg] below those a product needs. *)
  Local Instance measurable_g_splice_prod `{lem : ExcludedMiddle} `{ua : Univalence}
      (mg : IsMeasurableMap g) (k : nat)
    : IsMeasurableMap (fun p : (nat -> Z) * X => g (splice (fst p) (sample (snd p)) k)).
  Proof.
    assert (ms : IsMeasurableMap (fun p : (nat -> Z) * X => splice (fst p) (sample (snd p)) k)).
    { apply measurable_into_seq. intros j. unfold splice. destruct (dec (j < k)%nat).
      - exact (measurable_compose fst (fun h : nat -> Z => h j)
                 (IsMeasurableMap0 := measurable_fst) (IsMeasurableMap1 := measurable_coord j)).
      - exact (measurable_compose snd (f j) (IsMeasurableMap0 := measurable_snd)). }
    exact (measurable_compose (fun p : (nat -> Z) * X => splice (fst p) (sample (snd p)) k) g).
  Qed.

  Local Instance measurable_g_splice `{lem : ExcludedMiddle} `{ua : Univalence}
      (mg : IsMeasurableMap g) (y : nat -> Z) (k : nat)
    : IsMeasurableMap (fun w => g (splice y (sample w) k)).
  Proof.
    pose proof (measurable_pair (fun _ : X => y) idmap (IsMeasurableMap0 := measurable_const_map y)
                  (IsMeasurableMap1 := measurable_idmap)) as mp.
    exact (measurable_compose (fun w => (y, w)) _ (IsMeasurableMap0 := mp)
             (IsMeasurableMap1 := measurable_g_splice_prod mg k)).
  Qed.

  Local Instance integrable_g_splice `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (mg : IsMeasurableMap g)
      (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i)
      (y : nat -> Z) (k : nat)
    : IsIntegrable mu (fun w => g (splice y (sample w) k))
    := integrable_bounded P _ gB (fun w => bounded_abs n c g gn gc z0 _).

  (** [y] below [k], the variables integrated out from [k] on. *)
  Definition doob_at `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (y : nat -> Z) : R
    := expectation P (fun w => g (splice y (sample w) k)).

  (** [D_k x = E_w g (splice (f · x) (f · w) k)]. *)
  Definition doob `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (x : X) : R := doob_at k (sample x).

  Example doob_at_sample `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (x : X) : doob k x = doob_at k (sample x) := idpath.

  Lemma doob_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) : doob 0 x = expectation P (fun w => g (sample w)).
  Proof.
    unfold doob, doob_at. apply ap. apply path_forall. intros w.
    rewrite (splice_zero (sample x) (sample w)). reflexivity.
  Qed.

  Lemma doob_end `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (x : X) : doob n x = g (sample x).
  Proof.
    unfold doob, doob_at.
    rewrite (path_forall _ (fun _ => g (sample x))
               (fun w => gn _ _ (fun j l => splice_below (sample x) (sample w) n j l))).
    exact (expectation_const P _).
  Qed.

  Lemma doob_increment `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (mg : IsMeasurableMap g)
      (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i)
      (k : nat) (x : X) : Rabs (doob (S k) x - doob k x) ≤ c k.
  Proof.
    pose proof (integrable_g_splice mg gc).
    unfold doob, doob_at.
    refine (Rle_trans _ _ _ (expectation_dist_le P _ _ (fun _ => c k) _) _).
    - intros w. exact (gc k _ _ (splice_succ_ne _ _ k)).
    - rewrite (expectation_const P). exact (Rle_refl _).
  Qed.

  Lemma doob_at_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (mg : IsMeasurableMap g)
      (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i)
      (k : nat) (y : nat -> Z) : Rabs (doob_at k y) ≤ gB.
  Proof.
    pose proof (integrable_g_splice mg gc).
    unfold doob_at.
    refine (Rle_trans _ _ _ (expectation_abs_le P _) _).
    refine (Rle_trans _ _ _ (expectation_mono P _ (fun _ => gB) _) _).
    - intros w. exact (bounded_abs n c g gn gc z0 _).
    - rewrite (expectation_const P). exact (Rle_refl _).
  Qed.

  (** [doob_at k y] reads [y] only below [k]. *)
  Lemma doob_at_agree `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (y y' : nat -> Z) (h : forall j, (j < k)%nat -> y j = y' j)
    : doob_at k y = doob_at k y'.
  Proof.
    unfold doob_at. apply ap. apply path_forall. intros w. apply ap. apply path_forall. intros j.
    unfold splice. destruct (dec (j < k)%nat) as [l | _]; [exact (h j l) | reflexivity].
  Qed.

  (** * 2. Measurability *)

  (** The integral over the second factor is measurable for any finite
      measure on the first; a point mass keeps the σ-algebra of the
      sequences free of [X]'s, which the law of [sample] would tie it
      to, and so lets [doob k] be measured on the σ-algebra of the past
      at the universes [IsMartingale] needs. *)
  Local Instance measurable_doob_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (mg : IsMeasurableMap g)
      (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i)
      (k : nat) : IsMeasurableMap (doob_at k).
  Proof.
    exact (measurable_param_integral (pmeasure (dirac (fun _ : nat => z0))) (of_real_ne_infty _)
             mu (of_real_ne_infty _)
             (fun p => g (splice (fst p) (sample (snd p)) k)) gB
             (fun p => bounded_abs n c g gn gc z0 _)).
  Qed.

  (** The σ-algebra of the first [k] variables. *)
  Local Notation past_sigma k := (measurable_generated (select_event f (fun _ => true) k)).

  Lemma select_event_succ `{ua : Univalence}
      (k : nat) (U : X -> HProp) (b : select_event f (fun _ => true) k U)
    : select_event f (fun _ => true) (S k) U.
  Proof.
    destruct b as [A [mA e]].
    refine ((fun j => if dec (j < k)%nat then A j else ⊤); (_, _)).
    - intros j. destruct (dec (j < k)%nat); [exact (mA j) | exact measurable_top].
    - rewrite e. apply path_subset; intros x a.
      + apply (snd (sel_inter_iff _ _ (S k) x)). intros j l _. unfold preimage.
        destruct (dec (j < k)%nat) as [l' | _]; [| exact tt].
        exact (fst (sel_inter_iff _ _ k x) a j l' idpath).
      + apply (snd (sel_inter_iff _ _ k x)). intros j l _.
        pose proof (fst (sel_inter_iff _ _ (S k) x) a j (leq_succ_r l) idpath) as w.
        unfold preimage in w. destruct (dec (j < k)%nat) as [_ | q]; [exact w | destruct (q l)].
  Qed.

  Global Instance isfiltration_doob `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsFiltration (fun k => past_sigma k).
  Proof.
    constructor.
    - intros k. exact (issigmaalgebra_generated _).
    - intros k U u. exact (generated_least _ (measurable_select_event f hm _ k) U u).
    - intros k U u.
      intros M sM hF. exact (u M sM (fun V b => hF V (select_event_succ k V b))).
  Qed.

  (** The first [k] variables, then [z0]. *)
  Definition first_terms (k : nat) (x : X) : nat -> Z := splice (sample x) (fun _ => z0) k.

  Example past_at (k : nat) (x : X) : first_terms k x 0 = splice (sample x) (fun _ => z0) k 0 := idpath.

  Lemma measurable_past `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) : @IsMeasurableMap X (nat -> Z) (past_sigma k) _ (first_terms k).
  Proof.
    pose proof (issigmaalgebra_generated (select_event f (fun _ => true) k)) as sG.
    refine (@measurable_into_seq Z _ X (past_sigma k) sG (first_terms k) _). intros j.
    unfold first_terms, splice. destruct (dec (j < k)%nat) as [l | _].
    - exact (measurable_select_term f (fun _ => true) k j l idpath).
    - exact (@measurable_const_map _ _ X Z (past_sigma k) sG _ z0).
  Qed.

  Lemma doob_past `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (x : X) : doob k x = doob_at k (first_terms k x).
  Proof.
    apply doob_at_agree. intros j l. unfold first_terms. exact (splice_below _ _ k j l)^.
  Qed.

  Lemma measurable_doob_sigma `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (mg : IsMeasurableMap g)
      (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i)
      (k : nat) : @IsMeasurableMap X R (past_sigma k) _ (doob k).
  Proof.
    pose proof (issigmaalgebra_generated (select_event f (fun _ => true) k)) as sG.
    rewrite (path_forall _ _ (doob_past k)).
    exact (@measurable_compose X (nat -> Z) R (past_sigma k) _ _ (first_terms k) (doob_at k)
             (measurable_past k) (measurable_doob_at mg gc k)).
  Qed.

  Local Instance measurable_doob `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (mg : IsMeasurableMap g)
      (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i)
      (k : nat) : IsMeasurableMap (doob k)
    := @measurable_compose _ _ _ _ _ _ sample (doob_at k) measurable_sample (measurable_doob_at mg gc k).

  Local Instance integrable_doob `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (mg : IsMeasurableMap g)
      (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i)
      (k : nat) : IsIntegrable mu (doob k)
    := @integrable_bounded _ _ X _ _ P _ (doob k) (measurable_doob mg gc k) gB
         (fun x => (doob_at_bounded mg gc) k (sample x)).

End Doob.
