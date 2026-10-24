(** The Doob martingale of a function of independent variables. Let
    [f] be an independent sequence of random variables and
    [g : (nat -> R) -> R] a measurable function that reads only the
    coordinates below [n] and changes by at most [c i] when coordinate
    [i] alone changes. The Doob martingale takes the first [k] variables
    from the sample and integrates out the rest:
    [Z_k x = E_w g (splice (f · x) (f · w) k)], the sequence [splice y y' k]
    agreeing with [y] below [k] and with [y'] from [k] on. No conditional
    expectation is needed: [Z_0] is the constant [E g (f ·)], [Z_n] is
    [g (f ·)], and [|Z_{k+1} - Z_k| ≤ c k] pointwise, since the two
    splices differ only at [k]. [Z_k] is a function of the first [k]
    variables ([doob_past]), measurable by Fubini ([measurable_doob_at]),
    and the σ-algebras of the first [k] variables are a filtration; it
    is bounded, so integrable ([integrable_doob]). Every composite of
    [g] is measured on a product ([measurable_g_splice_prod]), so that
    one universe instance of [g]'s measurability serves all of them.
    The martingale property, by the freezing lemma, is not yet here:
    Freezing's [freeze] cannot take a sequence-valued [W] (known defect
    S6-22 in the concept map).

    Original, following van Handel, Probability in High Dimension (APC
    550 notes, Princeton, version of 2016-12-21), section 3.2, the proof
    of Theorem 3.11 (p. 52), which writes the same martingale with
    conditional expectations.

    Contents:
    1. Splices
    2. Bounded differences
    3. The Doob martingale
    4. Measurability

    Layer: Probability.
    Dependencies: Measure SigmaAlgebra, MeasurableMap, Borel,
    SigmaGenerated, ExtendedReal, ExtendedSeries, Measure, Integrable, IndicatorReal,
    SigmaFinite, ProductSigma, ProductMeasure, ProductSigmaFinite,
    Fubini, ChangeOfVariables, SequenceSigma, MeasurableReal,
    IntegralLinear; Probability ProbabilityMeasure, LebesgueExpectation,
    Independence, FiniteSelection, IndependentSelection,
    Filtration; Numbers Linarith; Reals Axioms,
    Derived, Ring, Order, Abs, AbsTriangle; Hierarchy Operations,
    Notations, Orders, HPropLattice, Subsets, RangeSum, Projective; HoTT
    Basics, Types, Truncations, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets RangeSum
  Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel SigmaGenerated ExtendedReal
  ExtendedSeries Measure Integrable IndicatorReal SigmaFinite ProductSigma ProductMeasure ProductSigmaFinite
  Fubini ChangeOfVariables SequenceSigma MeasurableReal IntegralLinear.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  FiniteSelection IndependentSelection Filtration.

Local Open Scope hierarchy_scope.

(** * 1. Splices *)

(** [y] below [k], [y'] from [k] on. *)
Definition splice {A : Type} (y y' : nat -> A) (k : nat) : nat -> A
  := fun j => if dec (j < k)%nat then y j else y' j.

Example splice_example : splice (fun _ => 1%nat) (fun _ => 0%nat) 2 1 = 1%nat := idpath.

Section Splices.

  Context {A : Type} (y y' : nat -> A).

  Lemma splice_below (k j : nat) (l : (j < k)%nat) : splice y y' k j = y j.
  Proof. unfold splice. destruct (dec (j < k)%nat) as [_ | q]; [reflexivity | destruct (q l)]. Qed.

  Lemma splice_above (k j : nat) (l : (k <= j)%nat) : splice y y' k j = y' j.
  Proof.
    unfold splice. destruct (dec (j < k)%nat) as [q | _]; [| reflexivity].
    destruct (lt_irrefl j (leq_trans q l)).
  Qed.

  Lemma splice_zero `{Funext} : splice y y' 0 = y'.
  Proof. apply path_forall. intros j. exact (splice_above 0 j (leq_zero_l j)). Qed.

  (** [splice y y' (S k)] and [splice y y' k] differ only at [k]. *)
  Lemma splice_succ_ne (k j : nat) (q : j <> k) : splice y y' (S k) j = splice y y' k j.
  Proof.
    destruct (dec (j < k)%nat) as [l | l].
    - rewrite (splice_below k j l). exact (splice_below (S k) j (leq_succ_r l)).
    - assert (le : (k <= j)%nat) by exact (fst geq_iff_not_lt l).
      rewrite (splice_above k j le). apply splice_above.
      destruct (equiv_leq_lt_or_eq le) as [lt | e]; [exact lt | destruct (q e^)].
  Qed.

End Splices.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.
#[local] Existing Instance measurable_seq.

#[local] Instance issigmaalgebra_seq `{Funext} : @IsSigmaAlgebra (nat -> R) measurable_seq
  := issigmaalgebra_generated _.

Local Instance measurable_const_seq `{Univalence} `{ExcludedMiddle} {Z : Type} `{IsSigmaAlgebra Z}
  (y : nat -> R) : IsMeasurableMap (fun _ : Z => y)
  := measurable_into_seq _ (fun k => measurable_real_const (y k)).

(** A constant is measurable for any σ-algebra, at its universes. *)
Lemma measurable_const_at `{Univalence} `{ExcludedMiddle} {Z : Type} `{IsSigmaAlgebra Z}
  (c : R) : IsMeasurableMap (fun _ : Z => c).
Proof.
  intros V mV. destruct (LEM (V c) _) as [v | v].
  - exact (measurable_ext ⊤ _ (fun _ _ => v) (fun _ _ => tt) measurable_top).
  - refine (measurable_ext ⊥ _ (fun _ e => Empty_rec e) _ measurable_bot).
    intros x w. exact (v w).
Qed.

(** A constant into any σ-algebra, at its universes. *)
Lemma measurable_const_any `{Univalence} `{ExcludedMiddle} {Z A : Type} `{IsSigmaAlgebra Z}
  `{Measurable A} (a : A) : IsMeasurableMap (fun _ : Z => a).
Proof.
  intros V mV. destruct (LEM (V a) _) as [v | v].
  - exact (measurable_ext ⊤ _ (fun _ _ => v) (fun _ _ => tt) measurable_top).
  - refine (measurable_ext ⊥ _ (fun _ e => Empty_rec e) _ measurable_bot).
    intros x w. exact (v w).
Qed.

(** * 2. Bounded differences *)

Section BoundedDifferences.

  Context (n : nat) (c : nat -> R) (g : (nat -> R) -> R)
    (gn : forall y y', (forall j, (j < n)%nat -> y j = y' j) -> g y = g y')
    (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i).

  Lemma bounded_splice `{Funext} (m : nat) (y y' : nat -> R)
    : Rabs (g (splice y y' m) - g y') ≤ sum_range c m.
  Proof.
    induction m as [| m IH].
    - rewrite (splice_zero y y'). assert (e : g y' - g y' = 0) by ring_paths.
      rewrite e, Rabs_R0. exact (Rle_refl _).
    - pose proof (gc m _ _ (splice_succ_ne y y' m)) as h.
      pose proof (Rabs_triang (g (splice y y' (S m)) - g (splice y y' m))
                    (g (splice y y' m) - g y')) as t.
      assert (e : g (splice y y' (S m)) - g (splice y y' m) + (g (splice y y' m) - g y')
                  = g (splice y y' (S m)) - g y') by ring_paths.
      rewrite e in t. change (sum_range c (S m)) with (sum_range c m + c m). linarith.
  Qed.

  Lemma bounded_diff `{Funext} (y y' : nat -> R) : Rabs (g y - g y') ≤ sum_range c n.
  Proof.
    rewrite (gn y (splice y y' n) (fun j l => (splice_below y y' n j l)^)).
    exact (bounded_splice n y y').
  Qed.

  Lemma bounded_abs `{Funext} (y : nat -> R) : Rabs (g y) ≤ Rabs (g (fun _ => 0)) + sum_range c n.
  Proof.
    pose proof (bounded_diff y (fun _ => 0)) as d.
    pose proof (Rabs_triang (g y - g (fun _ => 0)) (g (fun _ => 0))) as t.
    assert (e : g y - g (fun _ => 0) + g (fun _ => 0) = g y) by ring_paths.
    rewrite e in t. linarith.
  Qed.

End BoundedDifferences.

(** * 3. The Doob martingale *)

(** A bounded measurable function on a product of finite measures has a
    measurable integral over the second factor. *)
Lemma mult_ne_infty (a b : ennreal) (ha : a <> infty) (hb : b <> infty) : a * b <> infty.
Proof.
  destruct a as [x | []]; [| destruct (ha idpath)].
  destruct b as [y | []]; [| destruct (hb idpath)].
  exact (inl_ne_inr _ _).
Qed.

Lemma integrable_bounded_finite `{Univalence} `{ExcludedMiddle} {Y : Type} `{IsSigmaAlgebra Y}
  (lam : (Y -> HProp) -> ennreal) `{!IsMeasure lam} (hl : lam ⊤ <> infty)
  (F : Y -> R) `{!IsMeasurableMap F} (B : R) (hB : forall y, Rabs (F y) ≤ B)
  : IsIntegrable lam F.
Proof.
  pose proof (integrable_rind_mult lam ⊤ measurable_top hl F B (fun y _ => hB y)) as i.
  refine (transport (IsIntegrable lam) _ i). apply path_forall. intros y.
  rewrite (rind_in ⊤ y tt). ring_paths.
Qed.

Lemma measurable_param_integral `{Univalence} `{ExcludedMiddle} {Y Z : Type} `{IsSigmaAlgebra Y}
  `{IsSigmaAlgebra Z}
  (lam : (Y -> HProp) -> ennreal) `{!IsMeasure lam} (hl : lam ⊤ <> infty)
  (nu : (Z -> HProp) -> ennreal) `{!IsMeasure nu} (hn : nu ⊤ <> infty)
  (F : Y * Z -> R) `{!IsMeasurableMap F} (B : R) (hB : forall p, Rabs (F p) ≤ B)
  : IsMeasurableMap (fun y => integral nu (fun z => F (y, z))).
Proof.
  set (ez := exhaustion_finite nu hn).
  pose proof (ismeasure_prod_measure_sf lam nu ez) as mp.
  assert (ht : prod_measure lam nu ⊤ <> infty).
  { assert (e : (⊤ : Y * Z -> HProp) = rect ⊤ ⊤).
    { apply path_subset; intros p a; [exact (tt, tt) | exact tt]. }
    rewrite e, (prod_measure_rect_sf lam nu ez ⊤ ⊤ measurable_top measurable_top).
    exact (mult_ne_infty _ _ hl hn). }
  pose proof (integrable_bounded_finite (prod_measure lam nu) ht F B hB) as i.
  pose proof (fubini_integrable_l lam nu ez F) as j. exact _.
Qed.

Section Doob.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentRVSeq P f)
    (n : nat) (c : nat -> R) (g : (nat -> R) -> R)
    (mg : IsMeasurableMap g)
    (gn : forall y y', (forall j, (j < n)%nat -> y j = y' j) -> g y = g y')
    (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i).

  Local Notation mu := (pmeasure P).

  (** The bound on [g]. *)
  Local Notation gB := (Rabs (g (fun _ => 0)) + sum_range c n).

  Definition sample (x : X) : nat -> R := fun k => f k x.

  Example sample_at (x : X) (k : nat) : sample x k = f k x := idpath.

  Local Instance measurable_sample : IsMeasurableMap sample
    := measurable_into_seq sample hm.

  (** Every composite of [g] here is measured on a product, as in
      [measurable_doob_at]: [g] after a map from [X] itself would fix
      the universes of [mg] below those a product needs. *)
  Local Instance measurable_g_splice_prod (k : nat)
    : IsMeasurableMap (fun p : (nat -> R) * X => g (splice (fst p) (sample (snd p)) k)).
  Proof.
    assert (ms : IsMeasurableMap (fun p : (nat -> R) * X => splice (fst p) (sample (snd p)) k)).
    { apply measurable_into_seq. intros j. unfold splice. destruct (dec (j < k)%nat).
      - exact (measurable_compose fst (fun h : nat -> R => h j)
                 (IsMeasurableMap0 := measurable_fst) (IsMeasurableMap1 := measurable_coord j)).
      - exact (measurable_compose snd (f j) (IsMeasurableMap0 := measurable_snd)). }
    exact (measurable_compose (fun p : (nat -> R) * X => splice (fst p) (sample (snd p)) k) g).
  Qed.

  Local Instance measurable_g_splice (y : nat -> R) (k : nat)
    : IsMeasurableMap (fun w => g (splice y (sample w) k)).
  Proof.
    pose proof (measurable_pair (fun _ : X => y) idmap (IsMeasurableMap0 := measurable_const_any y)
                  (IsMeasurableMap1 := measurable_idmap)) as mp.
    exact (measurable_compose (fun w => (y, w)) _ (IsMeasurableMap0 := mp)
             (IsMeasurableMap1 := measurable_g_splice_prod k)).
  Qed.

  Local Instance integrable_g_splice (y : nat -> R) (k : nat)
    : IsIntegrable mu (fun w => g (splice y (sample w) k))
    := integrable_bounded P _ gB (fun w => bounded_abs n c g gn gc _).

  (** [y] below [k], the variables integrated out from [k] on. *)
  Definition doob_at (k : nat) (y : nat -> R) : R
    := expectation P (fun w => g (splice y (sample w) k)).

  (** [Z_k x = E_w g (splice (f · x) (f · w) k)]. *)
  Definition doob (k : nat) (x : X) : R := doob_at k (sample x).

  Example doob_at_sample (k : nat) (x : X) : doob k x = doob_at k (sample x) := idpath.

  Lemma doob_zero (x : X) : doob 0 x = expectation P (fun w => g (sample w)).
  Proof.
    unfold doob, doob_at. apply ap. apply path_forall. intros w.
    rewrite (splice_zero (sample x) (sample w)). reflexivity.
  Qed.

  Lemma doob_end (x : X) : doob n x = g (sample x).
  Proof.
    unfold doob, doob_at.
    rewrite (path_forall _ (fun _ => g (sample x))
               (fun w => gn _ _ (fun j l => splice_below (sample x) (sample w) n j l))).
    exact (expectation_const P _).
  Qed.

  Lemma doob_increment (k : nat) (x : X) : Rabs (doob (S k) x - doob k x) ≤ c k.
  Proof.
    unfold doob, doob_at.
    refine (Rle_trans _ _ _ (expectation_dist_le P _ _ (fun _ => c k) _) _).
    - intros w. exact (gc k _ _ (splice_succ_ne _ _ k)).
    - rewrite (expectation_const P). exact (Rle_refl _).
  Qed.

  Lemma doob_at_bounded (k : nat) (y : nat -> R) : Rabs (doob_at k y) ≤ gB.
  Proof.
    unfold doob_at.
    refine (Rle_trans _ _ _ (expectation_abs_le P _) _).
    refine (Rle_trans _ _ _ (expectation_mono P _ (fun _ => gB) _) _).
    - intros w. exact (bounded_abs n c g gn gc _).
    - rewrite (expectation_const P). exact (Rle_refl _).
  Qed.

  (** [doob_at k y] reads [y] only below [k]. *)
  Lemma doob_at_agree (k : nat) (y y' : nat -> R) (h : forall j, (j < k)%nat -> y j = y' j)
    : doob_at k y = doob_at k y'.
  Proof.
    unfold doob_at. apply ap. apply path_forall. intros w. apply ap. apply path_forall. intros j.
    unfold splice. destruct (dec (j < k)%nat) as [l | _]; [exact (h j l) | reflexivity].
  Qed.

  (** * 4. Measurability *)

  Local Notation law := (epushforward sample mu).

  Lemma law_top : law ⊤ <> infty.
  Proof. exact (of_real_ne_infty _). Qed.

  Local Instance measurable_doob_at (k : nat) : IsMeasurableMap (doob_at k).
  Proof.
    exact (measurable_param_integral law law_top mu (of_real_ne_infty _)
             (fun p => g (splice (fst p) (sample (snd p)) k)) gB
             (fun p => bounded_abs n c g gn gc _)).
  Qed.

  (** The σ-algebra of the first [k] variables. *)
  Local Notation past_sigma k := (measurable_generated (select_event f (fun _ => true) k)).

  Lemma select_event_succ (k : nat) (U : X -> HProp) (b : select_event f (fun _ => true) k U)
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

  Global Instance isfiltration_doob : IsFiltration (fun k => past_sigma k).
  Proof.
    constructor.
    - intros k. exact (issigmaalgebra_generated _).
    - intros k U u. exact (generated_least _ (measurable_select_event f hm _ k) U u).
    - intros k U u.
      intros M sM hF. exact (u M sM (fun V b => hF V (select_event_succ k V b))).
  Qed.

  (** The first [k] variables, then zeros. *)
  Definition first_terms (k : nat) (x : X) : nat -> R := splice (sample x) (fun _ => 0) k.

  Example past_at (k : nat) (x : X) : first_terms k x 0 = splice (sample x) (fun _ => 0) k 0 := idpath.

  Lemma measurable_past (k : nat) : @IsMeasurableMap X (nat -> R) (past_sigma k) _ (first_terms k).
  Proof.
    pose proof (issigmaalgebra_generated (select_event f (fun _ => true) k)) as sG.
    refine (@measurable_into_seq R _ X (past_sigma k) sG (first_terms k) _). intros j.
    unfold first_terms, splice. destruct (dec (j < k)%nat) as [l | _].
    - exact (measurable_select_term f (fun _ => true) k j l idpath).
    - exact (@measurable_const_at _ _ X (past_sigma k) sG 0).
  Qed.

  Lemma doob_past (k : nat) (x : X) : doob k x = doob_at k (first_terms k x).
  Proof.
    apply doob_at_agree. intros j l. unfold first_terms. exact (splice_below _ _ k j l)^.
  Qed.

  Lemma measurable_doob_sigma (k : nat) : @IsMeasurableMap X R (past_sigma k) _ (doob k).
  Proof.
    pose proof (issigmaalgebra_generated (select_event f (fun _ => true) k)) as sG.
    rewrite (path_forall _ _ (doob_past k)).
    exact (@measurable_compose X (nat -> R) R (past_sigma k) _ _ (first_terms k) (doob_at k)
             (measurable_past k) _).
  Qed.

  Local Instance measurable_doob (k : nat) : IsMeasurableMap (doob k)
    := @measurable_compose _ _ _ _ _ _ sample (doob_at k) measurable_sample (measurable_doob_at k).

  Local Instance integrable_doob (k : nat) : IsIntegrable mu (doob k)
    := @integrable_bounded _ _ X _ _ P _ (doob k) (measurable_doob k) gB
         (fun x => doob_at_bounded k (sample x)).

End Doob.
