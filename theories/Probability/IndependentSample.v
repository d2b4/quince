(** Samples: a sequence of random elements [z k : X -> Z] of a
    measurable space [Z], mutually independent on preimages of
    measurable sets ([IndependentSeq]) and with one law
    ([IdenticalLaws]). This generalises [IndependentRVSeq] from [Z = R]:
    composing with measurable maps keeps a sample independent, and maps
    into [R] give back an [IndependentRVSeq], and a measurable function
    of every point has one expectation. The probability that the
    first [m] points all lie in one measurable set [A] is the [m]-fold
    product of [P (z 0 ∈ A)], the step from one draw to an i.i.d.
    sample in Shalev-Shwartz and Ben-David, *Understanding Machine
    Learning* (2014), authors' online copy, section 2.3.1, eq. (2.8),
    p. 40. Under a point mass every sequence of events is mutually
    independent, which gives the Examples.

    Original; the route is docs/hints/20-learning.md.

    Contents:
    1. Samples
    2. Expectations
    3. A point mass makes every sequence independent

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedSeries Integrable
  ChangeOfVariables MeasureAgree.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  FiniteSelection.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Samples *)

(** The points [z k] are mutually independent: Independence's
    [IndependentSeq]. *)

(** Every point has the law of the first. *)
Definition IdenticalLaws {X Z : Type} `{Measurable Z} (P : (X -> HProp) -> R)
  (z : nat -> X -> Z) : Type
  := forall (k : nat) (V : Z -> HProp), is_measurable V
     -> P (preimage (z k) V) = P (preimage (z 0%nat) V).

(** A constant sequence has one law. *)
Example identical_laws_const {X Z : Type} `{Measurable Z} (P : (X -> HProp) -> R)
  (y : X -> Z) : IdenticalLaws P (fun _ => y)
  := fun _ _ _ => idpath.

(** The product of [p 0, ..., p (N - 1)] taken over the selection of
    every index is the plain product. *)
Lemma sel_prod_all (p : nat -> R) (N : nat)
  : sel_prod p (fun _ => true) N = prod_range p N.
Proof.
  induction N as [| N IH].
  - reflexivity.
  - exact (ap (fun t => t * p N) IH).
Qed.

Section Sample.

  (** Measurable maps [g k] applied pointwise keep a sample independent. *)
  Lemma independent_seq_map
      {X Z : Type} `{H : Measurable Z} (P : (X -> HProp) -> R) (z : nat -> X -> Z)
      (hi : IndependentSeq P z) {W : Type} `{Measurable W} (g : nat -> Z -> W)
    (hg : forall k, IsMeasurableMap (g k))
    : IndependentSeq P (fun k x => g k (z k x)).
  Proof. intros A mA. exact (hi (fun k => preimage (g k) (A k)) (fun k => hg k _ (mA k))). Qed.

  (** Real-valued measurable maps give an [IndependentRVSeq]. *)
  Lemma independent_seq_real `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Z : Type} `{H : Measurable Z} (P : (X -> HProp) -> R) (z : nat -> X -> Z)
      (hi : IndependentSeq P z) (g : nat -> Z -> R) (hg : forall k, IsMeasurableMap (g k))
    : IndependentRVSeq P (fun k x => g k (z k x)).
  Proof. intros A mA. exact (hi (fun k => preimage (g k) (A k)) (fun k => hg k _ (mA k))). Qed.

  (** With one law, the first [m] points all lie in [A] with probability
      [P (z 0 ∈ A)^m]. *)
  Lemma prob_sample_all
      {X Z : Type} `{H : Measurable Z} (P : (X -> HProp) -> R) (z : nat -> X -> Z)
      (hi : IndependentSeq P z) (hl : IdenticalLaws P z) (A : Z -> HProp) (mA : is_measurable A)
    (m : nat)
    : P (sel_inter (fun k => preimage (z k) A) (fun _ => true) m)
      = prod_range (fun _ => P (preimage (z 0%nat) A)) m.
  Proof.
    rewrite (hi (fun _ => A) (fun _ => mA) (fun _ => true) m), sel_prod_all.
    induction m as [| m IH].
    - reflexivity.
    - change (prod_range (fun k => P (preimage (z k) A)) m * P (preimage (z m) A)
              = prod_range (fun _ => P (preimage (z 0%nat) A)) m * P (preimage (z 0%nat) A)).
      rewrite IH, (hl m A mA). reflexivity.
  Qed.

End Sample.

(** * 2. Expectations *)

(** With one law on measurable sets, a measurable function of each point
    has the expectation it has at the first: the laws agree as measures
    on [Z], so by the change of variables and [integral_agree] the
    integrals do. *)
Lemma expectation_identical `{lem : ExcludedMiddle} `{ua : Univalence}
    {X Z : Type} `{IsSigmaAlgebra X}
  `{IsSigmaAlgebra Z} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
  (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k)) (hl : IdenticalLaws P z)
  (g : Z -> R) (mg : IsMeasurableMap g) (k : nat)
  : expectation P (fun x => g (z k x)) = expectation P (fun x => g (z 0%nat x)).
Proof.
  unfold expectation. pose proof (mz k). pose proof (mz 0%nat).
  rewrite <- (integral_pushforward (z k) (pmeasure P) g),
    <- (integral_pushforward (z 0%nat) (pmeasure P) g).
  apply integral_agree. intros V mV.
  exact (ap of_real (hl k V mV)).
Qed.

(** * 3. A point mass makes every sequence independent *)

Section PointMass.

  (** A point mass is multiplicative on intersections: both sides are
      [1] when [x0] lies in both sets and [0] otherwise. *)
  Lemma dirac_meet `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (x0 : X) (U V : X -> HProp) : dirac x0 (U ⊓ V) = dirac x0 U * dirac x0 V.
  Proof.
    destruct (LEM (U x0) _) as [hu | hu].
    - destruct (LEM (V x0) _) as [hv | hv].
      + rewrite (dirac_in x0 (U ⊓ V) (hu, hv)), (dirac_in x0 U hu), (dirac_in x0 V hv).
        cring_paths.
      + rewrite (dirac_out x0 (U ⊓ V) (fun h => hv (snd h))), (dirac_out x0 V hv).
        cring_paths.
    - rewrite (dirac_out x0 (U ⊓ V) (fun h => hu (fst h))), (dirac_out x0 U hu).
      cring_paths.
  Qed.

  Lemma dirac_mutually_independent `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (x0 : X) (U : nat -> X -> HProp)
    : MutuallyIndependent (dirac x0) U.
  Proof.
    intros s N. induction N as [| N IH].
    - exact (dirac_in x0 _ tt).
    - change (dirac x0 (sel_inter U s N ⊓ (if s N then U N else ⊤))
              = sel_prod (fun k => dirac x0 (U k)) s N
                * (if s N then dirac x0 (U N) else 1)).
      rewrite (dirac_meet x0), IH.
      destruct (s N).
      + reflexivity.
      + rewrite (dirac_in x0 ⊤ tt). reflexivity.
  Qed.

  (** Under a point mass every sample is independent. *)
  Example independent_seq_dirac `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (x0 : X) {Z : Type} `{Measurable Z} (z : nat -> X -> Z)
    : IndependentSeq (dirac x0) z
    := fun A _ => (dirac_mutually_independent x0) (fun k => preimage (z k) (A k)).

End PointMass.
