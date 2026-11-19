(** Exchangeability of an independent sample. For an independent
    sequence of points with one law and an involution [pi] of the first
    [N0] places fixing the others, the sequence read at [pi] has the law
    of the sequence, on the σ-algebra of sequences, so a measurable
    function of the two has one expectation. Both laws give a finite
    cylinder [{h | h k ∈ A k for k < N}], [N ≥ N0], the probability
    [Π_{k<N} P(z_0 ∈ A k)], since [pi] permutes the factors
    (FiniteCylinders); finite cylinders are a π-system generating the
    σ-algebra of sequences, so the laws agree ([measure_unique_choice],
    under countable choice: [measure_unique_pi] reads the generated
    σ-algebra one universe too high for the change of variables).

    Original, following Shalev-Shwartz and Ben-David, Understanding
    Machine Learning (2014), authors' online copy: the proof of Theorem
    6.11, p. 77, which swaps [z_i] and [z'_i] without changing the
    law of the two samples.

    Contents:
    1. Permuting the first places of an independent sample

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets Projective.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap ExtendedSeries
  SequenceSigma FiniteMeasure Pushforward MeasureUnique Borel ChangeOfVariables MeasureAgree.
From Quince.Probability Require Import FiniteSelection ProbabilityMeasure LebesgueExpectation
  Independence IndependentSample FiniteCylinders.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Permuting the first places of an independent sample *)

Section Exchange.

  #[local] Existing Instance measurable_seq.
  #[local] Instance issigmaalgebra_seq_z `{ua : Univalence}
      {Z : Type} {H1 : Measurable Z} : IsSigmaAlgebra (nat -> Z)
    := issigmaalgebra_generated _.

  (** An involution [pi] of the first [N0] places that fixes the others. *)
  Context (pi : nat -> nat) (N0 : nat) (hpi : forall k, (k < N0)%nat -> (pi k < N0)%nat)
    (fix_pi : forall k, ~ (k < N0)%nat -> pi k = k) (inv : forall k, pi (pi k) = k).

  Lemma pi_below (N : nat) (le : (N0 <= N)%nat) (k : nat) (lk : (k < N)%nat)
    : (pi k < N)%nat.
  Proof.
    destruct (dec (k < N0)%nat) as [l | n].
    - exact (lt_lt_leq_trans (hpi k l) le).
    - rewrite (fix_pi k n). exact lk.
  Qed.

  Lemma prob_permuted_inter `{ua : Univalence}
      {X Z : Type} {H1 : Measurable Z} (P : (X -> HProp) -> R) (z : nat -> X -> Z)
      (hi : IndependentSeq P z) (hl : IdenticalLaws P z)
      (A : nat -> Z -> HProp) (mA : forall k, is_measurable (A k))
    (N : nat) (le : (N0 <= N)%nat)
    : P (sel_inter (fun k x => A k (z (pi k) x)) (fun _ => true) N)
      = P (sel_inter (fun k x => A k (z k x)) (fun _ => true) N).
  Proof.
    assert (e : sel_inter (fun k x => A k (z (pi k) x)) (fun _ => true) N
                = sel_inter (fun j x => A (pi j) (z j x)) (fun _ => true) N).
    { apply path_forall; intro x. apply path_iff_hprop.
      - intro a. apply (snd (sel_inter_iff _ _ _ x)). intros j lj _.
        pose proof (fst (sel_inter_iff _ _ _ x) a (pi j) (pi_below N le j lj) idpath) as u.
        cbn in u. rewrite (inv j) in u. exact u.
      - intro a. apply (snd (sel_inter_iff _ _ _ x)). intros k lk _.
        pose proof (fst (sel_inter_iff _ _ _ x) a (pi k) (pi_below N le k lk) idpath) as u.
        cbn in u. rewrite (inv k) in u. exact u. }
    rewrite e.
    refine (hi (fun j => A (pi j)) (fun j => mA (pi j)) (fun _ => true) N @ _).
    refine (_ @ (hi A mA (fun _ => true) N)^).
    set (q := fun i => P (preimage (z 0%nat) (A i))).
    refine (ap (fun f => sel_prod f _ N) (path_forall _ (fun k => q (pi k))
              (fun k => hl k _ (mA (pi k)))) @ _).
    refine (_ @ ap (fun f => sel_prod f _ N) (path_forall _ q (fun k => hl k _ (mA k)))^).
    exact (sel_prod_involution N pi (pi_below N le) (fun k _ => inv k) q).
  Qed.

  (** The sample_seq read at [pi]. *)
  Definition permuted_seq
      {X Z : Type} (z : nat -> X -> Z) (x : X) : nat -> Z := fun k => z (pi k) x.

  Definition sample_seq {X Z : Type} (z : nat -> X -> Z) (x : X) : nat -> Z := fun k => z k x.

  Example permuted_seq_at
      {X Z : Type} (z : nat -> X -> Z)
      (x : X) (k : nat) : permuted_seq z x k = z (pi k) x := idpath.

  Example sample_seq_at
      {X Z : Type} (z : nat -> X -> Z) (x : X) (k : nat) : sample_seq z x k = z k x := idpath.

  #[local] Instance measurable_permuted
      {X Z : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {H1 : Measurable Z}
      (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k)) : IsMeasurableMap (permuted_seq z)
    := measurable_into_seq (permuted_seq z) (fun k => mz (pi k)).

  #[local] Instance measurable_sample
      {X Z : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {H1 : Measurable Z}
      (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k)) : IsMeasurableMap (sample_seq z)
    := measurable_into_seq (sample_seq z) mz.

  (** A finite cylinder pulled back along a map into sequences. *)
  Lemma cylinder_preimage `{ua : Univalence}
      {X Z : Type} (f : X -> nat -> Z) (E : (nat -> Z) -> HProp) (N : nat)
    (A : nat -> Z -> HProp) (hA : forall h, E h <-> forall k, (k < N)%nat -> A k (h k))
    (N' : nat) (le : (N <= N')%nat)
    : (fun x => E (f x)) = sel_inter (fun k x => pad N A k (f x k)) (fun _ => true) N'.
  Proof.
    apply path_forall; intro x. apply path_iff_hprop.
    - intro e. apply (snd (sel_inter_iff _ _ _ x)). intros k lk _.
      exact (fst (cylinder_widen N N' le A (f x)) (fst (hA (f x)) e) k lk).
    - intro a. apply (snd (hA (f x))). apply (snd (cylinder_widen N N' le A (f x))).
      intros k lk. exact (fst (sel_inter_iff _ _ _ x) a k lk idpath).
  Qed.

  (** The sample_seq read at [pi] has the law of the sample_seq. *)
  Theorem law_permuted `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X Z : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      {H1 : Measurable Z} `{H2 : !IsSigmaAlgebra Z} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (z : nat -> X -> Z)
      (mz : forall k, IsMeasurableMap (z k)) (hi : IndependentSeq P z) (hl : IdenticalLaws P z)
      (U : (nat -> Z) -> HProp) (mU : is_measurable U)
    : P (preimage (permuted_seq z) U) = P (preimage (sample_seq z) U).
  Proof.
    refine (measure_unique_choice (pushforward (permuted_seq z) P) (pushforward (sample_seq z) P)
              IsFiniteCylinder measurable_finite_cylinder _ idpath U
              (generated_mono _ _ finite_of_cylinder U mU)).
    intros E [N [A [mA hA]]].
    unfold pushforward, preimage.
    rewrite (cylinder_preimage (permuted_seq z) E N A hA (N + N0)%nat _),
      (cylinder_preimage (sample_seq z) E N A hA (N + N0)%nat _).
    exact (prob_permuted_inter P z hi hl (pad N A) (measurable_pad N A mA) (N + N0)%nat _).
  Qed.

  (** So a measurable function of it has the same expectation. *)
  Theorem expectation_permuted `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X Z : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      {H1 : Measurable Z} `{H2 : !IsSigmaAlgebra Z} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (z : nat -> X -> Z)
      (mz : forall k, IsMeasurableMap (z k)) (hi : IndependentSeq P z) (hl : IdenticalLaws P z)
      (G : (nat -> Z) -> R) (mG : IsMeasurableMap G)
    : expectation P (fun x => G (permuted_seq z x)) = expectation P (fun x => G (sample_seq z x)).
  Proof.
    unfold expectation.
    rewrite <- (integral_pushforward (permuted_seq z) (pmeasure P) G),
      <- (integral_pushforward (sample_seq z) (pmeasure P) G).
    apply integral_agree. intros V mV.
    exact (ap of_real (law_permuted P z mz hi hl V mV)).
  Qed.

End Exchange.
