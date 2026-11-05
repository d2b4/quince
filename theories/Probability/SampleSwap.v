(** Swapping chosen points between the two halves of a sample. For a
    sample of [m + m] points and signs [s], [swap_halves m s] exchanges the
    places [k] and [m + k] for each [k < m] with [s k] true, and fixes
    every other place. It is an involution of the first [m + m] places
    fixing the rest, so for an independent sample with one law the
    swapped sample has the law of the sample
    ([SampleExchange.law_permuted]), and a measurable function of the
    sequence has the same expectation on both: the exchange step of
    symmetrisation.

    Original, following Shalev-Shwartz and Ben-David, Understanding
    Machine Learning (2014), authors' online copy: the proof of Theorem
    6.11, pp. 76-77, where swapping [z_i] with [z'_i] leaves the law of
    the two samples unchanged.

    Contents:
    1. The swap and its cases
    2. The swap is an involution of the first [m + m] places
    3. Exchange

    Layer: Probability.
    Dependencies: SampleExchange, Independence, IndependentSample, LebesgueExpectation,
    ProbabilityMeasure; Measure SigmaAlgebra, MeasurableMap, Borel,
    SequenceSigma; Reals Axioms; Hierarchy Operations, Notations,
    Projective; HoTT Basics, Types, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Projective.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel SequenceSigma.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence IndependentSample
  SampleExchange.

Local Open Scope hierarchy_scope.
#[local] Existing Instance measurable_R.

(** * 1. The swap and its cases *)

(** Exchange [k] and [m + k] where [s k] holds, for [k < m]. *)
Definition swap_halves (m : nat) (s : nat -> Bool) (k : nat) : nat
  := match dec (k < m)%nat with
     | inl _ => if s k then (m + k)%nat else k
     | inr _ => match dec (k < m + m)%nat with
                | inl _ => if s (k - m)%nat then (k - m)%nat else k
                | inr _ => k
                end
     end.

Example swap_halves_first : swap_halves 2 (fun _ => true) 1%nat = 3%nat := idpath.

Section Cases.

  Context (m : nat) (s : nat -> Bool).

  Lemma swap_halves_lo (k : nat) (lk : (k < m)%nat)
    : swap_halves m s k = if s k then (m + k)%nat else k.
  Proof.
    unfold swap_halves. destruct (dec (k < m)%nat) as [_ | n]; [reflexivity | elim (n lk)].
  Qed.

  Lemma swap_halves_hi (k : nat) (nk : ~ (k < m)%nat) (lk : (k < m + m)%nat)
    : swap_halves m s k = if s (k - m)%nat then (k - m)%nat else k.
  Proof.
    unfold swap_halves. destruct (dec (k < m)%nat) as [l | _]; [elim (nk l) |].
    destruct (dec (k < m + m)%nat) as [_ | n]; [reflexivity | elim (n lk)].
  Qed.

  Lemma swap_halves_out (k : nat) (nk : ~ (k < m + m)%nat) : swap_halves m s k = k.
  Proof.
    unfold swap_halves. destruct (dec (k < m)%nat) as [l | _].
    - elim (nk (lt_lt_leq_trans l (leq_add_r m m))).
    - destruct (dec (k < m + m)%nat) as [l | _]; [elim (nk l) | reflexivity].
  Qed.

End Cases.

(** * 2. The swap is an involution of the first [m + m] places *)

Section Involution.

  Context (m : nat) (s : nat -> Bool).

  Lemma not_lt_add (k : nat) : ~ (m + k < m)%nat.
  Proof.
    intro l. exact (lt_irrefl m (lt_leq_lt_trans (leq_add_r m k) l)).
  Qed.

  Lemma swap_halves_below (k : nat) (lk : (k < m + m)%nat) : (swap_halves m s k < m + m)%nat.
  Proof.
    destruct (dec (k < m)%nat) as [l | n].
    - rewrite (swap_halves_lo m s k l). destruct (s k); [| exact lk].
      exact (nat_add_l_strictly_monotone m l).
    - rewrite (swap_halves_hi m s k n lk). destruct (s (k - m)%nat); [| exact lk].
      exact (lt_lt_leq_trans (lt_moveR_nV m (fst geq_iff_not_lt n) lk) (leq_add_r m m)).
  Qed.

  Lemma swap_halves_flip (k : nat) : swap_halves m s (swap_halves m s k) = k.
  Proof.
    destruct (dec (k < m + m)%nat) as [lk | nk].
    2: rewrite (swap_halves_out m s k nk); exact (swap_halves_out m s k nk).
    destruct (dec (k < m)%nat) as [l | n].
    - rewrite (swap_halves_lo m s k l).
      refine ((fun b (sk : s k = b) => _) (s k) idpath). rewrite sk. destruct b.
      + rewrite (swap_halves_hi m s (m + k) (not_lt_add k) (nat_add_l_strictly_monotone m l)).
        rewrite (nat_add_sub_cancel_l k m), sk. reflexivity.
      + rewrite (swap_halves_lo m s k l), sk. reflexivity.
    - rewrite (swap_halves_hi m s k n lk).
      refine ((fun b (sk : s (k - m)%nat = b) => _) (s (k - m)%nat) idpath). rewrite sk.
      destruct b.
      + pose proof (lt_moveR_nV m (fst geq_iff_not_lt n) lk) as l.
        rewrite (swap_halves_lo m s _ l), sk. exact (nat_add_sub_r_cancel (fst geq_iff_not_lt n)).
      + rewrite (swap_halves_hi m s k n lk), sk. reflexivity.
  Qed.

End Involution.

(** * 3. Exchange *)

Section Exchange.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X Z : Type}
    `{IsSigmaAlgebra X} `{IsSigmaAlgebra Z} (P : (X -> HProp) -> R)
    `{!IsProbabilityMeasure P} (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k))
    (hi : IndependentSeq P z) (hl : IdenticalLaws P z).

  #[local] Existing Instance measurable_seq.

  (** Swapping the points [k] and [m + k] chosen by [s] leaves the
      expectation of a measurable function of the sample unchanged. *)
  Theorem exchange (m : nat) (s : nat -> Bool) (G : (nat -> Z) -> R) (mG : IsMeasurableMap G)
    : expectation P (fun x => G (fun k => z (swap_halves m s k) x))
      = expectation P (fun x => G (fun k => z k x)).
  Proof.
    exact (expectation_permuted P z mz hi hl (swap_halves m s) (m + m)%nat (swap_halves_below m s)
             (swap_halves_out m s) (swap_halves_flip m s) G mG).
  Qed.

End Exchange.
