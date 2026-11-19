(** Countable sums of measures. For measures [m i] on [X], the set
    function [U ↦ Σᵢ m i U] is a measure ([ismeasure_sum]): over a
    disjoint sequence its partial sums are [Σᵢ] of the partial sums of
    each [m i], increasing, and a series of increasing sequences has
    the supremum of its terms' suprema ([sup_seq_esum]). Integrating a
    simple representation against the sum is summing its integrals, so
    by the simple approximants [∫ f d(Σ m) = Σᵢ ∫ f dmᵢ] for measurable
    [f : X -> [0, ∞]] ([lintegral_measure_sum]). A function integrable
    against the sum is integrable against each term, and two such
    functions with equal integrals against every term have equal
    integrals against the sum ([integral_measure_sum_eq]). A set null
    for the sum is null for each term. Examples: the sum's value on
    [∅], and the sum of zero measures.

    Original; it extends Measure/MeasurePlus from two terms to a
    sequence.

    Contents:
    1. Series of increasing sequences
    2. The sum of a sequence of measures
    3. Integrals against the sum
    4. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Orders RangeSum HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap ExtendedReal ExtendedSup
  ExtendedSeries ExtendedScaling Measure SimpleFunction SimpleIntegral SimpleStandard Integral
  IntegralAdditive IntegralScaling Integrable MeasurableExtended Borel SemiringSubadditive
  RadonNikodym.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_R.

(** * 1. Series of increasing sequences *)

Section Series.

  Context `{Funext}.

  Lemma sup_seq_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      : sup_seq (fun _ : nat => 0 : ennreal) = 0.
  Proof. apply le_zero_eq. apply sup_seq_le. intros _. exact (zero_le 0). Qed.

  Lemma esum_mult_l `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : nonneg_real) (u : nat -> ennreal)
    : esum (fun i => inl c * u i) = inl c * esum u.
  Proof.
    unfold esum. rewrite <- sup_seq_mult_l. apply ap. apply path_forall. intros n.
    exact (sum_range_ennreal_mult_l _ _ n).
  Qed.

  Lemma esum_term_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : nat -> ennreal) (i : nat) : u i ≤ esum u.
  Proof.
    refine (Overture.transitivity _ (le_esum u (S i))).
    change (u i ≤ sum_range u i + u i).
    rewrite ennreal_plus_comm. exact (ennreal_le_plus_r _ _).
  Qed.

  (** A finite sum of suprema of increasing sequences is the supremum
      of the finite sums. *)
  Lemma sum_range_sup_seq `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : nat -> nat -> ennreal) (inc : forall n i, a n i ≤ a (S n) i)
    (N : nat)
    : sum_range (fun i => sup_seq (fun n => a n i)) N = sup_seq (fun n => sum_range (a n) N).
  Proof.
    induction N as [| N IH]; [exact sup_seq_zero^ |].
    change (sum_range (fun i => sup_seq (fun n => a n i)) N + sup_seq (fun n => a n N)
            = sup_seq (fun n => sum_range (a n) N + a n N)).
    rewrite IH. symmetry.
    exact (sup_seq_plus _ _ (fun n => sum_range_mono _ _ (fun i => inc n i) N) (fun n => inc n N)).
  Qed.

  (** The supremum of series whose terms increase is the series of the
      terms' suprema. *)
  Theorem sup_seq_esum `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : nat -> nat -> ennreal) (inc : forall n i, a n i ≤ a (S n) i)
    : sup_seq (fun n => esum (a n)) = esum (fun i => sup_seq (fun n => a n i)).
  Proof.
    apply (antisymmetry (≤)).
    - apply sup_seq_le. intros n. apply esum_mono. intros i. exact (le_sup_seq (fun n => a n i) n).
    - apply esum_le. intros N. rewrite (sum_range_sup_seq a inc N).
      apply sup_seq_mono. intros n. exact (le_esum (a n) N).
  Qed.

End Series.

(** * 2. The sum of a sequence of measures *)

Definition measure_sum `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} (m : nat -> (X -> HProp) -> ennreal)
  (U : X -> HProp) : ennreal
  := esum (fun i => m i U).

Lemma srep_integral_measure_sum `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} {X : Type}
  (m : nat -> (X -> HProp) -> ennreal) (l : srep X)
  : srep_integral (measure_sum m) l = esum (fun i => srep_integral (m i) l).
Proof.
  induction l as [| [c A] l IH]; [exact esum_zero^ |].
  unfold srep_integral in *. cbn [srep_integral_on]. rewrite IH. unfold measure_sum.
  rewrite <- esum_mult_l. exact (esum_plus _ _)^.
Qed.

Section MeasureSum.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (m : nat -> (X -> HProp) -> ennreal).

  Global Instance ismeasure_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H0 : forall i, IsMeasure (m i)} : IsMeasure (measure_sum m).
  Proof.
    snapply Build_IsMeasure.
    - unfold measure_sum. refine (_ @ esum_zero). apply ap. apply path_forall. intros i.
      exact emeasure_bot.
    - intros U mU dU. unfold measure_sum.
      assert (e : esum (fun i => m i (sup U))
                  = sup_seq (fun N => sum_range (fun n => esum (fun i => m i (U n))) N)).
      { rewrite (path_forall _ _ (fun N => (esum_sum_range (fun n i => m i (U n)) N)^)).
        refine (_ @ (sup_seq_esum (fun N i => sum_range (fun n => m i (U n)) N)
                       (fun N i => sum_range_increasing _ N))^).
        apply ap. apply path_forall. intros i.
        exact (sup_seq_of_is_sup _ _ (emeasure_sigma_additive U mU dU))^. }
      rewrite e. exact (sup_exists _).2.
  Qed.

  Lemma measure_sum_term_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : nat) (U : X -> HProp) : m i U ≤ measure_sum m U.
  Proof. exact (esum_term_le (fun j => m j U) i). Qed.

  Lemma abs_cont_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : nat) : abs_cont (m i) (measure_sum m).
  Proof.
    intros U mU z. apply le_zero_eq. rewrite <- z. exact (measure_sum_term_le i U).
  Qed.

  (** * 3. Integrals against the sum *)

  Theorem lintegral_measure_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H0 : forall i, IsMeasure (m i)} (f : X -> ennreal) `{!IsMeasurableMap f}
    : lintegral (measure_sum m) f = esum (fun i => lintegral (m i) f).
  Proof.
    assert (inc : forall n i, lintegral (m i) (fun x => of_real (approx (f x) n))
                              ≤ lintegral (m i) (fun x => of_real (approx (f x) n.+1))).
    { intros n i. apply lintegral_mono. intros x. exact (of_real_le _ _ (approx_succ (f x) n)). }
    rewrite (lintegral_approx (measure_sum m) f),
      (path_forall _ _ (fun i => lintegral_approx (m i) f)), <- (sup_seq_esum _ inc).
    apply ap. apply path_forall. intros n.
    pose proof (simple_srep (fun x => approx (f x) n)) as r. strip_truncations.
    destruct r as [l [ml el]].
    rewrite <- (lintegral_ext (measure_sum m) _ _ el),
      (path_forall _ _ (fun i => (lintegral_ext (m i) _ _ el)^)),
      (lintegral_srep (measure_sum m) l ml),
      (path_forall _ _ (fun i => lintegral_srep (m i) l ml)).
    apply srep_integral_measure_sum.
  Qed.

  Lemma lintegral_sum_term_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H0 : forall i, IsMeasure (m i)} (i : nat) (f : X -> ennreal) `{!IsMeasurableMap f}
    : lintegral (m i) f ≤ lintegral (measure_sum m) f.
  Proof.
    rewrite (lintegral_measure_sum f). exact (esum_term_le (fun j => lintegral (m j) f) i).
  Qed.

  Lemma integrable_sum_term `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H0 : forall i, IsMeasure (m i)} (i : nat) (f : X -> R) `{!IsIntegrable (measure_sum m) f}
    : IsIntegrable (m i) f.
  Proof.
    split; [exact (integrable_measurable (measure_sum m) (f := f)) |].
    pose proof (integrable_measurable (measure_sum m) (f := f)).
    exact (finite_le _ _ (lintegral_sum_term_le i (fun x => of_real (Rabs (f x))))
             (integrable_finite (measure_sum m) (f := f))).
  Qed.

  (** Functions integrable against the sum, with equal integrals
      against every term, have equal integrals against the sum: for
      each term the positive part of one and the negative part of the
      other sum to the same value in [[0, ∞]], and so do the series. *)
  Theorem integral_measure_sum_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H0 : forall i, IsMeasure (m i)} (f g : X -> R) `{!IsIntegrable (measure_sum m) f}
    `{!IsIntegrable (measure_sum m) g} (e : forall i, integral (m i) f = integral (m i) g)
    : integral (measure_sum m) f = integral (measure_sum m) g.
  Proof.
    pose proof (integrable_measurable (measure_sum m) (f := f)).
    pose proof (integrable_measurable (measure_sum m) (f := g)).
    assert (term : forall i, lintegral (m i) (fun x => of_real (f x))
                               + lintegral (m i) (fun x => of_real (- g x))
                             = lintegral (m i) (fun x => of_real (g x))
                               + lintegral (m i) (fun x => of_real (- f x))).
    { intros i. pose proof (integrable_sum_term i f). pose proof (integrable_sum_term i g).
      pose proof (e i) as ei. unfold integral in ei.
      rewrite <- (of_real_to_real _ (integrable_pos (m i) f)),
        <- (of_real_to_real _ (integrable_neg (m i) g)),
        <- (of_real_to_real _ (integrable_pos (m i) g)),
        <- (of_real_to_real _ (integrable_neg (m i) f)),
        <- !of_real_plus by exact (to_real_nonneg _).
      apply ap. linarith. }
    pose proof (ap esum (path_forall _ _ term)) as s. cbn beta in s. rewrite !esum_plus in s.
    rewrite <- (lintegral_measure_sum (fun x => of_real (f x))),
      <- (lintegral_measure_sum (fun x => of_real (- g x))),
      <- (lintegral_measure_sum (fun x => of_real (g x))),
      <- (lintegral_measure_sum (fun x => of_real (- f x))) in s.
    pose proof (ap to_real s) as r.
    rewrite
      (to_real_plus _ _ (integrable_pos (measure_sum m) f) (integrable_neg (measure_sum m) g)),
      (to_real_plus _ _ (integrable_pos (measure_sum m) g) (integrable_neg (measure_sum m) f)) in r.
    unfold integral. linarith.
  Qed.

End MeasureSum.

(** * 4. Examples *)

Example measure_sum_bot `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  `{!IsSigmaAlgebra X} (m : nat -> (X -> HProp) -> ennreal) `{forall i, IsMeasure (m i)}
  : measure_sum m ⊥ = 0
  := emeasure_bot (mu := measure_sum m).

Example measure_sum_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} (U : X -> HProp)
  : measure_sum (fun _ _ => 0) U = 0
  := esum_zero.
