(** The sum of two measures. For measures [mu] and [nu] on [X], the set
    function [U ↦ mu U + nu U] is a measure: the partial sums over a
    disjoint sequence are sums of two increasing partial sums, whose
    supremum is the sum of the suprema ([sup_seq_plus]). Integrating a
    simple representation against it is integrating against each, so
    by the simple approximants [∫ f d(mu + nu) = ∫ f dmu + ∫ f dnu] for
    measurable [f : X -> [0, ∞]]; a function integrable against the sum
    is integrable against each, with the sum of the two integrals, and
    a set null for the sum is null for each. Examples: the sum's value
    on [∅], and the sum with the zero measure.

    Original; Axler, *Measure, Integration & Real Analysis* (GTM 282,
    2020, author's PDF dated 2026-06-12), the measure [ν + μ] of the
    proof of 9.36, p. 272, for the statements.

    Contents:
    1. Sums in [[0, ∞]]
    2. The sum of two measures
    3. Integrals against the sum
    4. Examples

    Layer: Measure.
    Dependencies: AlmostEverywhere, MeasurableExtended, Borel, Integrable, IntegralScaling,
    IntegralAdditive, Integral, SimpleStandard, SimpleIntegral,
    SimpleFunction, Measure, MeasurableMap, ExtendedSup, ExtendedSeries,
    ExtendedReal, SigmaAlgebra; Reals Axioms, Derived, Ring, Abs; Hierarchy Operations,
    Notations, RangeSum, HPropLattice, Subsets, List; HoTT Basics, Types, Truncations,
    ExcludedMiddle; Stdlib Setoid, Morphisms, Ring (for [ring_paths]).

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations RangeSum HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived Ring Abs.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap ExtendedReal ExtendedSup
  ExtendedSeries Measure SimpleFunction SimpleIntegral SimpleStandard Integral
  IntegralAdditive IntegralScaling Integrable AlmostEverywhere MeasurableExtended Borel.
From Stdlib Require Import Setoid Morphisms Ring.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_R.

(** * 1. Sums in [[0, ∞]] *)

Lemma ennreal_plus_swap (a b c d : ennreal) : (a + b) + (c + d) = (a + c) + (b + d).
Proof.
  rewrite <- !ennreal_plus_assoc. apply ap. rewrite !ennreal_plus_assoc.
  apply (ap (fun w => w + d)). apply ennreal_plus_comm.
Qed.

Lemma sum_range_ennreal_plus (u v : nat -> ennreal) (k : nat)
  : sum_range (fun n => u n + v n) k = sum_range u k + sum_range v k.
Proof.
  induction k as [| k IH]; [exact (ennreal_plus_zero_l 0)^ |].
  change (sum_range (fun n => u n + v n) k + (u k + v k)
          = (sum_range u k + u k) + (sum_range v k + v k)).
  rewrite IH. apply ennreal_plus_swap.
Qed.

Lemma ennreal_plus_eq_zero_l (a b : ennreal) (e : a + b = 0) : a = 0.
Proof. apply le_zero_eq. rewrite <- e. exact (ennreal_le_plus_r a b). Qed.

Lemma ennreal_plus_eq_zero_r (a b : ennreal) (e : a + b = 0) : b = 0.
Proof. rewrite ennreal_plus_comm in e. exact (ennreal_plus_eq_zero_l b a e). Qed.

(** * 2. The sum of two measures *)

Definition measure_plus {X : Type} (mu nu : (X -> HProp) -> ennreal) (U : X -> HProp) : ennreal
  := mu U + nu U.

Lemma srep_integral_measure_plus {X : Type} (mu nu : (X -> HProp) -> ennreal) (l : srep X)
  : srep_integral (measure_plus mu nu) l = srep_integral mu l + srep_integral nu l.
Proof.
  induction l as [| [c A] l IH]; [exact (ennreal_plus_zero_l 0)^ |].
  unfold srep_integral in *. cbn [srep_integral_on]. rewrite IH. unfold measure_plus.
  rewrite ennreal_mult_plus_distr_l. apply ennreal_plus_swap.
Qed.

Section MeasurePlus.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu nu : (X -> HProp) -> ennreal) `{!IsMeasure mu} `{!IsMeasure nu}.

  Global Instance ismeasure_plus : IsMeasure (measure_plus mu nu).
  Proof.
    snapply Build_IsMeasure.
    - unfold measure_plus. rewrite !emeasure_bot. exact (ennreal_plus_zero_l 0).
    - intros U mU dU. unfold measure_plus.
      rewrite <- (sup_seq_of_is_sup _ _ (emeasure_sigma_additive (mu := mu) U mU dU)),
        <- (sup_seq_of_is_sup _ _ (emeasure_sigma_additive (mu := nu) U mU dU)),
        <- (sup_seq_plus _ _ (sum_range_increasing _) (sum_range_increasing _)).
      refine (transport (fun u => is_sup u _)
                (path_forall _ _ (fun k => (sum_range_ennreal_plus _ _ k)^)) _).
      exact (sup_exists _).2.
  Qed.

  Lemma measure_plus_finite (hmu : mu ⊤ <> infty) (hnu : nu ⊤ <> infty)
    : measure_plus mu nu ⊤ <> infty.
  Proof. exact (finite_plus _ _ hmu hnu). Qed.

  (** * 3. Integrals against the sum *)

  Theorem lintegral_measure_plus (f : X -> ennreal) `{!IsMeasurableMap f}
    : lintegral (measure_plus mu nu) f = lintegral mu f + lintegral nu f.
  Proof.
    assert (inc : forall (m : (X -> HProp) -> ennreal) n,
               lintegral m (fun x => of_real (approx (f x) n))
               ≤ lintegral m (fun x => of_real (approx (f x) n.+1))).
    { intros m n. apply lintegral_mono. intros x. exact (of_real_le _ _ (approx_succ (f x) n)). }
    rewrite (lintegral_approx (measure_plus mu nu) f), (lintegral_approx mu f),
      (lintegral_approx nu f), <- (sup_seq_plus _ _ (inc mu) (inc nu)).
    apply ap. apply path_forall. intros n.
    pose proof (simple_srep (fun x => approx (f x) n)) as r. strip_truncations.
    destruct r as [l [ml el]].
    rewrite <- (lintegral_ext (measure_plus mu nu) _ _ el), <- (lintegral_ext mu _ _ el),
      <- (lintegral_ext nu _ _ el), (lintegral_srep (measure_plus mu nu) l ml),
      (lintegral_srep mu l ml), (lintegral_srep nu l ml).
    apply srep_integral_measure_plus.
  Qed.

  Lemma integrable_plus_l (f : X -> R) `{!IsIntegrable (measure_plus mu nu) f}
    : IsIntegrable mu f.
  Proof.
    split; [exact (integrable_measurable (measure_plus mu nu) (f := f)) |].
    pose proof (integrable_finite (measure_plus mu nu) (f := f)) as h.
    rewrite (lintegral_measure_plus (fun x => of_real (Rabs (f x)))) in h.
    exact (finite_plus_l _ _ h).
  Qed.

  Lemma integrable_plus_r (f : X -> R) `{!IsIntegrable (measure_plus mu nu) f}
    : IsIntegrable nu f.
  Proof.
    split; [exact (integrable_measurable (measure_plus mu nu) (f := f)) |].
    pose proof (integrable_finite (measure_plus mu nu) (f := f)) as h.
    rewrite (lintegral_measure_plus (fun x => of_real (Rabs (f x)))) in h.
    rewrite ennreal_plus_comm in h.
    exact (finite_plus_l _ _ h).
  Qed.

  Theorem integral_measure_plus (f : X -> R) `{!IsIntegrable (measure_plus mu nu) f}
    : integral (measure_plus mu nu) f = integral mu f + integral nu f.
  Proof.
    pose proof (integrable_plus_l f). pose proof (integrable_plus_r f).
    unfold integral.
    rewrite (lintegral_measure_plus (fun x => of_real (f x))),
      (lintegral_measure_plus (fun x => of_real (- f x))),
      (to_real_plus _ _ (integrable_pos mu f) (integrable_pos nu f)),
      (to_real_plus _ _ (integrable_neg mu f) (integrable_neg nu f)).
    ring_paths.
  Qed.

  Lemma ae_plus_l (P : X -> Type) (a : ae (measure_plus mu nu) P) : ae mu P.
  Proof.
    exact {| ae_null := ae_null a; ae_measurable := ae_measurable a;
             ae_zero := ennreal_plus_eq_zero_l _ _ (ae_zero a); ae_holds := ae_holds a |}.
  Qed.

  Lemma ae_plus_r (P : X -> Type) (a : ae (measure_plus mu nu) P) : ae nu P.
  Proof.
    exact {| ae_null := ae_null a; ae_measurable := ae_measurable a;
             ae_zero := ennreal_plus_eq_zero_r _ _ (ae_zero a); ae_holds := ae_holds a |}.
  Qed.

End MeasurePlus.

(** * 4. Examples *)

Example measure_plus_bot `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X}
  `{!IsSigmaAlgebra X} (mu nu : (X -> HProp) -> ennreal) `{!IsMeasure mu} `{!IsMeasure nu}
  : measure_plus mu nu ⊥ = 0
  := emeasure_bot (mu := measure_plus mu nu).

Example measure_plus_zero {X : Type} (mu : (X -> HProp) -> ennreal) (U : X -> HProp)
  : measure_plus mu (fun _ => 0) U = mu U + 0
  := idpath.
