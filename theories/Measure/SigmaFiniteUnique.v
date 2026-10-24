(** Uniqueness of σ-finite measures by a π-system. Two [[0, ∞]]-valued
    measures agree on every measurable set when they agree on a
    π-system [C] that generates the σ-algebra and holds an increasing
    sequence [T_k] covering the space, each [T_k] of finite measure.
    Restricted to [T_k], both measures are finite, and they agree on
    [C], since [U ⊓ T_k] is in [C] for [U] in [C]; so they agree on the
    measurable sets by Dynkin's theorem in Measure/MeasureUnique, read
    through [to_real]. Both measures are the suprema of their
    restrictions ([emeasure_sup_restrict]). This is the argument of
    [ProductSigmaUnique.prod_measure_unique_sf] for any π-system.

    Original; Tao, *An Introduction to Measure Theory* (2011),
    Example 1.7.13, for the use: a measure on [R]ⁿ fixed by its values
    on boxes.

    Contents:
    1. Uniqueness

    Layer: Measure.
    Dependencies: SigmaAlgebra, SigmaGenerated, PiLambda, FiniteMeasure,
    ExtendedReal, ExtendedSeries, Measure, IntegralScaling,
    ExtendedToReal, MeasureUnique, SigmaFinite; Reals Axioms; Hierarchy
    Operations, Notations, HPropLattice, Subsets, Projective; HoTT
    Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets Projective.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated PiLambda FiniteMeasure ExtendedReal
  ExtendedSeries Measure IntegralScaling ExtendedToReal MeasureUnique SigmaFinite.

Local Open Scope hierarchy_scope.

Section SigmaFiniteUnique.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}.

  (** * 1. Uniqueness *)

  (** Two measures finite on [T_k] and agreeing there agree on its subsets. *)
  Lemma restrict_unique `{HasTrChoice 0 nat} (C : (X -> HProp) -> Type) `{!IsPiSystem C}
    (hC : forall U, C U -> is_measurable U)
    (mu nu : (X -> HProp) -> ennreal) `{!IsMeasure mu} `{!IsMeasure nu}
    (agree : forall U, C U -> mu U = nu U)
    (S : X -> HProp) (cS : C S) (fin : mu S <> infty)
    (U : X -> HProp) (g : measurable_generated C U) (mU : is_measurable U)
    : restrict mu S U = restrict nu S U.
  Proof.
    pose proof (hC S cS) as mS.
    pose proof (ismeasure_restrict mu S mS). pose proof (ismeasure_restrict nu S mS).
    assert (finS : nu S <> infty) by (rewrite <- (agree S cS); exact fin).
    pose proof (restrict_finite mu S mS fin) as hm.
    pose proof (restrict_finite nu S mS finS) as hn.
    pose proof (isfinitemeasure_to_real_measurable (restrict mu S) hm).
    pose proof (isfinitemeasure_to_real_measurable (restrict nu S) hn).
    assert (hCr : forall V, C V -> to_real (restrict mu S V) = to_real (restrict nu S V)).
    { intros V cV. apply ap. exact (agree _ (pi_meet V S cV cS)). }
    assert (htop : to_real (restrict mu S ⊤) = to_real (restrict nu S ⊤)).
    { apply ap. unfold restrict.
      assert (p : ⊤ ⊓ S = S) by (apply path_subset; intros x w; [exact (snd w) | exact (tt, w)]).
      rewrite p. exact (agree S cS). }
    refine ((of_real_to_real _ (hm U mU))^ @ _ @ of_real_to_real _ (hn U mU)).
    exact (ap of_real (measure_unique_choice (fun V => to_real (restrict mu S V))
                         (fun V => to_real (restrict nu S V)) C hC hCr htop U g)).
  Qed.

  Theorem measure_unique_sf `{HasTrChoice 0 nat} (C : (X -> HProp) -> Type) `{!IsPiSystem C}
    (hC : forall U, C U -> is_measurable U)
    (hgen : forall U, is_measurable U -> measurable_generated C U)
    (mu nu : (X -> HProp) -> ennreal) `{!IsMeasure mu} `{!IsMeasure nu}
    (T : nat -> X -> HProp) (cT : forall k, C (T k)) (inc : forall k, subset (T k) (T (S k)))
    (cover : forall x, merely {k : nat & T k x}) (fin : forall k, mu (T k) <> infty)
    (agree : forall U, C U -> mu U = nu U)
    (U : X -> HProp) (mU : is_measurable U)
    : mu U = nu U.
  Proof.
    pose proof (fun k => hC _ (cT k)) as mT.
    rewrite (emeasure_sup_restrict mu T mT inc cover U mU).
    rewrite (emeasure_sup_restrict nu T mT inc cover U mU).
    apply ap. apply path_forall. intros k.
    exact (restrict_unique C hC mu nu agree (T k) (cT k) (fin k) U (hgen U mU) mU).
  Qed.

End SigmaFiniteUnique.
