(** The Carathéodory extension from a semiring of sets: a pre-measure
    [μ₀] on a semiring [C] that is countably subadditive on it extends
    to a measure on the σ-algebra [C] generates, equal to [μ₀] on [C].
    The extension is [HahnKolmogorov]'s outer measure of covers by
    members, [hk_outer C μ₀], an outer measure since [C] holds [⊥]
    ([isoutermeasure_hk_outer_of]). A member [E] is Carathéodory
    measurable: a member [U] of a cover is the disjoint union of
    [U ⊓ E] and the pieces of [U \ E], so
    [hk_outer (U ⊓ E) + hk_outer (U \ E) ≤ μ₀ U]. This needs only the
    pre-measure law; the agreement [hk_outer E = μ₀ E] needs countable
    subadditivity ([semiring_cover_le]).

    Original, following Durrett, *Probability: Theory and Examples*
    (5th edition, version of 11 January 2019), Theorem 1.1.9, p. 5,
    read on the rendered page. Durrett's is for a semialgebra and asks
    of [μ] only finite additivity and subadditivity over countable
    disjoint unions, from which appendix A.1, p. 456, proves countable
    additivity; here [μ₀] is a pre-measure, countably additive, and only
    the extension to the generated σ-algebra is proved.
    Measure/SemialgebraExtension proves Durrett's theorem from his two
    conditions, with its uniqueness on the algebra of finite disjoint
    unions and, when σ-finite, on the σ-algebra. Mathlib's
    [AddContent.isCaratheodory_inducedOuterMeasure_of_mem],
    [AddContent.inducedOuterMeasure_eq] and
    [AddContent.measureCaratheodory] (Apache-2.0, commit [56a00585])
    for the statements, which take a finitely additive content where
    [μ₀] here is countably additive, since the pieces of a difference
    form a sequence; the proofs are written here, through
    [HahnKolmogorov]'s covers. Countable choice ([HasTrChoice 0 nat])
    enters through [hk_outer]'s countable subadditivity.

    Contents:
    1. Members of the semiring
    2. The semiring is Carathéodory measurable
    3. The extension

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Projective HPropLattice
  CompleteLattice Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra FiniteMeasure ExtendedReal ExtendedSup
  ExtendedSeries Measure SigmaGenerated Caratheodory CaratheodoryMeasure SetAlgebra
  HahnKolmogorov SetSemiring.

Local Open Scope hierarchy_scope.

Section SemiringExtension.

  Context {X : Type} (C : (X -> HProp) -> Type) `{!IsSetSemiring C} (mu0 : (X -> HProp) -> ennreal).

  Local Notation nu := (hk_outer C mu0).

  (** * 1. Members of the semiring *)

  (** A member is covered by [E, ⊥, ⊥, ...]. *)
  Lemma hk_outer_semiring_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsPreMeasure0 : !IsPreMeasure C mu0} (E : X -> HProp) (sE : C E) : nu E ≤ mu0 E.
  Proof.
    refine (transitivity (hk_outer_le_cover C mu0 E (seq_two E ⊥)
                            (fun n => _, fun x u => tr (0%nat; u))) _).
    - destruct n as [| [| n]]; [exact sE | exact setsemi_bot | exact setsemi_bot].
    - rewrite (esum_eventually_zero _ 1).
      + exact (transport (fun w => w ≤ _) (ennreal_plus_zero_l _)^ (reflexivity _)).
      + intros [| [| n]] p; [destruct (not_lt_zero_r _ p) | exact premeasure_bot | exact premeasure_bot].
  Qed.

  Example hk_outer_semiring_bot `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsPreMeasure0 : !IsPreMeasure C mu0} : nu ⊥ ≤ 0
    := transport (fun w => nu ⊥ ≤ w) premeasure_bot (hk_outer_semiring_le ⊥ setsemi_bot).

  Context `{HasTrChoice 0 nat}.

  Local Instance isoutermeasure_hk_outer_semiring `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsPreMeasure0 : !IsPreMeasure C mu0} : IsOuterMeasure nu
    := isoutermeasure_hk_outer_of C mu0 setsemi_hprop setsemi_bot premeasure_bot.

  (** * 2. The semiring is Carathéodory measurable *)

  (** A member [U] splits along a member [E] within [μ₀ U]. *)
  Lemma hk_outer_split_member `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsPreMeasure0 : !IsPreMeasure C mu0} (U E : X -> HProp) (sU : C U) (sE : C E)
    : nu (U ⊓ E) + nu (U ⊓ complement E) ≤ mu0 U.
  Proof.
    refine (Trunc_rec (fun D => _) (setsemi_diff U E sU sE)). destruct D as [D d].
    rewrite (premeasure_split_seq C mu0 U E sU sE D d).
    refine (ennreal_plus_le_compat _ _ _ _ (hk_outer_semiring_le _ (setsemi_meet U E sU sE)) _).
    refine (hk_outer_le_cover C mu0 _ D (fst (fst d), fun x w => snd (snd d x) w)).
  Qed.

  Lemma hk_outer_le_esum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsPreMeasure0 : !IsPreMeasure C mu0}
      (U : nat -> X -> HProp) : nu (sup U) ≤ esum (fun n => nu (U n)).
  Proof. exact (outer_sigma_subadditive U _ (le_esum _)). Qed.

  Theorem caratheodory_of_semiring `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsPreMeasure0 : !IsPreMeasure C mu0} (E : X -> HProp) (sE : C E) : caratheodory nu E.
  Proof.
    refine (caratheodory_of_ge nu E _). intro T.
    assert (cases : (nu T <> infty) + (nu T = infty)).
    { destruct (nu T) as [x | []]; [exact (inl (inl_ne_inr _ _)) | exact (inr idpath)]. }
    destruct cases as [fT | iT]; [| rewrite iT; exact (le_infty _)].
    apply ennreal_le_of_le_plus_eps; [exact fT |]. intros eps pe.
    refine (Trunc_rec (fun w => _) (hk_outer_approx C mu0 T fT eps pe)). destruct w as [F [c l]].
    assert (cov : forall B : X -> HProp, subset (T ⊓ B) (sup (fun n => F n ⊓ B))).
    { intros B x [t b]. pose proof (snd c x t) as w. strip_truncations. exact (tr (w.1; (w.2, b))). }
    refine (transitivity (ennreal_plus_le_compat _ _ _ _
              (transitivity (outer_mono _ _ (cov E)) (hk_outer_le_esum _))
              (transitivity (outer_mono _ _ (cov (complement E))) (hk_outer_le_esum _)))
              (transitivity _ l)).
    rewrite <- esum_plus. apply esum_mono. intro n.
    exact (hk_outer_split_member (F n) E (fst c n) sE).
  Qed.

  (** * 3. The extension *)

  Theorem hk_outer_semiring `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsPreMeasure0 : !IsPreMeasure C mu0} (sub : SigmaSubadditive C mu0)
      (E : X -> HProp) (sE : C E) : nu E = mu0 E.
  Proof.
    apply (antisymmetry (≤)); [exact (hk_outer_semiring_le E sE) |].
    apply le_hk_outer. intros F [sF c]. exact (semiring_cover_le C mu0 sub E sE F sF c).
  Qed.

  Theorem semiring_extension `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsPreMeasure0 : !IsPreMeasure C mu0} (sub : SigmaSubadditive C mu0)
    : (IsMeasure (X := X) (H := (caratheodory nu)) nu
       * (forall E, C E -> caratheodory nu E * (nu E = mu0 E)))%type.
  Proof.
    exact (ismeasure_caratheodory nu,
           fun E sE => (caratheodory_of_semiring E sE, (hk_outer_semiring sub) E sE)).
  Qed.

  Corollary caratheodory_semiring_generated `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsPreMeasure0 : !IsPreMeasure C mu0} (E : X -> HProp) (g : measurable_generated C E)
    : caratheodory nu E.
  Proof.
    exact (@generated_least X C (caratheodory nu) (issigmaalgebra_caratheodory nu)
             caratheodory_of_semiring E g).
  Qed.

  (** The measure on the σ-algebra [C] generates. *)
  Corollary ismeasure_hk_semiring_generated `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsPreMeasure0 : !IsPreMeasure C mu0}
      : IsMeasure (X := X) (H := (measurable_generated C)) nu.
  Proof.
    exact (ismeasure_sub (caratheodory nu) (measurable_generated C) nu
             caratheodory_semiring_generated (ismeasure_caratheodory nu)).
  Qed.

End SemiringExtension.
