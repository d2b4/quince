(** The Lebesgue decomposition and the Radon–Nikodym theorem for a
    σ-finite measure. For a σ-finite [mu] and a finite [nu] on [X],
    [SigmaFiniteWeight] gives a weight [w > 0] with [w mu] finite, and
    [LebesgueDecompositionFinite] applied to [w mu] and [nu] gives [B]
    and [h] with [(w mu)(B) = 0] and [nu(U) = ∫_U h d(w mu) + nu(U ∩ B)].
    Then [mu(B) = 0], since [w > 0], and [∫_U h d(w mu) = ∫_U w h dmu].
    So [nu = (w h) mu + nu(· ∩ B)], the first part absolutely continuous
    (Measure/RadonNikodymUnique's [with_density_null])
    and the second singular with respect to [mu]. When [nu ≪ mu],
    [nu(U ∩ B) = 0], which is the Radon–Nikodym theorem: [nu] has a
    density against [mu]. Axler proves the σ-finite case by gluing the
    densities of restrictions to an increasing exhaustion; the weight
    replaces that gluing. Examples: a measure absolutely continuous
    with respect to itself, and a measure singular to the zero measure.

    Original; Axler, *Measure, Integration & Real Analysis* (GTM 282,
    2020, author's PDF dated 2026-06-12), 9.28 and 9.32, pp. 268 and
    270, for the definitions, and 9.35–9.36, pp. 271–273, for the
    statements, here for finite positive [nu]; of 9.35 the existence
    only, and for σ-finite [mu], where Axler's [mu] is any measure
    (uniqueness in Measure/RadonNikodymUnique). Under [Univalence] and
    [ExcludedMiddle].

    Contents:
    1. Absolute continuity and singularity
    2. The decomposition
    3. The Radon–Nikodym theorem
    4. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets
  Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries ExtendedToReal Measure SigmaFinite MeasurableReal
  MeasurableExtended Integral IndicatorReal WithDensity SigmaFiniteWeight
  LebesgueDecompositionFinite.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_R.

(** * 1. Absolute continuity and singularity *)

Definition abs_cont {X : Type} `{Measurable X} (nu mu : (X -> HProp) -> ennreal) : Type
  := forall U, is_measurable U -> mu U = 0 -> nu U = 0.

Definition mutually_singular `{Funext} {X : Type} `{Measurable X} (nu mu : (X -> HProp) -> ennreal)
  : Type
  := merely {S : X -> HProp & (is_measurable S * (mu S = 0)
                               * (nu (Subsets.complement S) = 0))%type}.

Section RadonNikodym.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu nu : (X -> HProp) -> ennreal)
    (em : Exhaustion mu) (hnu : nu ⊤ <> infty).

  (** * 2. The decomposition *)

  Local Notation wmu := (with_density mu (sf_weight mu em)).

  Lemma with_density_weight `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (h : X -> R) `{!IsMeasurableMap h} (U : X -> HProp)
    (mU : is_measurable U)
    : with_density wmu h U = with_density mu (fun x => sf_weight mu em x * h x) U.
  Proof.
    pose proof (measurable_density_term h U mU) as m.
    unfold with_density at 1.
    pose proof (fun U => sf_weight_nonneg mu em U) as w0.
    rewrite (lintegral_with_density mu (sf_weight mu em) w0 (fun x => of_real (h x * rind U x))).
    unfold with_density. apply (ap (lintegral mu)). apply path_forall. intros x.
    rewrite (of_real_mult_nonneg _ _ (w0 x)). apply ap. cring_paths.
  Qed.

  Theorem lebesgue_decomposition `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} `{HasTrChoice 0 nat}
    : merely {B : X -> HProp & {h : X -> R & (is_measurable B * (mu B = 0) * IsMeasurableMap h
        * (forall x, 0 ≤ h x)
        * (forall U, is_measurable U -> nu U = (with_density mu h U + nu (U ⊓ B))%hierarchy))%type}}.
  Proof.
    pose proof (ismeasure_with_density mu (sf_weight mu em)) as mw.
    pose proof (lebesgue_decomposition_finite wmu nu (sf_weight_finite mu em) hnu) as d.
    strip_truncations. destruct d as [B [h [[[[mB zB] mh] h0] e]]].
    apply tr. exists B, (fun x => sf_weight mu em x * h x).
    pose proof (measurable_real_mult (sf_weight mu em) h (IsMeasurableMap1 := mh)) as m.
    refine (mB, sf_weight_null mu em B mB zB, m, (fun x => _), (fun U mU => _)).
    - exact (Rmult_le_pos _ _ (sf_weight_nonneg mu em x) (h0 x)).
    - rewrite (e U mU). apply (ap (fun t => t + _)). exact (with_density_weight h U mU).
  Qed.

  Corollary lebesgue_decomposition_singular `{ua : Univalence}
      `{IsMeasure1 : !IsMeasure nu} (B : X -> HProp) (mB : is_measurable B)
    (z : mu B = 0)
    : mutually_singular (fun U => nu (U ⊓ B)) mu.
  Proof.
    apply tr. exists B. refine (mB, z, _).
    refine (ap nu (path_subset _ ⊥ (fun x p => fst p (snd p)) (fun x e => Empty_rec e))
            @ emeasure_bot).
  Qed.

  (** * 3. The Radon–Nikodym theorem *)

  Theorem radon_nikodym `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      `{HasTrChoice 0 nat} (ac : abs_cont nu mu)
    : merely {h : X -> R & (IsMeasurableMap h * (forall x, 0 ≤ h x)
        * (forall U, is_measurable U -> nu U = with_density mu h U))%type}.
  Proof.
    pose proof lebesgue_decomposition as d. strip_truncations.
    destruct d as [B [h [[[[mB zB] mh] h0] e]]].
    apply tr. exists h. refine (mh, h0, (fun U mU => _)).
    assert (z : nu (U ⊓ B) = 0).
    { apply (ac _ (measurable_meet _ _ mU mB)). apply le_zero_eq. rewrite <- zB.
      exact (emeasure_mono mu _ _ (measurable_meet _ _ mU mB) mB (fun x p => snd p)). }
    rewrite (e U mU), z. exact (ennreal_plus_comm _ _ @ ennreal_plus_zero_l _).
  Qed.

End RadonNikodym.

(** * 4. Examples *)

Example abs_cont_refl {X : Type} `{Measurable X} (mu : (X -> HProp) -> ennreal)
  : abs_cont mu mu
  := fun U _ z => z.

Example mutually_singular_zero `{ua : Univalence} {X : Type} `{IsSigmaAlgebra X}
  (nu : (X -> HProp) -> ennreal) `{!IsMeasure nu}
  : mutually_singular nu (fun _ => 0).
Proof.
  apply tr. exists ⊤. refine (measurable_top, idpath, _).
  refine (ap nu (path_subset _ ⊥ (fun x p => p tt) (fun x e => Empty_rec e)) @ emeasure_bot).
Qed.
