(** The Lebesgue decomposition of a finite measure against a finite
    measure, by von Neumann's proof. [VonNeumann] gives [g] with
    [∫ f (1 - g) dnu = ∫ f g dmu] for [f ∈ L²(mu + nu)], and
    [VonNeumannNull] gives [mu(B) = 0] for [B = {g ≥ 1}] and
    [nu(N) = 0] for [N = {g < 0}]. On [{0 ≤ g < 1}], [VonNeumannDensity]
    gives [nu(W) = ∫_W g / (1 - g) dmu] for measurable [W]. So
    [nu(U) = ∫_U h dmu + nu(U ∩ B)] with [h = g / (1 - g)] on
    [{0 ≤ g < 1}] and [0] elsewhere, and [mu(B) = 0]. Axler moves [g]
    into [[0, 1)] using [nu ≪ mu]; keeping [{g ≥ 1}] gives the
    decomposition as well, as in Rudin's proof (6.10). Example: the
    density [h] at [g = 0].

    Original; Axler, *Measure, Integration & Real Analysis* (GTM 282,
    2020, author's PDF dated 2026-06-12), the proof of 9.36,
    pp. 272–273, and 9.35 (the Lebesgue decomposition), p. 271,
    existence only (uniqueness in Measure/RadonNikodymUnique), for the
    statements; Rudin, *Real and Complex Analysis*, Theorem 6.10, from
    memory and not read, for keeping [{g ≥ 1}].

    Contents:
    1. The decomposition
    2. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal IndicatorReal Integral Integrable LpIntegrable MeasurableLimit WithDensity
  MeasurePlus VonNeumann MeasurableExtended VonNeumannNull VonNeumannDensity.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_R.

Section Decomposition.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu nu : (X -> HProp) -> ennreal)
    (hmu : mu ⊤ <> infty) (hnu : nu ⊤ <> infty).

  Local Notation rho := (measure_plus mu nu).

  Section Density.

  Context (g : X -> R).

  Local Notation vn_big := (vn_big g).
  Local Notation vn_neg := (vn_neg g).
  Local Notation measurable_vn_big lg := (measurable_vn_big mu nu g lg).
  Local Notation measurable_vn_neg lg := (measurable_vn_neg mu nu g lg).
  Local Notation vn_neg_null lg hg := (vn_neg_null mu nu hmu hnu g lg hg).
  Local Notation vn_ratio := (vn_ratio g).
  Local Notation vn_right := (vn_right g).
  Local Notation integrable_vn_right lg := (integrable_vn_right mu nu hmu hnu g lg).
  Local Notation vn_right_cv := (vn_right_cv g).
  Local Notation vn_density_on lg hg := (vn_density_on mu nu hmu hnu g lg hg).

  (** * 1. The decomposition *)

  Definition vn_set `{ua : Univalence}
      : X -> HProp := Subsets.complement vn_big ⊓ Subsets.complement vn_neg.

  Definition vn_h `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) : R := vn_ratio x * rind vn_set x.

  Lemma measurable_vn_set `{lem : ExcludedMiddle} `{ua : Univalence}
      (lg : IsLp rho 2 g) : is_measurable vn_set.
  Proof.
    exact (measurable_meet _ _ (measurable_compl _ (measurable_vn_big lg))
             (measurable_compl _ (measurable_vn_neg lg))).
  Qed.

  Lemma vn_set_range `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) (w : vn_set x) : (0 ≤ g x) * (g x < 1).
  Proof.
    destruct w as [nb nn]. split.
    - destruct (Rle_lt_dec 0 (g x)) as [l | l]; [exact l | destruct (nn l)].
    - destruct (Rle_lt_dec 1 (g x)) as [l | l]; [| exact l].
      destruct (nb (fun lt => Rlt_not_le _ _ lt l)).
  Qed.

  Lemma measurable_vn_h `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} (lg : IsLp rho 2 g)
      : IsMeasurableMap vn_h.
  Proof.
    assert (m : forall n, IsMeasurableMap (vn_right vn_set n)).
    { intros n. destruct ((integrable_vn_right lg) vn_set (measurable_vn_set lg) vn_set_range n) as [m _].
      exact m. }
    exact (measurable_real_lim (vn_right vn_set) m vn_h (vn_right_cv vn_set vn_set_range)).
  Qed.

  Lemma vn_h_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (x : X) : 0 ≤ vn_h x.
  Proof.
    unfold vn_h, vn_ratio. destruct (LEM (vn_set x) _) as [w | w].
    - rewrite (rind_in _ x w), Rmult_1_r. destruct (vn_set_range x w) as [g0 g1].
      refine (Rmult_le_pos _ _ g0 (Rlt_le_incl _ _ (Rinv_pos _ _))). linarith.
    - rewrite (rind_out _ x w). linarith.
  Qed.

  Theorem vn_decomposition `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} (lg : IsLp rho 2 g)
      (hg : forall f : X -> R, IsLp rho 2 f -> integral nu f = integral rho (fun x => f x * g x))
      (U : X -> HProp) (mU : is_measurable U)
    : nu U = with_density mu vn_h U + nu (U ⊓ vn_big).
  Proof.
    set (V := U ⊓ Subsets.complement vn_big).
    assert (mV : is_measurable V)
      by exact (measurable_meet _ _ mU (measurable_compl _ (measurable_vn_big lg))).
    set (W := V ⊓ Subsets.complement vn_neg).
    assert (mW : is_measurable W)
      by exact (measurable_meet _ _ mV (measurable_compl _ (measurable_vn_neg lg))).
    assert (hW : forall x, W x -> (0 ≤ g x) * (g x < 1)).
    { intros x [[_ nb] nn]. exact (vn_set_range x (nb, nn)). }
    assert (z : nu (V ⊓ vn_neg) = 0).
    { apply le_zero_eq. rewrite <- (vn_neg_null lg hg).
      exact (emeasure_mono nu _ _ (measurable_meet _ _ mV (measurable_vn_neg lg)) (measurable_vn_neg lg)
               (fun x p => snd p)). }
    rewrite (emeasure_split nu U vn_big mU (measurable_vn_big lg)), ennreal_plus_comm.
    apply (ap (fun t => t + _)).
    change (nu V = with_density mu vn_h U).
    rewrite (emeasure_split nu V vn_neg mV (measurable_vn_neg lg)), z, ennreal_plus_zero_l.
    change (nu W = with_density mu vn_h U).
    rewrite ((vn_density_on lg hg) W mW hW). unfold with_density.
    apply (ap (lintegral mu)). apply path_forall. intros x. apply ap.
    unfold vn_h. transitivity (vn_ratio x * (rind vn_set x * rind U x)); [| cring_paths].
    apply ap. destruct (LEM (U x) _) as [u | u].
    - rewrite (rind_in U x u). destruct (LEM (vn_set x) _) as [w | w].
      + rewrite (rind_in vn_set x w), (rind_in W x ((u, fst w), snd w)). cring_paths.
      + rewrite (rind_out vn_set x w), (rind_out W x (fun p => w (snd (fst p), snd p))).
        cring_paths.
    - rewrite (rind_out U x u), (rind_out W x (fun p => u (fst (fst p)))). cring_paths.
  Qed.

  End Density.

  Theorem lebesgue_decomposition_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} `{HasTrChoice 0 nat}
    : merely {B : X -> HProp & {h : X -> R & (is_measurable B * (mu B = 0) * IsMeasurableMap h
        * (forall x, 0 ≤ h x)
        * (forall U, is_measurable U -> nu U = (with_density mu h U + nu (U ⊓ B))%hierarchy))%type}}.
  Proof.
    pose proof (vn_density mu nu hmu hnu) as d. strip_truncations. destruct d as [g [lg hg]].
    apply tr. exists (vn_big g), (vn_h g).
    exact (measurable_vn_big mu nu g lg, vn_big_null mu nu hmu hnu g lg hg, measurable_vn_h g lg, vn_h_nonneg g,
           vn_decomposition g lg hg).
  Qed.

End Decomposition.

(** * 2. Examples *)

Example vn_h_zero `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} (x : X)
  : vn_h (fun _ : X => 0) x = 0.
Proof. unfold vn_h, vn_ratio. cring_paths. Qed.
