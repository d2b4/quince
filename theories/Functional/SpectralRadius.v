(** The spectral radius of an element of a complex Banach algebra, and
    Gelfand's lower bound [r(a)ⁿ ≤ ‖aⁿ‖]. The spectral radius
    [r(a)] ([spectral_radius]) is the least upper bound of the moduli of
    the spectrum ([spectrum_moduli]), which is bounded by [‖a‖]
    ([BanachSpectrum.spectrum_bounded]) and, under the prime filter
    principle, inhabited ([SpectrumNonempty.spectrum_nonempty]). Then
    [|z|ⁿ = |zⁿ| ≤ ‖aⁿ‖] for [z ∈ σ(a)], since [zⁿ ∈ σ(aⁿ)]
    ([SpectrumPow.spectrum_pow]), and [r(a)ⁿ ≤ ‖aⁿ‖]
    ([gelfand_lower]) follows by taking [|z|] close to [r(a)], with
    [rⁿ − tⁿ ≤ n rⁿ⁻¹ (r − t)] for [0 ≤ t ≤ r] ([pow_diff_le]).

    Original. This follows Shapiro, MAT520 Lecture Notes (Princeton,
    typeset 2025-12-10), Definition 6.21 (p. 51) for [r(a) = sup |σ(a)|],
    and the last step of the proof of Lemma 6.25 (Gelfand's formula,
    p. 54, rendered), read for this file: [zⁿ 1 − aⁿ] factors through
    [z 1 − a], so [zⁿ ∈ σ(aⁿ)] and [|zⁿ| ≤ ‖aⁿ‖]. The differences:
    Shapiro concludes [r(a) ≤ inf ‖aⁿ‖^{1/n}]; here the bound is stated
    without roots, as [r(a)ⁿ ≤ ‖aⁿ‖] for [n ≥ 1], and the step from
    [|z|ⁿ ≤ ‖aⁿ‖] to the supremum is made explicit. Shapiro's [r(a)] is
    defined in ZFC for every [a]; here the supremum needs [σ(a)]
    inhabited, so [spectral_radius] takes the hypothesis
    [HasPrimeFilters] of [spectrum_nonempty]. The rest of Lemma 6.25,
    that [‖aⁿ‖^{1/n}] tends to [r(a)], is not proved here.

    Contents:
    1. The spectral radius
    2. Gelfand's lower bound
    3. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import Power.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Hierarchy Require Import CompleteField.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import LatticeHom.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Laws.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Pow.
From Quince.Reals Require Import Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import AlgebraOver.
From Quince.Analysis Require Import Complex.
From Quince.Analysis Require Import ComplexModulus.
From Quince.Analysis Require Import ComplexSeries.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import BanachAlgebra.
From Quince.Functional Require Import BanachSpectrum.
From Quince.Functional Require Import SpectrumNonempty.
From Quince.Functional Require Import SpectrumPow.

Local Open Scope hierarchy_scope.

Section SpectralRadius.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar C A} (nrm : A -> R)
    `{!IsBanachAlgebra A Cmod nrm}.

  (** * 1. The spectral radius *)

  (** The moduli of the points of [σ(a)]. *)
  Definition spectrum_moduli (a : A) (r : R) : HProp
    := Build_HProp (merely {z : C & prod (spectrum a z) (Cmod z = r)}).

  Lemma spectrum_moduli_bound (a : A) : bound (spectrum_moduli a).
  Proof.
    apply tr. exists (nrm a). intros r hr. strip_truncations. destruct hr as [z [hz e]].
    rewrite <- e. exact (spectrum_bounded nrm a z hz).
  Qed.

  Context `{!HasPrimeFilters ((A -> R) -> HProp)}.

  Lemma spectrum_moduli_inhabited (a : A) : merely {r : R & spectrum_moduli a r}.
  Proof.
    pose proof (spectrum_nonempty nrm a) as m. strip_truncations. destruct m as [z hz].
    exact (tr (Cmod z; tr (z; (hz, idpath)))).
  Qed.

  (** Shapiro's Definition 6.21: [r(a) = sup |σ(a)|]. *)
  Definition spectral_radius (a : A) : R
    := (completeness (spectrum_moduli a) (spectrum_moduli_bound a) (spectrum_moduli_inhabited a)).1.

  Lemma spectral_radius_lub (a : A) : is_lub_pred (spectrum_moduli a) (spectral_radius a).
  Proof. exact (completeness (spectrum_moduli a) (spectrum_moduli_bound a) (spectrum_moduli_inhabited a)).2. Qed.

  Lemma spectrum_le_radius (a : A) (z : C) (hz : spectrum a z)
    : Cmod z ≤ spectral_radius a.
  Proof. exact (fst (spectral_radius_lub a) _ (tr (z; (hz, idpath)))). Qed.

  Lemma spectral_radius_le_norm (a : A) : spectral_radius a ≤ nrm a.
  Proof.
    apply (snd (spectral_radius_lub a)). intros r hr. strip_truncations.
    destruct hr as [z [hz e]]. rewrite <- e. exact (spectrum_bounded nrm a z hz).
  Qed.

  Lemma spectral_radius_nonneg (a : A) : 0 ≤ spectral_radius a.
  Proof.
    pose proof (spectrum_nonempty nrm a) as m. strip_truncations. destruct m as [z hz].
    pose proof (Cmod_nonneg z). pose proof (spectrum_le_radius a z hz). linarith.
  Qed.

  (** Points of [σ(a)] come within [ε] of [r(a)]. *)
  Lemma spectral_radius_approx (a : A) (eps : R) (he : 0 < eps)
    : merely {z : C & prod (spectrum a z) (spectral_radius a - eps < Cmod z)}.
  Proof.
    destruct (LEM (merely {z : C & prod (spectrum a z) (spectral_radius a - eps < Cmod z)}) _)
      as [m | n]; [exact m |].
    apply Empty_rec.
    assert (ub : is_upper_bound_pred (spectrum_moduli a) (spectral_radius a - eps)).
    { intros r hr. strip_truncations. destruct hr as [z [hz e]]. rewrite <- e.
      destruct (Rle_lt_dec (Cmod z) (spectral_radius a - eps)) as [l | g]; [exact l |].
      destruct (n (tr (z; (hz, g)))). }
    pose proof (snd (spectral_radius_lub a) _ ub). linarith.
  Qed.

  (** * 2. Gelfand's lower bound *)

  (** [rⁿ⁺¹ − tⁿ⁺¹ ≤ (n + 1) rⁿ (r − t)] for [0 ≤ t ≤ r]. *)
  Lemma pow_diff_le (r t : R) (n : nat) (ht : 0 ≤ t) (htr : t ≤ r)
    : pow r (S n) ≤ pow t (S n) + INR (S n) * pow r n * (r - t).
  Proof.
    induction n as [| n IH].
    - rewrite !pow_S, !pow_0. change (INR 1) with (1 + 0 : R).
      assert (e : t * 1 + (1 + 0) * 1 * (r - t) = r * 1) by cring_paths. rewrite e. linarith.
    - rewrite (pow_S r (S n)), (pow_S t (S n)). change (INR (S (S n))) with (1 + INR (S n)).
      pose proof (Rmult_le_compat_l r _ _ ltac:(linarith) IH) as m.
      pose proof (pow_incr t r (S n) ht htr) as k.
      pose proof (Rmult_le_compat_l (r - t) _ _ ltac:(linarith) k) as k'.
      assert (e1 : r * (pow t (S n) + INR (S n) * pow r n * (r - t))
                   = t * pow t (S n) + (r - t) * pow t (S n) + INR (S n) * (r * pow r n) * (r - t))
        by cring_paths.
      rewrite <- (pow_S r n) in e1. rewrite e1 in m.
      assert (e2 : t * pow t (S n) + (1 + INR (S n)) * pow r (S n) * (r - t)
                   = t * pow t (S n) + (r - t) * pow r (S n) + INR (S n) * pow r (S n) * (r - t))
        by cring_paths.
      rewrite e2. linarith.
  Qed.

  (** The last step of Shapiro's Lemma 6.25: [r(a)ⁿ ≤ ‖aⁿ‖] for [n ≥ 1]. *)
  Theorem gelfand_lower (a : A) (n : nat)
    : pow (spectral_radius a) (S n) ≤ nrm (npow a (S n)).
  Proof.
    set (r := spectral_radius a). set (B := nrm (npow a (S n))).
    set (K := INR (S n) * pow r n).
    assert (K0 : 0 ≤ K).
    { exact (Rmult_le_pos _ _ (INR_nonneg _) (pow_le r n (spectral_radius_nonneg a))). }
    apply Rle_of_le_plus. intros eps he.
    assert (K1 : 0 < K + 1) by linarith.
    set (d := eps * / (K + 1)).
    assert (d0 : 0 < d) by exact (Rmult_lt_0_compat _ _ he (Rinv_pos _ K1)).
    assert (Kd : K * d ≤ eps).
    { assert (e : (K + 1) * d = eps).
      { unfold d. cfield_paths. intros e. rewrite e in K1. linarith. }
      pose proof (Rmult_le_compat_r d K (K + 1) ltac:(linarith) ltac:(linarith)) as m.
      rewrite e in m. exact m. }
    pose proof (spectral_radius_approx a d d0) as m. strip_truncations.
    destruct m as [z [hz g]].
    pose proof (Cmod_nonneg z) as z0. pose proof (spectrum_le_radius a z hz) as zr.
    pose proof (pow_diff_le r (Cmod z) n z0 zr) as p.
    pose proof (spectrum_bounded nrm _ _ (spectrum_pow nrm a z n hz)) as b.
    rewrite Cmod_npow in b.
    change (spectral_radius a) with r in g, zr.
    pose proof (Rmult_le_compat_l K (r - Cmod z) d K0 ltac:(linarith)) as k.
    fold K in p. fold B in b. linarith.
  Qed.

  (** * 3. Examples *)

  (** [σ(z 1) = {z}]: for [w ≠ z], [z 1 − w 1 = (z − w) 1] is invertible. *)
  Lemma spectrum_scalar_one_eq (z w : C) (hw : spectrum (scalar z 1) w) : w = z.
  Proof.
    destruct (LEM (w = z) _) as [e | ne]; [exact e |]. apply Empty_rec, hw.
    rewrite <- (scalar_neg_l w 1), <- scalar_plus_l.
    refine (balg_invertible_scalar nrm _ _ 1 (balg_invertible_one (A := A))).
    intros e. apply ne.
    assert (e' : z = (z - w) + w) by cring_paths. rewrite e', e. cring_paths.
  Qed.

  Example spectrum_moduli_scalar_one (z : C) : spectrum_moduli (scalar z 1) (Cmod z).
  Proof. exact (tr (z; (spectrum_scalar_one nrm z, idpath))). Qed.

  (** [r(z 1) = |z|]. *)
  Example spectral_radius_scalar_one (z : C) : spectral_radius (scalar z 1) = Cmod z.
  Proof.
    apply Rle_antisym.
    - apply (snd (spectral_radius_lub _)). intros r hr. strip_truncations.
      destruct hr as [w [hw e]]. rewrite <- e, (spectrum_scalar_one_eq z w hw).
      exact (Rle_refl _).
    - exact (spectrum_le_radius _ z (spectrum_scalar_one nrm z)).
  Qed.

End SpectralRadius.
