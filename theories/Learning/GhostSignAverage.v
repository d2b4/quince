(** Random signs in the ghost gap of a sample, the second step of the
    proofs of Theorem 6.11 and Lemma 26.2 of Shalev-Shwartz and
    Ben-David. For losses [loss i] in [[0, 1]] and an outer function [φ]
    taking [[-1, 1]] into [[0, 1]], GhostSigns' [swap_gap] turns the
    ghost gap of the sample swapped by a sign vector into the signed
    deviation [sup_i φ(Σ_k σ_k (ℓ_i(z k) - ℓ_i(z (m + k))) / m)]
    ([signed_dev_swap]). Since a swap leaves the law of the sample
    unchanged (SampleSwap), averaging over the uniform signs gives
    [E sup_i φ(L_{S'}(h_i) - L_S(h_i)) = E E_σ sup_i φ(Σ_k σ_k (...) / m)]
    ([ghost_signed]).

    Original; Shalev-Shwartz and Ben-David, *Understanding Machine
    Learning* (2014), authors' online copy, proof of Theorem 6.11,
    p. 77, for the statement.

    Contents:
    1. The signed deviation of the sample
    2. Expectation and a sum over signs
    3. The sign average

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations FinSets
  Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumTypes
  FiniteSumRing.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap Borel Measure
  MeasurableReal Integrable
  MeasurableExtended SequenceSigma.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Expectation
  Independence IndependentSample SampleSwap.
From Quince.Learning Require Import SignAverage Symmetrisation GhostSigns.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. The signed deviation of the sample *)

Section Average.

  Context `{Funext} `{HasTrChoice 0 nat} {X Z : Type} `{IsSigmaAlgebra X} `{IsSigmaAlgebra Z}
    (P : (X -> HProp) -> R) (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k))
    (hi : IndependentSeq P z) (hl : IdenticalLaws P z) (loss : nat -> Z -> R)
    (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1)) (phi : R -> R).

  #[local] Existing Instance measurable_seq.
  #[local] Instance issigmaalgebra_seq_x : @IsSigmaAlgebra (nat -> Z) measurable_seq
    := issigmaalgebra_generated _.

  Local Notation mu := (pmeasure P).
  #[local] Instance ismeasure_avg `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      : IsMeasure mu := ismeasure_pmeasure (X := X) P.

  (** [ghost_dev] is the ghost gap of the sample read through [|·|]. *)
  Example ghost_dev_seq `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (x : X) : ghost_dev z loss m x = seq_gap loss Rabs m (fun k => z k x)
    := idpath.

  (** [sup_i φ(Σ_k σ_k (ℓ_i(z k) - ℓ_i(z (m + k))) / m)] at the signs [t]. *)
  Definition signed_dev `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (t : Fin m -> Bool) (x : X) : R := seq_signed loss phi m t (fun k => z k x).

  Example signed_dev_seq `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (t : Fin m -> Bool) (x : X)
    : signed_dev m t x = seq_signed loss phi m t (fun k => z k x)
    := idpath.

  Lemma measurable_swapped_gap `{lem : ExcludedMiddle} `{ua : Univalence}
      (mloss : forall i, IsMeasurableMap (loss i)) (mphi : IsMeasurableMap phi)
      (m : nat) (s : nat -> Bool)
    : IsMeasurableMap (fun x => seq_gap loss phi m (fun k => z (swap_halves m s k) x)).
  Proof.
    pose proof (measurable_into_seq (fun x k => z (swap_halves m s k) x) (fun k => mz _)).
    pose proof (measurable_seq_gap loss phi mloss mphi m).
    exact (measurable_compose (fun x k => z (swap_halves m s k) x) (seq_gap loss phi m)).
  Qed.

  Section Size.

    Context (m : nat) (hm : (0 < m)%nat).

    Lemma signed_dev_swap `{lem : ExcludedMiddle} `{ua : Univalence} (t : Fin m -> Bool) (x : X)
      : signed_dev m t x = seq_gap loss phi m (fun k => z (swap_halves m (sign_seq t) k) x).
    Proof. exact (swap_gap loss phi m hm t (fun k => z k x))^. Qed.

    #[local] Instance measurable_signed_dev `{lem : ExcludedMiddle} `{ua : Univalence}
        (mloss : forall i, IsMeasurableMap (loss i)) (mphi : IsMeasurableMap phi)
        (t : Fin m -> Bool) : IsMeasurableMap (signed_dev m t).
    Proof.
      exact (transport IsMeasurableMap (path_forall _ _ (fun x => (signed_dev_swap t x)^))
               (measurable_swapped_gap mloss mphi m (sign_seq t))).
    Qed.

    Lemma signed_dev_unit `{lem : ExcludedMiddle} `{ua : Univalence}
        (hphi : forall a, Rabs a ≤ 1 -> (0 ≤ phi a) * (phi a ≤ 1))
        (t : Fin m -> Bool) (x : X) : (0 ≤ signed_dev m t x) * (signed_dev m t x ≤ 1).
    Proof. rewrite signed_dev_swap. exact (seq_gap_unit loss hloss phi hphi m hm _). Qed.

    (** For each choice of signs, the signed gap has the expectation of the ghost gap. *)
    Lemma expectation_signed `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
        (mloss : forall i, IsMeasurableMap (loss i)) (mphi : IsMeasurableMap phi)
        (t : Fin m -> Bool)
      : expectation P (signed_dev m t) = expectation P (fun x => seq_gap loss phi m (fun k => z k x)).
    Proof.
      refine (_ @ exchange P z mz hi hl m (sign_seq t) (seq_gap loss phi m)
                    (measurable_seq_gap loss phi mloss mphi m)).
      apply ap, path_forall. exact (signed_dev_swap t).
    Qed.

  End Size.

  (** * 2. Expectation and a sum over signs *)

  Lemma expectation_fsum_sign `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (m : nat) (f : (Fin m -> Bool) -> X -> R)
    (hf : forall t, IsIntegrable mu (f t))
    : expectation P (fun x => fsum (fun t => f t x)) = fsum (fun t => expectation P (f t)).
  Proof.
    induction m as [| m IH].
    - rewrite (fsum_contr (fun t => expectation P (f t))). apply ap, path_forall. intros x. exact (fsum_contr _).
    - rewrite (fsum_sign_succ m (fun t => expectation P (f t))).
      transitivity (expectation P (fun x => fsum (fun t : Fin m -> Bool
                                                 => f (sign_ext t true) x + f (sign_ext t false) x))).
      + apply ap, path_forall. intros x. exact (fsum_sign_succ m (fun t => f t x)).
      + assert (hf' : forall t : Fin m -> Bool,
                   IsIntegrable mu (fun x => f (sign_ext t true) x + f (sign_ext t false) x)).
        { intros t. pose proof (hf (sign_ext t true)). pose proof (hf (sign_ext t false)). exact _. }
        rewrite (IH (fun t x => f (sign_ext t true) x + f (sign_ext t false) x) hf').
        apply fsum_ext. intros t. pose proof (hf (sign_ext t true)). pose proof (hf (sign_ext t false)).
        exact (expectation_plus P _ _).
  Qed.

  (** * 3. The sign average *)

  (** The ghost gap and its average over random signs have one
      expectation (the step from (6.5) to the signed sums, p. 77). *)
  Theorem ghost_signed `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mloss : forall i, IsMeasurableMap (loss i)) (mphi : IsMeasurableMap phi)
      (hphi : forall a, Rabs a ≤ 1 -> (0 ≤ phi a) * (phi a ≤ 1)) (m : nat) (hm : (0 < m)%nat)
    : expectation P (fun x => seq_gap loss phi m (fun k => z k x))
      = expectation P (fun x => expect (sign_space m) (fun t => signed_dev m t x)).
  Proof.
    pose proof (fun t => measurable_signed_dev m hm mloss mphi t) as ms.
    assert (hf : forall t : Fin m -> Bool, IsIntegrable mu (fun x => signed_dev m t x * sign_mass m)).
    { intros t. pose proof (ms t).
      refine (integrable_bounded P _ (sign_mass m) _). intros x. rewrite Rabs_mult.
      rewrite (Rabs_pos_eq _ (sign_mass_nonneg m)), (Rabs_pos_eq _ (fst (signed_dev_unit m hm hphi t x))).
      pose proof (sign_mass_nonneg m). destruct (signed_dev_unit m hm hphi t x) as [a0 a1].
      refine (Rle_trans _ (1 * sign_mass m) _ (Rmult_le_compat_r _ _ _ (sign_mass_nonneg m) a1) _).
      rewrite Rmult_1_l. exact (Rle_refl _). }
    unfold expect. rewrite (expectation_fsum_sign m (fun t x => signed_dev m t x * sign_mass m) hf).
    transitivity (fsum (fun _ : Fin m -> Bool
                        => expectation P (fun x => seq_gap loss phi m (fun k => z k x)) * sign_mass m)).
    - rewrite <- fsum_mult_l, sign_mass_sum. cring_paths.
    - apply fsum_ext. intros t. pose proof (ms t).
      rewrite <- (expectation_signed m hm mloss mphi t).
      transitivity (expectation P (fun x => sign_mass m * signed_dev m t x)).
      + rewrite (expectation_scal P (sign_mass m) (signed_dev m t)). apply Rmult_comm.
      + apply ap, path_forall. intros x. apply Rmult_comm.
  Qed.

End Average.
