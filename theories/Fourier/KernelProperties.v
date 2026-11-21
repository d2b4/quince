(** The Dirichlet and Fejér kernels' shape. The Fejér kernel is non-negative, from its
    closed forms in [Fourier/FejerKernel]; both kernels are even, of period [2π] and
    continuous.

    Original over [Fourier/FejerKernel]. [fejer_nonneg], [fejer_even] and [fejer_periodic]
    are properties (1) and (2) of the Fejér kernel in Proposition 173 of C. Rodriguez's
    MIT 18.102 lecture notes by A. Lin (Spring 2021, complete notes from OCW), lecture of
    April 15, p. 83, read on the rendered page; the proofs here go through the closed forms
    and the definitions rather than following theirs. The proposition states nothing of the
    Dirichlet kernel or of continuity: the text after Proposition 170 (p. 81) says, without
    proof, that the Dirichlet kernel is continuous. [dirichlet_even], [dirichlet_periodic],
    the continuity of both kernels and the remaining lemmas are original steps.

    Contents:
    1. Non-negative, even, periodic
    2. Continuous

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations OrderedSquares RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Analysis Require Import Continuity TrigSeries TrigIdentities TrigBounds Pi.
From Quince.Fourier Require Import TrigIntegrals FejerKernel.

Local Open Scope hierarchy_scope.

Section Kernels.

  (** * 1. Non-negative, even, periodic *)

  Lemma sin_half_square_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) (hx : sin (x / 2) <> 0)
    : 0 < sin (x / 2) * sin (x / 2).
  Proof.
    destruct (Rle_lt_dec (sin (x / 2) * sin (x / 2)) 0) as [l | l]; [| exact l].
    elim (hx (square_zero _ (Rle_antisym _ _ l (square_nonneg _)))).
  Qed.

  Lemma sum_dirichlet_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (N : nat) (x : R)
    : 0 ≤ sum_range (fun k => dirichlet k x) (S N).
  Proof.
    pose proof two_pi_pos as hp.
    destruct (LEM (sin (x / 2) = 0) _) as [z | nz].
    - rewrite (sum_dirichlet_of_zero x z).
      exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (Rinv_pos _ hp)) (square_nonneg _)).
    - refine (nonneg_of_mult_pos_l (2 * pi * (sin (x / 2) * sin (x / 2))) _ _ _).
      + exact (Rmult_lt_0_compat _ _ hp (sin_half_square_pos x nz)).
      + rewrite sum_dirichlet_sin. exact (square_nonneg _).
  Qed.

  Theorem fejer_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (N : nat) (x : R) : 0 ≤ fejer_kernel N x.
  Proof.
    exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos N)))
             (sum_dirichlet_nonneg N x)).
  Qed.

  Lemma dirichlet_even `{lem : ExcludedMiddle} `{ua : Univalence}
      (N : nat) (x : R) : dirichlet N (- x) = dirichlet N x.
  Proof.
    unfold dirichlet. do 3 apply ap. apply sum_range_ext. intros k _.
    assert (e : INR (S k) * - x = - (INR (S k) * x)) by cring_paths.
    rewrite e. exact (snd (sin_cos_neg _)).
  Qed.

  Theorem fejer_even `{lem : ExcludedMiddle} `{ua : Univalence}
      (N : nat) (x : R) : fejer_kernel N (- x) = fejer_kernel N x.
  Proof.
    unfold fejer_kernel. apply ap. apply sum_range_ext. intros k _. exact (dirichlet_even k x).
  Qed.

  Lemma cos_add_INR_two_pi `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (y : R) : cos (y + INR k * (2 * pi)) = cos y.
  Proof.
    induction k as [| k IH].
    - apply ap. cbn. cring_paths.
    - assert (e : y + INR (S k) * (2 * pi) = y + INR k * (2 * pi) + 2 * pi) by (cbn; cring_paths).
      rewrite e, (snd (sin_cos_two_pi _)). exact IH.
  Qed.

  Lemma dirichlet_periodic `{lem : ExcludedMiddle} `{ua : Univalence}
      (N : nat) (x : R) : dirichlet N (x + 2 * pi) = dirichlet N x.
  Proof.
    unfold dirichlet. do 3 apply ap. apply sum_range_ext. intros k _.
    assert (e : INR (S k) * (x + 2 * pi) = INR (S k) * x + INR (S k) * (2 * pi)) by cring_paths.
    rewrite e. exact (cos_add_INR_two_pi _ _).
  Qed.

  Theorem fejer_periodic `{lem : ExcludedMiddle} `{ua : Univalence}
      (N : nat) (x : R) : fejer_kernel N (x + 2 * pi) = fejer_kernel N x.
  Proof.
    unfold fejer_kernel. apply ap. apply sum_range_ext. intros k _. exact (dirichlet_periodic k x).
  Qed.

End Kernels.

(** * 2. Continuous *)

Lemma continuity_pt_dirichlet `{lem : ExcludedMiddle} `{ua : Univalence}
    (N : nat) (x : R) : continuity_pt (dirichlet N) x.
Proof.
  apply continuity_pt_scal, continuity_pt_plus; [apply continuity_pt_const |].
  apply continuity_pt_scal, continuity_pt_sum_range. intros k.
  exact (continuity_pt_cos_freq _ x).
Qed.

Lemma continuity_pt_fejer `{lem : ExcludedMiddle} `{ua : Univalence}
    (N : nat) (x : R) : continuity_pt (fejer_kernel N) x.
Proof.
  apply continuity_pt_scal.
  apply (continuity_pt_sum_range (fun k => dirichlet k)). intros k.
  exact (continuity_pt_dirichlet k x).
Qed.
