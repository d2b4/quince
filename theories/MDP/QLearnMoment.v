(** The conditional second moment of the noise of Q-learning. The noise
    is [g_{s'} - b], for [gₓ] the target at next state [x] and [b] the
    Bellman operator applied to [Qₖ], both measurable over the past
    [Fₖ] and bounded by [B]. Its square [(g_{s'} - b)²] is again a
    function of the sampled next state with past-measurable bounded
    values, so when each event [{s' = x}] is independent of [Fₖ] with
    probability [t(s, a)(x)] its conditional expectation given [Fₖ] is
    [Σₓ t(s, a)(x) (gₓ - b)²] ([Probability/CondExpIndependent]), the mean
    square deviation of the target from the Bellman operator, at most
    [(B + B)²]. Computed in [L²], it is the conditional expectation in
    [[0, ∞]] that [MDP/JaakkolaBounded] bounds ([Measure/CondExpPosL2]).

    Re-proved from FormalML (QLearn/jaakkola_vector, [qlearn_jaakkola],
    lines 6606-7582 read, the variance bound of the noise; the module
    names no author; IBM's FormalML project).
    Changes: the conditional second moment computed exactly, as a sum
    over the next states, in place of a bound through the conditional
    variance of the cost and the target; the reward a function of the
    next state, so no cost process.

    Contents:
    1. The moment, its measurability and its bound
    2. The conditional expectation of the squared noise
    3. Examples

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/jaakkola_vector
    (`qlearn_jaakkola`, the variance bound of the noise, lines 6606-7582
    read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 7583 upstream
    lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Orders Subsets Projective.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteTypes ListSum.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  ExtendedSeries MeasurableReal AlmostEverywhere IndicatorReal LpSpace
  CondExpPos CondExpPosExists CondExpPosL2.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration CondExpIndependent.
From Quince.MDP Require Import Pmf PmfExpectation PmfSelect QValues QLearnIterates QLearnNoise.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The moment, its measurability and its bound *)

Section Moment.

  Context `{HasTrChoice 0 nat} {X : Type} `{Finite X} {A : X -> Type}
    `{forall s, Finite (A s)} (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R).
  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R) (F : nat -> (Ω -> HProp) -> Type)
    `{!IsFiltration F} (ns : nat -> {s : X & A s} -> Ω -> X)
    (alpha : nat -> {s : X & A s} -> Ω -> R) (Q0 : {s : X & A s} -> R) (Rm B : R) (hγ : 0 ≤ γ)
    (hB : Rm + γ * B ≤ B) (ha : forall k sa z, (0 ≤ alpha k sa z) * (alpha k sa z ≤ 1)).

  Local Notation Q k z := (fun sa' => qlearn inh reward γ ns alpha Q0 k sa' z).
  Local Notation qn := (qnoise inh t reward γ ns alpha Q0).

  (** The deviation of the target at next state [x] from the Bellman operator. *)
  Local Notation dev k sa x z := (qtarget inh reward γ (Q k z) sa x - bellman_q inh t reward γ (Q k z) sa).

  (** The conditional second moment of the noise, the mean square deviation under [t(s, a)]. *)
  Definition qmoment `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (sa : {s : X & A s}) (z : Ω) : R
    := pmf_expect (t sa.1 sa.2) (fun x => dev k sa x z * dev k sa x z).

  Lemma dev_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hR : forall s a x, Rabs (reward s a x) ≤ Rm) (hQ0 : forall sa, Rabs (Q0 sa) ≤ B)
      (k : nat) (sa : {s : X & A s}) (x : X) (z : Ω) : Rabs (dev k sa x z) ≤ B + B.
  Proof.
    destruct (qtarget_bounds_at inh reward γ ns alpha Q0 Rm B hγ hR hQ0 hB ha k sa x z) as [l u].
    pose proof (pmf_expect_upper (t sa.1 sa.2) B _ (fun y => snd (qtarget_bounds_at inh reward γ ns alpha Q0 Rm B hγ hR hQ0 hB ha k sa y z))) as bu.
    pose proof (pmf_expect_lower (t sa.1 sa.2) (- B) _ (fun y => fst (qtarget_bounds_at inh reward γ ns alpha Q0 Rm B hγ hR hQ0 hB ha k sa y z))) as bl.
    rewrite <- (bellman_q_target inh t reward γ) in bu, bl.
    apply Rabs_le; linarith.
  Qed.

  Lemma dev_sq_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hR : forall s a x, Rabs (reward s a x) ≤ Rm) (hQ0 : forall sa, Rabs (Q0 sa) ≤ B)
      (k : nat) (sa : {s : X & A s}) (x : X) (z : Ω)
    : Rabs (dev k sa x z * dev k sa x z) ≤ (B + B) * (B + B).
  Proof.
    rewrite Rabs_mult. pose proof (dev_abs_le hR hQ0 k sa x z) as h. pose proof (Rabs_pos (dev k sa x z)) as h0.
    exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ h0 h) (Rmult_le_compat_l _ _ _ (Rle_trans _ _ _ h0 h) h)).
  Qed.

  Lemma dev_measurable `{lem : ExcludedMiddle} `{ua : Univalence}
      (hns : forall k sa x, F (S k) (fun z => Build_HProp (ns k sa z = x)))
      (ma : forall sa, IsAdapted F (fun k => alpha k sa)) (k : nat) (sa : {s : X & A s}) (x : X)
    : @IsMeasurableMap Ω R (F k) _ (fun z => dev k sa x z * dev k sa x z).
  Proof.
    pose proof (@measurable_real_plus Ω (F k) _ _ _ _ _ (qtarget_measurable inh reward γ F ns alpha Q0 hns ma k sa x)
                  (@measurable_real_opp Ω (F k) _ _ _ _ (bellman_measurable inh t reward γ F ns alpha Q0 hns ma k sa))) as m.
    exact (@measurable_real_mult Ω (F k) _ _ _ _ _ m m).
  Qed.

  Lemma qmoment_measurable `{lem : ExcludedMiddle} `{ua : Univalence}
      (hns : forall k sa x, F (S k) (fun z => Build_HProp (ns k sa z = x)))
      (ma : forall sa, IsAdapted F (fun k => alpha k sa))
      (k : nat) (sa : {s : X & A s}) : @IsMeasurableMap Ω R (F k) _ (qmoment k sa).
  Proof.
    exact (@measurable_pmf_expect X Ω (F k) (filtration_sigma k) _ _ (t sa.1 sa.2)
             (fun x z => dev k sa x z * dev k sa x z) (dev_measurable hns ma k sa)).
  Qed.

  Lemma qmoment_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (sa : {s : X & A s}) (z : Ω) : 0 ≤ qmoment k sa z.
  Proof. exact (pmf_expect_nonneg _ _ (fun x => Rle_0_sqr _)). Qed.

  Lemma qmoment_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hR : forall s a x, Rabs (reward s a x) ≤ Rm) (hQ0 : forall sa, Rabs (Q0 sa) ≤ B)
      (k : nat) (sa : {s : X & A s}) (z : Ω) : qmoment k sa z ≤ (B + B) * (B + B).
  Proof.
    exact (pmf_expect_upper _ _ _ (fun x => Rle_trans _ _ _ (Rle_abs _) (dev_sq_abs_le hR hQ0 k sa x z))).
  Qed.

  (** * 2. The conditional expectation of the squared noise *)

  Theorem qnoise_moment `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hns : forall k sa x, F (S k) (fun z => Build_HProp (ns k sa z = x)))
      (ma : forall sa, IsAdapted F (fun k => alpha k sa))
      (hind : forall k sa x U, F k U -> P (U ⊓ (fun z => Build_HProp (ns k sa z = x)))
                                     = P U * P (fun z => Build_HProp (ns k sa z = x)))
      (hdist : forall k sa x, P (fun z => Build_HProp (ns k sa z = x))
                            = pmf_expect (t sa.1 sa.2) (fun y => point_ind y x))
      (hR : forall s a x, Rabs (reward s a x) ≤ Rm) (hQ0 : forall sa, Rabs (Q0 sa) ≤ B)
      (k : nat) (sa : {s : X & A s})
    : is_cond_exp_pos (pmeasure P) (F k) (fun z => of_real (qn k sa z * qn k sa z))
        (fun z => of_real (qmoment k sa z)).
  Proof.
    pose proof (ishprop_is_cond_exp_pos (pmeasure P) (F k) (filtration_sigma k)
                  (fun z => of_real (qn k sa z * qn k sa z)) (fun z => of_real (qmoment k sa z))) as hp.
    pose proof (merely_equiv_fin X) as e. revert e. refine (Trunc_rec _). intros e.
    pose (Bj := fun j z => Build_HProp (ns k sa z = e^-1 j)).
    pose (g := fun j z => dev k sa (e^-1 j) z * dev k sa (e^-1 j) z).
    pose (mB := fun j => filtration_sub (S k) _ (hns k sa (e^-1 j)) : is_measurable (Bj j)).
    pose (mg := fun j => (dev_measurable hns ma) k sa (e^-1 j) : @IsMeasurableMap Ω R (F k) _ (g j)).
    pose (hg := fun j z => (dev_sq_abs_le hR hQ0) k sa (e^-1 j) z : Rabs (g j z) ≤ (B + B) * (B + B)).
    pose (lt := islp_sum_rind P (F k) (filtration_sub k) _ Bj mB g mg _ hg).
    pose (lb := islp_sum_prob P (F k) (filtration_sub k) _ Bj g mg _ hg).
    pose proof (cond_exp_indep_sum P (F k) (filtration_sigma k) (filtration_sub k) _ Bj mB
                  (fun j => hind k sa (e^-1 j)) g mg _ hg lt lb) as hs.
    (** The squared noise and the moment as sums over the next states. *)
    assert (pt : forall z, qn k sa z * qn k sa z = sum_fin _ (fun j => g j z * rind (Bj j) z)).
    { intros z. unfold qn, qnoise.
      rewrite (select_sum e (fun x => dev k sa x z * dev k sa x z) (ns k sa z)). apply sum_fin_ext; intros j.
      unfold Bj. rewrite (rind_point (ns k sa) (e^-1 j) z). reflexivity. }
    assert (pb : forall z, qmoment k sa z = sum_fin _ (fun j => g j z * P (Bj j))).
    { intros z. unfold qmoment. rewrite (pmf_expect_select e). apply sum_fin_ext; intros j.
      unfold Bj. rewrite (hdist k sa (e^-1 j)). reflexivity. }
    pose (mq := measurable_of_sub _ (filtration_sub k) _ (qmoment_measurable hns ma k sa)).
    pose (lq := @islp_bounded Ω _ _ (pmeasure P) (fun U => of_real_ne_infty (P U)) _ _ _ (qmoment k sa) mq
                  (Rabs ((B + B) * (B + B))) (Rabs_pos _)
                  (fun z => ltac:(rewrite (Rabs_pos_eq _ (qmoment_nonneg k sa z));
                                  exact (Rle_trans _ _ _ (qmoment_le hR hQ0 k sa z) (Rle_abs _))))).
    pose (mn := measurable_of_sub _ (filtration_sub (S k)) _ (qnoise_measurable inh t reward γ F ns alpha Q0 hns ma k sa)).
    assert (mn2 : IsMeasurableMap (fun z => qn k sa z * qn k sa z)) by exact _.
    pose (ln := @islp_bounded Ω _ _ (pmeasure P) (fun U => of_real_ne_infty (P U)) _ _ _
                  (fun z => qn k sa z * qn k sa z) mn2 (Rabs ((B + B) * (B + B))) (Rabs_pos _)
                  (fun z => Rle_trans _ _ _ (dev_sq_abs_le hR hQ0 k sa (ns k sa z) z) (Rle_abs _))).
    refine (cond_exp_pos_of_l2 (pmeasure P) (fun U => of_real_ne_infty (P U)) (F k) (filtration_sigma k)
              (filtration_sub k) (Build_LpFun (pmeasure P) 2 _ ln) (Build_LpFun (pmeasure P) 2 _ lq)
              (fun z => Rle_0_sqr _) (qmoment_measurable hns ma k sa) _).
    transitivity (lp_class (pmeasure P) 2 (Build_LpFun (pmeasure P) 2 _ lb));
      [apply lp_class_eq; exact (ae_of_all _ _ pb) |].
    refine (hs^ @ ap _ _). apply lp_class_eq. exact (ae_of_all _ _ (fun z => (pt z)^)).
  Qed.

End Moment.

(** * 3. Examples *)

Section Examples.

  Context {X : Type} {A : X -> Type} `{forall s, Finite (A s)} (inh : forall s, merely (A s))
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R) (γ : R)
    {Ω : Type} (ns : nat -> {s : X & A s} -> Ω -> X) (alpha : nat -> {s : X & A s} -> Ω -> R)
    (Q0 : {s : X & A s} -> R).

  (** At step [0] the moment is the mean square deviation of the target from the Bellman operator on [Q₀]. *)
  Example qmoment_zero `{lem : ExcludedMiddle} `{ua : Univalence} (sa : {s : X & A s}) (z : Ω)
    : qmoment inh t reward γ ns alpha Q0 0 sa z
      = pmf_expect (t sa.1 sa.2) (fun x => (qtarget inh reward γ Q0 sa x - bellman_q inh t reward γ Q0 sa)
                                           * (qtarget inh reward γ Q0 sa x - bellman_q inh t reward γ Q0 sa))
    := idpath.

End Examples.
