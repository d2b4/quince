(** The noise of Q-learning has conditional mean zero. Write [Fₖ] for
    the past at step [k] and [gₓ = r(s, a, x) + γ max_b Qₖ(x, b)] for the
    target at next state [x], an [Fₖ]-measurable bounded function. The
    sampled target is [Σₓ gₓ 1{s' = x}], a finite sum over the next
    states. When each event [{s' = x}] is independent of [Fₖ] with
    probability [t(s, a)(x)], its conditional expectation given [Fₖ] is
    [Σₓ t(s, a)(x) gₓ] ([Probability/CondExpIndependent]), which is the
    Bellman operator on Q-functions applied to [Qₖ] at [(s, a)]. So the
    noise, the sampled target less the Bellman operator, has conditional
    expectation zero, in the form [MDP/JaakkolaEventually] asks of it.

    Re-proved from FormalML (QLearn/jaakkola_vector, [qlearn_jaakkola],
    lines 6861-7094 read; the module names no author; IBM's FormalML
    project).
    Changes: the next state finitely valued, so a sum of indicators with
    known factors in place of the freezing lemma on a product space; the
    events [{s' = x}] independent of the past with the transition
    probabilities, in place of independence and identical distribution
    of the sampled next state and cost; the reward a function of the
    next state, so no cost process.

    Contents:
    1. The noise, its measurability and its bound
    2. The conditional expectation of the noise
    3. Examples

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/jaakkola_vector
    (`qlearn_jaakkola`, the conditional expectation of the sampled target,
    lines 6861-7094 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886;
    7583 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Orders Subsets Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteTypes ListSum.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  ExtendedSeries MeasurableReal AlmostEverywhere IndicatorReal LpIntegrable
  LpSpace L2Hilbert L2Sub CondExpL2 CondExpPos CondExpPosExists
  MeasurableSelect.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation
  Filtration CondExpIndependent.
From Quince.MDP Require Import Pmf PmfExpectation PmfSelect QValues DvoretzkyL2 QLearnIterates.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.


Section Noise.

  Context `{HasTrChoice 0 nat} {X : Type} `{Finite X} {A : X -> Type}
    `{forall s, Finite (A s)} (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R).
  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R)
    (F : nat -> (Ω -> HProp) -> Type) `{!IsFiltration F}
    (ns : nat -> {s : X & A s} -> Ω -> X) (alpha : nat -> {s : X & A s} -> Ω -> R) (Q0 : {s : X & A s} -> R).

  Local Notation Q k z := (fun sa' => qlearn inh reward γ ns alpha Q0 k sa' z).

  (** * 1. The noise, its measurability and its bound *)

  (** The sampled target less the Bellman operator on Q-functions. *)
  Definition qnoise `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (sa : {s : X & A s}) (z : Ω) : R
    := qtarget inh reward γ (Q k z) sa (ns k sa z) - bellman_q inh t reward γ (Q k z) sa.

  Lemma bellman_q_target `{lem : ExcludedMiddle} `{ua : Univalence} (Q : {s : X & A s} -> R) (sa : {s : X & A s})
    : bellman_q inh t reward γ Q sa = pmf_expect (t sa.1 sa.2) (qtarget inh reward γ Q sa).
  Proof.
    destruct sa as [s a]. exact (bellman_q_expect inh t reward γ Q s a).
  Qed.

  Lemma qtarget_measurable `{lem : ExcludedMiddle} `{ua : Univalence}
    (hns : forall k sa x, F (S k) (fun z => Build_HProp (ns k sa z = x)))
    (ma : forall sa, IsAdapted F (fun k => alpha k sa))
    (k : nat) (sa : {s : X & A s}) (x : X)
    : @IsMeasurableMap Ω R (F k) _ (fun z => qtarget inh reward γ (Q k z) sa x).
  Proof.
    pose proof (@measurable_amax Ω (F k) (filtration_sigma k) _ _ (A x) _
                  (fun a z => qlearn inh reward γ ns alpha Q0 k (x; a) z)
                  (fun a => qlearn_adapted inh reward γ F ns alpha Q0 hns ma (x; a) k) (inh x)) as mm.
    unfold qtarget, qmax.
    exact (@measurable_real_plus Ω (F k) _ _ _ _ _ (measurable_real_const (H := F k) _)
             (@measurable_real_scal Ω (F k) _ _ _ γ _ mm)).
  Qed.

  Lemma qtarget_bounds_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (Rm B : R)
    (hγ : 0 ≤ γ)
    (hR : forall s a x, Rabs (reward s a x) ≤ Rm)
    (hQ0 : forall sa, Rabs (Q0 sa) ≤ B)
    (hB : Rm + γ * B ≤ B)
    (ha : forall k sa z, (0 ≤ alpha k sa z) * (alpha k sa z ≤ 1))
    (k : nat) (sa : {s : X & A s}) (x : X) (z : Ω)
    : (- B ≤ qtarget inh reward γ (Q k z) sa x) * (qtarget inh reward γ (Q k z) sa x ≤ B).
  Proof.
    exact (qtarget_bounds inh reward γ Rm B hγ hB hR (Q k z)
             (fun sa' => qlearn_bounds inh reward γ ns alpha Q0 Rm B hγ hB ha hR hQ0 k sa' z) sa x).
  Qed.

  Lemma qtarget_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (Rm B : R)
    (hγ : 0 ≤ γ)
    (hR : forall s a x, Rabs (reward s a x) ≤ Rm)
    (hQ0 : forall sa, Rabs (Q0 sa) ≤ B)
    (hB : Rm + γ * B ≤ B)
    (ha : forall k sa z, (0 ≤ alpha k sa z) * (alpha k sa z ≤ 1))
    (k : nat) (sa : {s : X & A s}) (x : X) (z : Ω)
    : Rabs (qtarget inh reward γ (Q k z) sa x) ≤ B.
  Proof.
    destruct (qtarget_bounds_at Rm B hγ hR hQ0 hB ha k sa x z) as [l u]. exact (Rabs_le _ _ l u).
  Qed.

  Lemma bellman_measurable `{lem : ExcludedMiddle} `{ua : Univalence}
    (hns : forall k sa x, F (S k) (fun z => Build_HProp (ns k sa z = x)))
    (ma : forall sa, IsAdapted F (fun k => alpha k sa))
    (k : nat) (sa : {s : X & A s})
    : @IsMeasurableMap Ω R (F k) _ (fun z => bellman_q inh t reward γ (Q k z) sa).
  Proof.
    refine (transport (@IsMeasurableMap Ω R (F k) _) (path_forall _ _ (fun z => (bellman_q_target (Q k z) sa)^)) _).
    exact (@measurable_pmf_expect X Ω (F k) (filtration_sigma k) _ _ (t sa.1 sa.2)
             (fun x z => qtarget inh reward γ (Q k z) sa x) (qtarget_measurable hns ma k sa)).
  Qed.

  Lemma qnoise_measurable `{lem : ExcludedMiddle} `{ua : Univalence}
    (hns : forall k sa x, F (S k) (fun z => Build_HProp (ns k sa z = x)))
    (ma : forall sa, IsAdapted F (fun k => alpha k sa))
    (k : nat) (sa : {s : X & A s}) : @IsMeasurableMap Ω R (F (S k)) _ (qnoise k sa).
  Proof.
    pose proof (fun f mf => measurable_filtration_le F k (S k) (leq_succ_r (leq_refl k)) f mf) as up.
    exact (@measurable_real_plus Ω (F (S k)) _ _ _ _ _
             (@measurable_select Ω (F (S k)) (filtration_sigma (S k)) _ _ X _ (ns k sa) (hns k sa)
                (fun x z => qtarget inh reward γ (Q k z) sa x) (fun x => up _ (qtarget_measurable hns ma k sa x)))
             (@measurable_real_opp Ω (F (S k)) _ _ _ _ (up _ (bellman_measurable hns ma k sa)))).
  Qed.

  Lemma qnoise_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (Rm B : R)
    (hγ : 0 ≤ γ)
    (hR : forall s a x, Rabs (reward s a x) ≤ Rm)
    (hQ0 : forall sa, Rabs (Q0 sa) ≤ B)
    (hB : Rm + γ * B ≤ B)
    (ha : forall k sa z, (0 ≤ alpha k sa z) * (alpha k sa z ≤ 1))
    (k : nat) (sa : {s : X & A s}) (z : Ω) : Rabs (qnoise k sa z) ≤ B + B.
  Proof.
    destruct (qtarget_bounds_at Rm B hγ hR hQ0 hB ha k sa (ns k sa z) z) as [l u].
    pose proof (pmf_expect_upper (t sa.1 sa.2) B _ (fun x => snd (qtarget_bounds_at Rm B hγ hR hQ0 hB ha k sa x z))) as bu.
    pose proof (pmf_expect_lower (t sa.1 sa.2) (- B) _ (fun x => fst (qtarget_bounds_at Rm B hγ hR hQ0 hB ha k sa x z))) as bl.
    rewrite <- bellman_q_target in bu, bl.
    unfold qnoise. apply Rabs_le; linarith.
  Qed.

  Global Instance islp_qnoise `{lem : ExcludedMiddle} `{ua : Univalence} {IsProbabilityMeasure0 : IsProbabilityMeasure P}
    (hns : forall k sa x, F (S k) (fun z => Build_HProp (ns k sa z = x)))
    (ma : forall sa, IsAdapted F (fun k => alpha k sa))
    (Rm B : R)
    (hγ : 0 ≤ γ)
    (hR : forall s a x, Rabs (reward s a x) ≤ Rm)
    (hQ0 : forall sa, Rabs (Q0 sa) ≤ B)
    (hB : Rm + γ * B ≤ B)
    (ha : forall k sa z, (0 ≤ alpha k sa z) * (alpha k sa z ≤ 1))
    (k : nat) (sa : {s : X & A s}) : IsLp (pmeasure P) 2 (qnoise k sa).
  Proof.
    exact (@islp_bounded Ω _ _ (pmeasure P) (fun U => of_real_ne_infty (P U)) _ _ _ (qnoise k sa)
             (measurable_of_sub _ (filtration_sub (S k)) _ (qnoise_measurable hns ma k sa))
             (Rabs (B + B)) (Rabs_pos _) (fun z => Rle_trans _ _ _ (qnoise_abs_le Rm B hγ hR hQ0 hB ha k sa z) (Rle_abs _))).
  Qed.

  (** * 2. The conditional expectation of the noise *)

  Theorem qnoise_cond_exp `{lem : ExcludedMiddle} `{ua : Univalence} {IsProbabilityMeasure0 : IsProbabilityMeasure P}
    (hns : forall k sa x, F (S k) (fun z => Build_HProp (ns k sa z = x)))
    (ma : forall sa, IsAdapted F (fun k => alpha k sa))
    (hind : forall k sa x U, F k U -> P (U ⊓ (fun z => Build_HProp (ns k sa z = x)))
                                     = P U * P (fun z => Build_HProp (ns k sa z = x)))
    (hdist : forall k sa x, P (fun z => Build_HProp (ns k sa z = x))
                            = pmf_expect (t sa.1 sa.2) (fun y => point_ind y x))
    (Rm B : R)
    (hγ : 0 ≤ γ)
    (hR : forall s a x, Rabs (reward s a x) ≤ Rm)
    (hQ0 : forall sa, Rabs (Q0 sa) ≤ B)
    (hB : Rm + γ * B ≤ B)
    (ha : forall k sa z, (0 ≤ alpha k sa z) * (alpha k sa z ≤ 1))
    (k : nat) (sa : {s : X & A s})
    : cond_exp (pmeasure P) (F k) (filtration_sigma k) (filtration_sub k) (l2_class (pmeasure P) (qnoise k sa)
        (IsLp0 := islp_qnoise hns ma Rm B hγ hR hQ0 hB ha k sa))
      = zero_l2 (pmeasure P).
  Proof.
    pose proof (merely_equiv_fin X) as e. revert e. refine (Trunc_rec _). intros e.
    pose (Bj := fun j z => Build_HProp (ns k sa z = e^-1 j)).
    pose (g := fun j z => qtarget inh reward γ (Q k z) sa (e^-1 j)).
    pose (mB := fun j => filtration_sub (S k) _ (hns k sa (e^-1 j)) : is_measurable (Bj j)).
    pose (mg := fun j => qtarget_measurable hns ma k sa (e^-1 j) : @IsMeasurableMap Ω R (F k) _ (g j)).
    pose (hg := fun j z => qtarget_abs_le Rm B hγ hR hQ0 hB ha k sa (e^-1 j) z : Rabs (g j z) ≤ B).
    pose (lt := islp_sum_rind P (F k) (filtration_sub k) _ Bj mB g mg B hg).
    pose (lb := islp_sum_prob P (F k) (filtration_sub k) _ Bj g mg B hg).
    pose proof (cond_exp_indep_sum P (F k) (filtration_sigma k) (filtration_sub k) _ Bj mB
                  (fun j => hind k sa (e^-1 j)) g mg B hg lt lb) as hs.
    (** The sampled target and the Bellman operator as sums over the next states. *)
    assert (pt : forall z, qtarget inh reward γ (Q k z) sa (ns k sa z) = sum_fin _ (fun j => g j z * rind (Bj j) z)).
    { intros z. rewrite (select_sum e (qtarget inh reward γ (Q k z) sa) (ns k sa z)). apply sum_fin_ext; intros j.
      unfold Bj. rewrite (rind_point (ns k sa) (e^-1 j) z). reflexivity. }
    assert (pb : forall z, bellman_q inh t reward γ (Q k z) sa = sum_fin _ (fun j => g j z * P (Bj j))).
    { intros z. rewrite bellman_q_target, (pmf_expect_select e). apply sum_fin_ext; intros j.
      unfold Bj. rewrite (hdist k sa (e^-1 j)). reflexivity. }
    assert (mb : @IsMeasurableMap Ω R (F k) _ (fun z => sum_fin _ (fun j => g j z * P (Bj j))))
      by exact (transport (@IsMeasurableMap Ω R (F k) _) (path_forall _ _ pb) (bellman_measurable hns ma k sa)).
    pose (a := lp_class (pmeasure P) 2 (Build_LpFun (pmeasure P) 2 _ lt)).
    pose (b := lp_class (pmeasure P) 2 (Build_LpFun (pmeasure P) 2 _ lb)).
    pose (Ek := cond_exp (pmeasure P) (F k) (filtration_sigma k) (filtration_sub k)).
    transitivity (Ek (a + lp_scal (pmeasure P) 2 (- (1 : R)) b)).
    { apply ap. refine (lp_class_eq _ 2 _ _ (ae_of_all _ _ (fun z => _))). cbn. unfold qnoise.
      rewrite pt, pb. cring_paths. }
    refine (cond_exp_plus (pmeasure P) (F k) _ _ a _ @ _).
    pose proof (cond_exp_scalar (pmeasure P) (F k) (filtration_sigma k) (filtration_sub k) (- (1 : R)) b) as cs.
    refine (ap (fun v => Ek a + v) cs @ _).
    unfold Ek. rewrite hs.
    rewrite (cond_exp_of_mem (pmeasure P) (F k) _ _ b
               (snd (l2_sub_iff (pmeasure P) (F k) _) (tr (Build_LpFun (pmeasure P) 2 _ lb; (mb, idpath))))).
    refine (lp_class_eq _ 2 _ _ (ae_of_all _ _ (fun z => _))). cbn. cring_paths.
  Qed.

End Noise.

(** * 3. Examples *)

Section Examples.

  Context {X : Type} {A : X -> Type} `{forall s, Finite (A s)} (inh : forall s, merely (A s))
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R) (γ : R)
    {Ω : Type} (ns : nat -> {s : X & A s} -> Ω -> X) (alpha : nat -> {s : X & A s} -> Ω -> R)
    (Q0 : {s : X & A s} -> R).

  (** At step [0] the noise is the target at the sampled state less the Bellman operator on [Q₀]. *)
  Example qnoise_zero `{lem : ExcludedMiddle} `{ua : Univalence} (sa : {s : X & A s}) (z : Ω)
    : qnoise inh t reward γ ns alpha Q0 0 sa z
      = qtarget inh reward γ Q0 sa (ns 0%nat sa z) - bellman_q inh t reward γ Q0 sa
    := idpath.

End Examples.

