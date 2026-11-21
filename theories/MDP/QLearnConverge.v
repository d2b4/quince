(** Q-learning converges almost surely to the fixed point of the Bellman
    operator on Q-functions. Let
    [Qₜ₊₁(s, a) = (1 - αₜ(s, a)) Qₜ(s, a) + αₜ(s, a) (r(s, a, s') + γ max_b Qₜ(s', b))]
    with the next state [s'] sampled independently of the past with the
    transition probabilities ([MDP/QLearnNoise]), [0 ≤ αₜ ≤ 1],
    [Σₜ αₜ(s, a)] divergent and [Σₜ αₜ(s, a)²] bounded almost surely. Then
    [Qₜ] tends to the fixed point [Q*] of the Bellman operator on
    Q-functions almost surely, at every state-action pair; for the
    optimal Q-function see [MDP/QLearnOptimal].

    Over an equivalence of the state-action pairs with [Fin n], the error
    [xₜ = Qₜ - Q*] satisfies the recursion of [MDP/JaakkolaBounded] with
    [βₜ = αₜ], the drift the Bellman operator's [Qₜ] less [Q*] and the
    noise the sampled target less the Bellman operator. The Bellman
    operator is a [γ]-contraction in the maximum norm ([MDP/QValues]),
    so the drift is at most [γ ‖xₜ‖]; the noise has conditional mean
    zero ([MDP/QLearnNoise]) and conditional second moment at most
    [(B + B)²] ([MDP/QLearnMoment]); the iterates are bounded by [B]
    ([MDP/QLearnIterates]).

    Re-proved from FormalML (QLearn/jaakkola_vector, [qlearn_jaakkola],
    lines 6606-7582, and [Jaakkola_alpha_uniformly_fintype], lines
    6320-6556 read; the module names no author; IBM's FormalML project).
    Changes: the bounded form of the theorem in place of the unbounded
    one, the iterates being bounded; an equivalence of the state-action
    pairs with [Fin n] given, in place of an isomorphism with vectors; [0 ≤ γ < 1] with the factor [(1 + γ)/2], so
    [γ = 0] included; [Σ αₜ²] bounded, its tails bounded, or, as
    upstream, converging uniformly.

    Contents:
    1. The error and its recursion
    2. The hypotheses of the theorem
    3. Convergence
    4. Examples

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/jaakkola_vector
    (`qlearn_jaakkola`, lines 6606-7582, and
    `Jaakkola_alpha_uniformly_fintype`, lines 6320-6556 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 7583 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations Orders Subsets RangeSum
  Projective CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes Counting.
From Quince.Reals Require Import Axioms Derived Inequalities Abs
  AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra ProductDivergent.
From Quince.Topology Require Import Contraction SupMetric.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries MeasurableReal AlmostEverywhere LpIntegrable
  CondExpPos UniformAE.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import Pmf PmfExpectation PmfSelect QValues
  TsitsiklisNorm JaakkolaBounded JaakkolaEventually QLearnIterates QLearnNoise
  QLearnMoment.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** The square in the moment bound is at least 1. *)
Lemma one_le_square `{lem : ExcludedMiddle} `{ua : Univalence}
    (v : R) (hv : 0 ≤ v) : 1 ≤ (1 + v) * (1 + v).
Proof.
  assert (q : (1 + v) * (1 + v) = 1 + (v + v) + v * v) by cring_paths.
  rewrite q. pose proof (Rle_0_sqr v). linarith.
Qed.

(** * 1. The error and its recursion *)

Section Converge.

  Context `{HasTrChoice 0 nat} {X : Type} `{Finite X} {A : X -> Type}
    `{forall s, Finite (A s)} (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R).
  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R) (F : nat -> (Ω -> HProp) -> Type)
    `{!IsFiltration F} (ns : nat -> {s : X & A s} -> Ω -> X)
    (alpha : nat -> {s : X & A s} -> Ω -> R) (Q0 : {s : X & A s} -> R) (Rm B : R) (hγ : 0 ≤ γ)
    (hγ1 : γ < 1) (hB : Rm + γ * B ≤ B)
    (ha : forall k sa z, (0 ≤ alpha k sa z) * (alpha k sa z ≤ 1)).
  Context {n : nat} (e : {s : X & A s} <~> Fin n) (Qs : {s : X & A s} -> R).

  Local Notation Q k z := (fun sa' => qlearn inh reward γ ns alpha Q0 k sa' z).
  (** The error, the step sizes, the noise and the drift, as coordinates over [Fin n]. *)
  Local Notation xq := (fun k i z => qlearn inh reward γ ns alpha Q0 k (e^-1 i) z - Qs (e^-1 i)).
  Local Notation aq := (fun k i z => alpha k (e^-1 i) z).
  Local Notation wq := (fun k i z => qnoise inh t reward γ ns alpha Q0 k (e^-1 i) z).
  Local Notation Fq := (fun k i z => bellman_q inh t reward γ (Q k z) (e^-1 i) - Qs (e^-1 i)).
  Local Notation Am := ((B + B) * (B + B)).

  Lemma qerr_rec `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (i : Fin n) (z : Ω)
    : xq (S k) i z = (1 - aq k i z) * xq k i z + aq k i z * (Fq k i z + wq k i z).
  Proof. cbn beta. unfold qnoise. simpl qlearn. cring_paths. Qed.

  (** The distance of [Qₖ] from [Q*] is the maximum norm of the error. *)
  Lemma sup_dist_vmax `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (z : Ω) : sup_dist (Q k z) Qs = vmax_abs n (fun j => xq k j z).
  Proof.
    apply Rle_antisym.
    - apply sup_dist_le; [exact (vmax_abs_nonneg n _) |]. intros sa.
      pose proof (vmax_abs_ge n (fun j => xq k j z) (e sa)) as h. cbn beta in h.
      rewrite (eissect e sa) in h. exact h.
    - apply vmax_abs_le; [exact (sup_dist_nonneg _ _) |]. intros j.
      exact (coord_le_sup_dist (Q k z) Qs (e^-1 j)).
  Qed.

  Lemma drift_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hQs : bellman_q inh t reward γ Qs = Qs) (k : nat) (i : Fin n) (z : Ω)
    : Rabs (Fq k i z) ≤ (1 + γ) / 2 * vmax_abs n (fun j => xq k j z).
  Proof.
    cbn beta. rewrite <- (ap10 hQs (e^-1 i)).
    pose proof (coord_le_sup_dist (bellman_q inh t reward γ (Q k z)) (bellman_q inh t reward γ Qs) (e^-1 i)) as h1.
    pose proof (contraction_dist (IsContraction := iscontraction_bellman_q inh t reward γ hγ hγ1) (Q k z) Qs) as h2.
    pose proof (Rle_rewrite_r (sup_dist_vmax k z) (Rle_refl _)) as h3. pose proof (vmax_abs_nonneg n (fun j => xq k j z)) as h4.
    pose proof (Rmult_le_compat_l _ _ _ hγ h3) as h5.
    assert (h6 : γ * vmax_abs n (fun j => xq k j z) ≤ (1 + γ) / 2 * vmax_abs n (fun j => xq k j z)).
    { apply Rmult_le_compat_r; [exact h4 | linarith]. }
    exact (Rle_trans _ _ _ h1 (Rle_trans _ _ _ h2 (Rle_trans _ _ _ h5 h6))).
  Qed.

  (** * 2. The hypotheses of the theorem *)

  Lemma qerr_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (hR : forall s a x, Rabs (reward s a x) ≤ Rm) (hQ0 : forall sa, Rabs (Q0 sa) ≤ B)
      (z : Ω) : merely {c : R & forall k i, Rabs (xq k i z) ≤ c}.
  Proof.
    refine (tr (B + vmax_abs n (fun j => Qs (e^-1 j)); fun k i => _)).
    pose proof (qlearn_abs_le inh reward γ ns alpha Q0 Rm B hγ hB ha hR hQ0 k (e^-1 i) z) as h1.
    pose proof (vmax_abs_ge n (fun j => Qs (e^-1 j)) i) as h2. cbn beta in h2.
    destruct (Rabs_le_bounds _ _ h1) as [l1 u1]. destruct (Rabs_le_bounds _ _ h2) as [l2 u2].
    apply Rabs_le; linarith.
  Qed.

  Lemma qerr_moment `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hns : forall k sa x, F (S k) (fun z => Build_HProp (ns k sa z = x)))
      (ma : forall sa, IsAdapted F (fun k => alpha k sa))
      (hind : forall k sa x U, F k U -> P (U ⊓ (fun z => Build_HProp (ns k sa z = x)))
                                     = P U * P (fun z => Build_HProp (ns k sa z = x)))
      (hdist : forall k sa x, P (fun z => Build_HProp (ns k sa z = x))
                            = pmf_expect (t sa.1 sa.2) (fun y => point_ind y x))
      (hR : forall s a x, Rabs (reward s a x) ≤ Rm) (hQ0 : forall sa, Rabs (Q0 sa) ≤ B)
      (k : nat) (i : Fin n)
    : {h : Ω -> ennreal
       & prod (is_cond_exp_pos (pmeasure P) (F k) (fun z => of_real (wq k i z * wq k i z)) h)
           (ae (pmeasure P) (fun z => h z ≤ of_real
              (Am * ((1 + vmax_abs n (fun j => xq k j z)) * (1 + vmax_abs n (fun j => xq k j z))))))}.
  Proof.
    refine (_; (qnoise_moment inh t reward γ P F ns alpha Q0 Rm B hγ hB ha hns ma hind hdist hR hQ0 k (e^-1 i),
                ae_of_all _ _ (fun z => _))).
    pose proof (vmax_abs_nonneg n (fun j => xq k j z)) as hv.
    pose proof (qmoment_le inh t reward γ ns alpha Q0 Rm B hγ hB ha hR hQ0 k (e^-1 i) z) as h1.
    pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr (B + B)) (one_le_square _ hv)) as h2.
    rewrite Rmult_1_r in h2.
    exact (of_real_le _ _ (Rle_trans _ _ _ h1 h2)).
  Qed.

  (** * 3. Convergence *)

  (** The iterates tend to [Q*] once the error tends to 0. *)
  Lemma qlearn_cv_of_err `{lem : ExcludedMiddle} `{ua : Univalence}
      (h : ae (pmeasure P) (fun z => forall i, Un_cv (fun k => xq k i z) 0))
    : ae (pmeasure P) (fun z => forall sa, Un_cv (fun k => qlearn inh reward γ ns alpha Q0 k sa z) (Qs sa)).
  Proof.
    refine (ae_mono _ _ _ (fun z hz sa => _) h).
    pose proof (hz (e sa)) as c. cbn beta in c. rewrite (eissect e sa) in c.
    refine (transport (Un_cv _) (Rplus_0_l (Qs sa)) (Un_cv_ext _ _ _ (fun k => _) (CV_plus _ _ _ _ c (Un_cv_const (Qs sa))))).
    cring_paths.
  Qed.

  Lemma factor_pos `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < (1 + γ) / 2.
  Proof. linarith. Qed.

  Lemma factor_lt_1 `{lem : ExcludedMiddle} `{ua : Univalence} : (1 + γ) / 2 < 1.
  Proof. linarith. Qed.

  Lemma qerr0_measurable `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : Fin n) : @IsMeasurableMap Ω R (F 0%nat) _ (xq 0%nat i).
  Proof. exact (measurable_real_const (H := F 0%nat) (Q0 (e^-1 i) - Qs (e^-1 i))). Qed.

  Lemma drift_measurable `{lem : ExcludedMiddle} `{ua : Univalence}
      (hns : forall k sa x, F (S k) (fun z => Build_HProp (ns k sa z = x)))
      (ma : forall sa, IsAdapted F (fun k => alpha k sa))
      (k : nat) (i : Fin n) : @IsMeasurableMap Ω R (F (S k)) _ (Fq k i).
  Proof.
    pose proof (measurable_filtration_le F k (S k) (leq_succ_r (leq_refl k)) _
                  (bellman_measurable inh t reward γ F ns alpha Q0 hns ma k (e^-1 i))) as m.
    exact (@measurable_real_plus Ω (F (S k)) _ _ _ _ _ m (measurable_real_const (H := F (S k)) (- Qs (e^-1 i)))).
  Qed.

  Lemma steps_diverge `{lem : ExcludedMiddle} `{ua : Univalence}
      (hdiv : ae (pmeasure P) (fun z => forall sa, cv_infty (sum_range (fun k => alpha k sa z))))
      : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun k => aq k i z))).
  Proof. exact (ae_mono _ _ (fun z => forall i, cv_infty (sum_range (fun k => aq k i z))) (fun z h i => h (e^-1 i)) hdiv). Qed.

  #[local] Instance islp_wq `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hns : forall k sa x, F (S k) (fun z => Build_HProp (ns k sa z = x)))
      (ma : forall sa, IsAdapted F (fun k => alpha k sa))
      (hR : forall s a x, Rabs (reward s a x) ≤ Rm) (hQ0 : forall sa, Rabs (Q0 sa) ≤ B)
      (k : nat) (i : Fin n) : IsLp (pmeasure P) 2 (wq k i)
    := islp_qnoise inh t reward γ P F ns alpha Q0 hns ma Rm B hγ hR hQ0 hB ha k (e^-1 i).

  (** Q-learning converges to [Q*] when the tails of [Σ αₜ(s, a)²] from one [N] on are bounded
      almost surely, by [MDP/JaakkolaBounded] applied to the error. *)
  Theorem qlearn_converges_tails `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hns : forall k sa x, F (S k) (fun z => Build_HProp (ns k sa z = x)))
      (ma : forall sa, IsAdapted F (fun k => alpha k sa))
      (hind : forall k sa x U, F k U -> P (U ⊓ (fun z => Build_HProp (ns k sa z = x)))
                                     = P U * P (fun z => Build_HProp (ns k sa z = x)))
      (hdist : forall k sa x, P (fun z => Build_HProp (ns k sa z = x))
                            = pmf_expect (t sa.1 sa.2) (fun y => point_ind y x))
      (hR : forall s a x, Rabs (reward s a x) ≤ Rm) (hQ0 : forall sa, Rabs (Q0 sa) ≤ B)
      (hdiv : ae (pmeasure P) (fun z => forall sa, cv_infty (sum_range (fun k => alpha k sa z))))
      (hQs : bellman_q inh t reward γ Qs = Qs) (eps : R) (N : nat)
    (hT : forall sa, ae (pmeasure P) (fun z => forall M, sum_range (fun k => alpha (N + k)%nat sa z
                                                                           * alpha (N + k)%nat sa z) M ≤ eps))
    : ae (pmeasure P) (fun z => forall sa, Un_cv (fun k => qlearn inh reward γ ns alpha Q0 k sa z) (Qs sa)).
  Proof.
    apply qlearn_cv_of_err.
    exact (jaakkola_bounded_uniform P F (fun k i z => qlearn inh reward γ ns alpha Q0 k (e^-1 i) z - Qs (e^-1 i))
       (fun k i z => alpha k (e^-1 i) z) (fun k i z => alpha k (e^-1 i) z)
       (fun k i z => qnoise inh t reward γ ns alpha Q0 k (e^-1 i) z)
       (fun k i z => bellman_q inh t reward γ (fun sa' => qlearn inh reward γ ns alpha Q0 k sa' z) (e^-1 i)
                     - Qs (e^-1 i))
       ((1 + γ) / 2) ((B + B) * (B + B)) factor_pos factor_lt_1 (Rle_0_sqr _)
       qerr_rec qerr0_measurable (fun i => ma (e^-1 i)) (fun i => ma (e^-1 i))
       (drift_measurable hns ma)
       (fun k i => qnoise_measurable inh t reward γ F ns alpha Q0 hns ma k (e^-1 i)) (ae_of_all _ _ (fun z k i => ha k (e^-1 i) z))
       (ae_of_all _ _ (fun z k i => fst (ha k (e^-1 i) z))) (ae_of_all _ _ (fun z k i => Rle_refl _))
       (steps_diverge hdiv)
       (fun k i => qnoise_cond_exp inh t reward γ P F ns alpha Q0 hns ma hind hdist Rm B hγ hR hQ0 hB ha k (e^-1 i)) (qerr_moment hns ma hind hdist hR hQ0) (ae_of_all _ _ (fun z k i => (drift_le hQs) k i z)) (ae_of_all _ _ (qerr_bounded hR hQ0))
       eps N (fun i => hT (e^-1 i))).
  Qed.

  (** The same when [Σ αₜ(s, a)²] is bounded almost surely: its tails from 0. *)
  Theorem qlearn_converges `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hns : forall k sa x, F (S k) (fun z => Build_HProp (ns k sa z = x)))
      (ma : forall sa, IsAdapted F (fun k => alpha k sa))
      (hind : forall k sa x U, F k U -> P (U ⊓ (fun z => Build_HProp (ns k sa z = x)))
                                     = P U * P (fun z => Build_HProp (ns k sa z = x)))
      (hdist : forall k sa x, P (fun z => Build_HProp (ns k sa z = x))
                            = pmf_expect (t sa.1 sa.2) (fun y => point_ind y x))
      (hR : forall s a x, Rabs (reward s a x) ≤ Rm) (hQ0 : forall sa, Rabs (Q0 sa) ≤ B)
      (hdiv : ae (pmeasure P) (fun z => forall sa, cv_infty (sum_range (fun k => alpha k sa z))))
      (hQs : bellman_q inh t reward γ Qs = Qs) (Cb : R)
    (hC : forall sa, ae (pmeasure P) (fun z => forall N, sum_range (fun k => alpha k sa z * alpha k sa z) N ≤ Cb))
    : ae (pmeasure P) (fun z => forall sa, Un_cv (fun k => qlearn inh reward γ ns alpha Q0 k sa z) (Qs sa)).
  Proof. exact (qlearn_converges_tails hns ma hind hdist hR hQ0 hdiv hQs Cb 0%nat hC). Qed.

  (** Upstream's form: the sums of [αₜ(s, a)²] converge uniformly almost everywhere. *)
  Theorem qlearn_converges_uniformly `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hns : forall k sa x, F (S k) (fun z => Build_HProp (ns k sa z = x)))
      (ma : forall sa, IsAdapted F (fun k => alpha k sa))
      (hind : forall k sa x U, F k U -> P (U ⊓ (fun z => Build_HProp (ns k sa z = x)))
                                     = P U * P (fun z => Build_HProp (ns k sa z = x)))
      (hdist : forall k sa x, P (fun z => Build_HProp (ns k sa z = x))
                            = pmf_expect (t sa.1 sa.2) (fun y => point_ind y x))
      (hR : forall s a x, Rabs (reward s a x) ≤ Rm) (hQ0 : forall sa, Rabs (Q0 sa) ≤ B)
      (hdiv : ae (pmeasure P) (fun z => forall sa, cv_infty (sum_range (fun k => alpha k sa z))))
      (hQs : bellman_q inh t reward γ Qs = Qs) (L : {s : X & A s} -> Ω -> R)
    (hU : forall sa, uniform_ae_cv (pmeasure P) (fun m z => sum_range (fun k => alpha k sa z * alpha k sa z) m) (L sa))
    : ae (pmeasure P) (fun z => forall sa, Un_cv (fun k => qlearn inh reward γ ns alpha Q0 k sa z) (Qs sa)).
  Proof.
    pose (u sa := uniform_ae_tail_le (pmeasure P) (fun k z => alpha k sa z) (L sa) (hU sa)).
    set (N := (fin_nat_bound n (fun i => (u (e^-1 i)).1)).1).
    refine (qlearn_converges_tails hns ma hind hdist hR hQ0 hdiv hQs 1 N (fun sa => _)).
    assert (hN : ((u sa).1 <= N)%nat).
    { pose proof ((fin_nat_bound n (fun i => (u (e^-1 i)).1)).2 (e sa)) as l. cbn beta in l.
      rewrite (eissect e sa) in l. exact l. }
    refine (ae_mono _ _ _ (fun z h M => _) ((u sa).2 N hN)).
    refine (transport (fun r => r ≤ 1) (ap (fun f => sum_range f M) (path_forall _ _ (fun k => _))) (h M)).
    exact (ap (fun m => alpha m sa z * alpha m sa z) (nat_add_comm k N)).
  Qed.
End Converge.

(** * 4. Examples *)

(** For [γ = 0] the drift is bounded by half the error, the factor [(1 + γ)/2] being [1/2]. *)
Example factor_at_zero `{lem : ExcludedMiddle} `{ua : Univalence} : (1 + 0) / 2 = / 2 :> R.
Proof. cring_paths. Qed.

(** The square [(1 + v)²] of the moment bound is at least 1, here at [v = 0]. *)
Example one_le_square_zero `{lem : ExcludedMiddle} `{ua : Univalence} : (1 : R) ≤ (1 + 0) * (1 + 0)
  := one_le_square 0 (Rle_refl 0).
