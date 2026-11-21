(** The iterates of Q-learning on a finite MDP. At step [k], for each
    state-action pair [(s, a)], a next state [s'] is sampled and

    [Qₖ₊₁(s, a) = (1 - αₖ(s, a)) Qₖ(s, a) + αₖ(s, a) (r(s, a, s') + γ max_b Qₖ(s', b))].

    The reward is a function of the next state, as in [MDP/Mdp], so the
    sampled next states are the only randomness. When [0 ≤ αₖ ≤ 1], the
    iterates stay within any [B] with [|Q₀| ≤ B] and [R + γB ≤ B], for
    [R] a bound on the rewards: the target lies in [[-B, B]] when [Qₖ]
    does, and [Qₖ₊₁] is a convex combination. When each sample is
    measurable one step on and the step sizes are adapted, the iterates
    are adapted, the target being a function of a finitely valued sample
    ([Measure/MeasurableSelect]).

    Re-proved from FormalML (QLearn/Tsitsiklis, [qlearn_Q],
    [qlearn_Q_rv], [qlearn_Qmin], [rv_qmin1], lines 9207-9300 and
    9440-10010 read; the module names no author; IBM's FormalML
    project).
    Changes: rewards, maximised, in place of costs, minimised; the
    reward a function of the sampled next state, so no separate cost
    process; the samples measurable through their level sets; the bound
    on the iterates added, which upstream does not state.

    Contents:
    1. The iterates
    2. The bound
    3. Adaptedness
    4. Examples

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/Tsitsiklis (`qlearn_Q`,
    `qlearn_Q_rv`, `qlearn_Qmin`, `rv_qmin1`, lines 9207-9300 and 9440-10010
    read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 11973 upstream
    lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Orders CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Inequalities Abs
  AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import FiniteArgmax.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal MeasurableSelect.
From Quince.Probability Require Import Filtration.
From Quince.MDP Require Import QValues.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The iterates *)

Section Iterates.

  Context {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (reward : forall s, A s -> X -> R) (γ : R).
  Context {Ω : Type} (ns : nat -> {s : X & A s} -> Ω -> X) (alpha : nat -> {s : X & A s} -> Ω -> R)
    (Q0 : {s : X & A s} -> R).

  (** The sampled target at next state [x]: [r(s, a, x) + γ max_b Q(x, b)]. *)
  Definition qtarget `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : {s : X & A s} -> R) (sa : {s : X & A s}) (x : X) : R
    := reward sa.1 sa.2 x + γ * qmax inh Q x.

  Fixpoint qlearn `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) : {s : X & A s} -> Ω -> R
    := match k with
       | 0%nat => fun sa _ => Q0 sa
       | S k => fun sa z => (1 - alpha k sa z) * qlearn k sa z
                            + alpha k sa z * qtarget (fun sa' => qlearn k sa' z) sa (ns k sa z)
       end.

  (** * 2. The bound *)

  Context (Rm B : R) (hγ : 0 ≤ γ) (hB : Rm + γ * B ≤ B)
    (ha : forall k sa z, (0 ≤ alpha k sa z) * (alpha k sa z ≤ 1)).

  Lemma qmax_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : {s : X & A s} -> R) (hQ : forall sa, (- B ≤ Q sa) * (Q sa ≤ B)) (x : X)
    : (- B ≤ qmax inh Q x) * (qmax inh Q x ≤ B).
  Proof.
    split.
    - refine (Trunc_rec (fun a => _) (inh x)).
      exact (Rle_trans _ _ _ (fst (hQ (x; a))) (amax_ge (fun b => Q (x; b)) (inh x) a)).
    - exact (amax_le (fun b => Q (x; b)) (inh x) B (fun b => snd (hQ (x; b)))).
  Qed.

  Lemma qtarget_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
      (hR : forall s a x, Rabs (reward s a x) ≤ Rm)
      (Q : {s : X & A s} -> R) (hQ : forall sa, (- B ≤ Q sa) * (Q sa ≤ B))
    (sa : {s : X & A s}) (x : X)
    : (- B ≤ qtarget Q sa x) * (qtarget Q sa x ≤ B).
  Proof.
    destruct (qmax_bounds Q hQ x) as [q0 q1].
    destruct (Rabs_le_bounds _ _ (hR sa.1 sa.2 x)) as [r0 r1].
    pose proof (Rmult_le_compat_l _ _ _ hγ q1) as u1.
    pose proof (Rmult_le_compat_l _ _ _ hγ q0) as u0.
    assert (e : γ * - B = - (γ * B)) by cring_paths. rewrite e in u0.
    unfold qtarget. split; linarith.
  Qed.

  Theorem qlearn_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
      (hR : forall s a x, Rabs (reward s a x) ≤ Rm) (hQ0 : forall sa, Rabs (Q0 sa) ≤ B)
      (k : nat) (sa : {s : X & A s}) (z : Ω)
    : (- B ≤ qlearn k sa z) * (qlearn k sa z ≤ B).
  Proof.
    revert sa. induction k as [| k IH]; intros sa.
    - exact (Rabs_le_bounds _ _ (hQ0 sa)).
    - cbn. destruct (IH sa) as [q0 q1].
      destruct (qtarget_bounds hR (fun sa' => qlearn k sa' z) IH sa (ns k sa z)) as [t0 t1].
      destruct (ha k sa z) as [a0 a1].
      assert (b0 : 0 ≤ 1 - alpha k sa z) by linarith.
      pose proof (Rmult_le_compat_l _ _ _ b0 q1) as u1. pose proof (Rmult_le_compat_l _ _ _ b0 q0) as u0.
      pose proof (Rmult_le_compat_l _ _ _ a0 t1) as v1. pose proof (Rmult_le_compat_l _ _ _ a0 t0) as v0.
      assert (e0 : (1 - alpha k sa z) * - B = - ((1 - alpha k sa z) * B)) by cring_paths.
      assert (e1 : alpha k sa z * - B = - (alpha k sa z * B)) by cring_paths.
      assert (e2 : (1 - alpha k sa z) * B + alpha k sa z * B = B) by cring_paths.
      rewrite e0 in u0. rewrite e1 in v0.
      assert (f1 : (1 - alpha k sa z) * B + alpha k sa z * B ≤ B) by (rewrite e2; exact (Rle_refl _)).
      assert (f2 : B ≤ (1 - alpha k sa z) * B + alpha k sa z * B) by (rewrite e2; exact (Rle_refl _)).
      split; linarith.
  Qed.

  Corollary qlearn_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hR : forall s a x, Rabs (reward s a x) ≤ Rm) (hQ0 : forall sa, Rabs (Q0 sa) ≤ B)
      (k : nat) (sa : {s : X & A s}) (z : Ω) : Rabs (qlearn k sa z) ≤ B.
  Proof. exact (Rabs_le _ _ (fst (qlearn_bounds hR hQ0 k sa z)) (snd (qlearn_bounds hR hQ0 k sa z))). Qed.

End Iterates.

(** * 3. Adaptedness *)

Section Adapted.

  Context {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (reward : forall s, A s -> X -> R) (γ : R).
  Context {Ω : Type} `{IsSigmaAlgebra Ω} (F : nat -> (Ω -> HProp) -> Type) `{!IsFiltration F}
    (ns : nat -> {s : X & A s} -> Ω -> X) (alpha : nat -> {s : X & A s} -> Ω -> R)
    (Q0 : {s : X & A s} -> R).

  Theorem qlearn_adapted `{lem : ExcludedMiddle} `{ua : Univalence}
      (hns : forall k sa x, F (S k) (fun z => Build_HProp (ns k sa z = x)))
      (ma : forall sa, IsAdapted F (fun k => alpha k sa))
      (sa : {s : X & A s}) : IsAdapted F (fun k => qlearn inh reward γ ns alpha Q0 k sa).
  Proof.
    intros k. revert sa. induction k as [| k IH]; intros sa.
    - exact (measurable_real_const (H := F 0%nat) (Q0 sa)).
    - cbn.
      pose proof (fun f mf => measurable_filtration_le F k (S k) (leq_succ_r (leq_refl k)) f mf) as up.
      pose proof (fun sa' => up _ (IH sa')) as mq.
      pose proof (up _ (ma sa k)) as mak.
      assert (mt : @IsMeasurableMap Ω R (F (S k)) _
                     (fun z => qtarget inh reward γ (fun sa' => qlearn inh reward γ ns alpha Q0 k sa' z) sa
                                 (ns k sa z))).
      { refine (@measurable_select Ω (F (S k)) (filtration_sigma (S k)) _ _ X _ (ns k sa) (hns k sa)
                  (fun x z => qtarget inh reward γ (fun sa' => qlearn inh reward γ ns alpha Q0 k sa' z) sa x)
                  (fun x => _)).
        pose proof (@measurable_amax Ω (F (S k)) (filtration_sigma (S k)) _ _ (A x) _
                      (fun a z => qlearn inh reward γ ns alpha Q0 k (x; a) z) (fun a => mq (x; a)) (inh x)) as mm.
        unfold qtarget, qmax.
        exact (@measurable_real_plus Ω (F (S k)) _ _ _ _ _ (measurable_real_const (H := F (S k)) _)
                 (@measurable_real_scal Ω (F (S k)) _ _ _ γ _ mm)). }
      exact (@measurable_real_plus Ω (F (S k)) _ _ _ _ _
               (@measurable_real_mult Ω (F (S k)) _ _ _ _ _
                  (@measurable_real_plus Ω (F (S k)) _ _ _ _ _ (measurable_real_const (H := F (S k)) 1)
                     (@measurable_real_opp Ω (F (S k)) _ _ _ _ mak)) (mq sa))
               (@measurable_real_mult Ω (F (S k)) _ _ _ _ _ mak mt)).
  Qed.

End Adapted.

(** * 4. Examples *)

Section Examples.

  Context {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (reward : forall s, A s -> X -> R) (γ : R)
    {Ω : Type} (ns : nat -> {s : X & A s} -> Ω -> X) (Q0 : {s : X & A s} -> R).

  (** The iterates start at [Q₀]. *)
  Example qlearn_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (alpha : nat -> {s : X & A s} -> Ω -> R) (sa : {s : X & A s}) (z : Ω)
    : qlearn inh reward γ ns alpha Q0 0 sa z = Q0 sa := idpath.

  (** With step size 1, one step replaces [Q₀(s, a)] by the sampled target. *)
  Example qlearn_one_step `{lem : ExcludedMiddle} `{ua : Univalence} (sa : {s : X & A s}) (z : Ω)
    : qlearn inh reward γ ns (fun _ _ _ => 1) Q0 1 sa z = qtarget inh reward γ Q0 sa (ns 0%nat sa z).
  Proof.
    change ((1 - 1) * Q0 sa + 1 * qtarget inh reward γ Q0 sa (ns 0%nat sa z)
            = qtarget inh reward γ Q0 sa (ns 0%nat sa z)).
    cring_paths.
  Qed.

End Examples.
