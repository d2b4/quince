(** The iterates of linear TD from sampled transitions. At step [k] a
    transition [(sₖ, s'ₖ)] is sampled, and
    [θₖ₊₁ = θₖ + αₖ δₖ φ(sₖ)] with deterministic step sizes [αₖ]. When
    each event [(sₖ, s'ₖ) = (x, y)] is known at time [k + 1], the
    iterate [θₖ] is known at time [k]: the update is a function of a
    finitely valued sample ([Measure/MeasurableSelect]). The squared
    distance [Vₖ = |θₖ - θs|²] to any [θs] is bounded by a deterministic
    sequence, by the bounds of [MDP/LinearTDSample], so every [Vₖ] is
    integrable.

    Original; Tsitsiklis and Van Roy, "An analysis of temporal-difference
    learning with function approximation" (1997), for the update.

    Contents:
    1. Measurability of functions of the parameter
    2. The iterates
    3. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  MeasurableReal MeasurableConst Integrable MeasurableSelect CondExpPos.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation
  Filtration.
From Quince.MDP Require Import LinearTDMean FiniteSelect LinearTDSample.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Measurability of functions of the parameter *)

Section Measurability.

  Context {Ω : Type} `{Measurable Ω} `{!IsSigmaAlgebra Ω}
    {X : Type} (r : X -> R) (γ : R) {n : nat} (φ : X -> Fin n -> R)
    (Θ : Ω -> Fin n -> R).

  Lemma measurable_feat `{lem : ExcludedMiddle} `{ua : Univalence} (mΘ : forall j, IsMeasurableMap (fun z => Θ z j))
      (x : X) : IsMeasurableMap (fun z => feat φ (Θ z) x).
  Proof. exact (measurable_sum_fin_real n (fun j z => φ x j * Θ z j) (fun j => _)). Qed.

  Lemma measurable_td_dir `{lem : ExcludedMiddle} `{ua : Univalence} (mΘ : forall j, IsMeasurableMap (fun z => Θ z j))
      (xy : X * X) (j : Fin n)
    : IsMeasurableMap (fun z => td_dir r γ φ (Θ z) xy j).
  Proof.
    pose proof (measurable_feat mΘ (fst xy)). pose proof (measurable_feat mΘ (snd xy)).
    unfold td_dir, td_error. exact _.
  Qed.

  Lemma measurable_td_dist `{lem : ExcludedMiddle} `{ua : Univalence} (mΘ : forall j, IsMeasurableMap (fun z => Θ z j))
      (θs : Fin n -> R)
    : IsMeasurableMap (fun z => dot (fun i => Θ z i - θs i) (fun i => Θ z i - θs i)).
  Proof.
    exact (measurable_sum_fin_real n (fun j z => (Θ z j - θs j) * (Θ z j - θs j)) (fun j => _)).
  Qed.

  Lemma measurable_td_inner `{lem : ExcludedMiddle} `{ua : Univalence} (mΘ : forall j, IsMeasurableMap (fun z => Θ z j))
      (θs : Fin n -> R) (xy : X * X)
    : IsMeasurableMap (fun z => td_inner r γ φ θs (Θ z) xy).
  Proof.
    pose proof (measurable_td_dir mΘ xy).
    exact (measurable_sum_fin_real n (fun j z => (Θ z j - θs j) * td_dir r γ φ (Θ z) xy j) (fun j => _)).
  Qed.

End Measurability.

(** * 2. The iterates *)

Section Iterates.

  Context {X : Type} `{Finite X} (r : X -> R) (γ : R) {n : nat}
    (φ : X -> Fin n -> R).
  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R)
    (F : nat -> (Ω -> HProp) -> Type) `{!IsFiltration F}
    (smp : nat -> Ω -> X * X) (alpha : nat -> R) (θ0 : Fin n -> R).

  (** [θₖ₊₁ = θₖ + αₖ δₖ φ(sₖ)] at the sampled transition [(sₖ, s'ₖ)]. *)
  Fixpoint td_iter (k : nat) (z : Ω) : Fin n -> R
    := match k with
       | O => θ0
       | S k => fun j => td_iter k z j + alpha k * td_dir r γ φ (td_iter k z) (smp k z) j
       end.

  (** The event [(sₖ, s'ₖ) = (x, y)]. *)
  Definition td_event `{ua : Univalence} (k : nat) (xy : X * X) : Ω -> HProp := fun z => Build_HProp (smp k z = xy).

  Lemma td_iter_measurable `{lem : ExcludedMiddle} `{ua : Univalence} (hsm : forall k xy, F (S k) (td_event k xy))
      (k : nat) (j : Fin n)
    : @IsMeasurableMap Ω R (F k) _ (fun z => td_iter k z j).
  Proof.
    revert j. induction k as [| k IH]; intro j.
    - exact (@measurable_real_const Ω (F 0) (filtration_sigma 0) _ _ (θ0 j)).
    - pose proof (fun i => measurable_filtration_le F k (S k) (leq_succ_r (leq_refl k)) _ (IH i)) as IH'.
      pose proof (@measurable_select Ω (F (S k)) (filtration_sigma (S k)) _ _ (X * X) _ (smp k)
                    (fun xy => transport (F (S k))
                                 (path_forall _ _ (fun z => ap (@Build_HProp (smp k z = xy)) (path_ishprop _ _)))
                                 (hsm k xy))
                    (fun xy z => td_dir r γ φ (td_iter k z) xy j)
                    (fun xy => @measurable_td_dir Ω (F (S k)) (filtration_sigma (S k)) X r γ n φ
                                 (fun z => td_iter k z) _ _ IH' xy j)) as ms.
      exact (@measurable_real_plus Ω (F (S k)) (filtration_sigma (S k)) _ _ _ _ (IH' j)
               (@measurable_real_scal Ω (F (S k)) (filtration_sigma (S k)) _ _ (alpha k) _ ms)).
  Qed.

  Lemma td_iter_measurable_all `{lem : ExcludedMiddle} `{ua : Univalence} (hsm : forall k xy, F (S k) (td_event k xy))
      (k : nat) (j : Fin n) : IsMeasurableMap (fun z => td_iter k z j).
  Proof. exact (measurable_of_sub (F k) (filtration_sub k) _ (td_iter_measurable hsm k j)). Qed.

  Context (θs : Fin n -> R) (ha0 : forall k, 0 ≤ alpha k).

  Local Notation V k z := (dot (fun i => td_iter k z i - θs i) (fun i => td_iter k z i - θs i)).
  Local Notation K0 := (td_K0 r γ φ θs).
  Local Notation K1 := (td_K1 γ φ).

  (** The squared distance to [θs] after a step. *)
  Lemma td_dist_step `{ua : Univalence} (k : nat) (z : Ω)
    : V (S k) z = V k z + (alpha k + alpha k) * td_inner r γ φ θs (td_iter k z) (smp k z)
                  + alpha k * alpha k * dot (td_dir r γ φ (td_iter k z) (smp k z))
                                             (td_dir r γ φ (td_iter k z) (smp k z)).
  Proof.
    assert (e : (fun i => td_iter (S k) z i - θs i)
                = fun i => (td_iter k z i - θs i) + alpha k * td_dir r γ φ (td_iter k z) (smp k z) i).
    { apply path_forall. intro i. cbn. cring_paths. }
    rewrite e. exact (dot_step _ _ _).
  Qed.

  (** A deterministic bound on the squared distance. *)
  Fixpoint td_bound `{ua : Univalence} (k : nat) : R
    := match k with
       | O => dot (fun i => θ0 i - θs i) (fun i => θ0 i - θs i)
       | S k => td_bound k + (alpha k + alpha k) * (K0 + (1 + K1) * td_bound k)
                + alpha k * alpha k * (K0 + K1 * td_bound k)
       end.

  Lemma td_bound_ge `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (z : Ω) : V k z ≤ td_bound k.
  Proof.
    induction k as [| k IH].
    - exact (Rle_refl _).
    - rewrite td_dist_step. cbn [td_bound].
      pose proof (td_inner_abs_le r γ φ θs (td_iter k z) (smp k z)) as h1.
      pose proof (td_dir_bound r γ φ θs (td_iter k z) (smp k z)) as h2.
      pose proof (Rle_abs (td_inner r γ φ θs (td_iter k z) (smp k z))) as h3.
      pose proof (td_K1_nonneg γ φ) as k1. pose proof (ha0 k) as a0.
      assert (p1 : 0 ≤ 1 + K1) by linarith.
      pose proof (Rmult_le_compat_l _ _ _ p1 IH) as q1. pose proof (Rmult_le_compat_l _ _ _ k1 IH) as q2.
      assert (aa : 0 ≤ alpha k + alpha k) by linarith.
      assert (h4 : td_inner r γ φ θs (td_iter k z) (smp k z) ≤ K0 + (1 + K1) * td_bound k) by linarith.
      assert (h5 : dot (td_dir r γ φ (td_iter k z) (smp k z)) (td_dir r γ φ (td_iter k z) (smp k z))
                   ≤ K0 + K1 * td_bound k) by linarith.
      pose proof (Rmult_le_compat_l _ _ _ aa h4).
      pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ a0 a0) h5).
      linarith.
  Qed.

  Local Notation mu := (pmeasure P).

  Lemma td_dist_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hsm : forall k xy, F (S k) (td_event k xy))
      (k : nat) : IsIntegrable mu (fun z => V k z).
  Proof.
    pose proof (measurable_td_dist (fun z => td_iter k z) (td_iter_measurable_all hsm k) θs).
    refine (integrable_bounded P _ (td_bound k) (fun z => _)).
    rewrite (Rabs_pos_eq _ (dot_self_nonneg _)). exact (td_bound_ge k z).
  Qed.

End Iterates.

(** * 3. Examples *)

Example td_iter_zero {X : Type} (r : X -> R) (γ : R) {n : nat} (φ : X -> Fin n -> R) {Ω : Type}
  (smp : nat -> Ω -> X * X) (alpha : nat -> R) (θ0 : Fin n -> R) (z : Ω)
  : td_iter r γ φ smp alpha θ0 0 z = θ0
  := idpath.

(** With step size zero the first step stays at [θ₀]. *)
Example td_iter_one {X : Type} (r : X -> R) (γ : R) {n : nat} (φ : X -> Fin n -> R) {Ω : Type}
  (smp : nat -> Ω -> X * X) (θ0 : Fin n -> R) (z : Ω) (j : Fin n)
  : td_iter r γ φ smp (fun _ => 0) θ0 1 z j = θ0 j + 0 * td_dir r γ φ θ0 (smp 0%nat z) j
  := idpath.

Example td_event_at `{ua : Univalence} {X : Type} `{Finite X} {Ω : Type} (smp : nat -> Ω -> X * X)
  (k : nat) (xy : X * X) (z : Ω)
  : td_event smp k xy z = Build_HProp (smp k z = xy)
  := idpath.

Example td_bound_zero `{ua : Univalence} {X : Type} `{Finite X} (r : X -> R) (γ : R) {n : nat} (φ : X -> Fin n -> R)
  (alpha : nat -> R) (θ0 θs : Fin n -> R)
  : td_bound r γ φ alpha θ0 θs 0 = dot (fun i => θ0 i - θs i) (fun i => θ0 i - θs i)
  := idpath.
