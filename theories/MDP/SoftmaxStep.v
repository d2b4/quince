(** One step of exact softmax policy gradient on an MDP. Take rewards
    in [[0, 1]], start weights [μ ≥ 0] summing to 1, and the gradient
    [g] of SoftmaxGradient with [G = Σ_x Σ_a g(x, a)²]. The update
    [θ + η g] satisfies
    [V_{θ+ηg}(μ) ≥ V_θ(μ) + η G - 2 η² G / (1 - γ)³], by the ascent
    inequality of SoftmaxSmooth with [B = η² G] and [m = η √G], since
    the pairing of [g] with itself is [G]; at any [η ≤ (1 - γ)³ / 4]
    the step gains at least [η G / 2]. Examples: a step of size 0 does not
    move the scores; [η = 1/4] at [γ = 0].

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, algorithm 1 (page 3) and the step size of theorem 4
    (page 6),
    [(1 - γ)³ / 8] there for the constant here; nothing copied.

    Contents:
    1. One step of policy gradient
    2. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations Orders OrderedRing CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes ListSum ListSumMap
  FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt.
From Quince.MDP Require Import Pmf BellmanResidual StochasticPolicy
  SoftmaxPolicy SoftmaxDirection SoftmaxSmooth SoftmaxGradient.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. One step of policy gradient *)

Section Step.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (hr0 : forall s a y, 0 ≤ reward s a y)
    (hr1 : forall s a y, reward s a y ≤ 1) (acts : forall s, list (A s))
    (ne : forall s, acts s <> nil) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R)
    (hμ0 : forall s, 0 ≤ μ s).

  Local Notation ι := (/ (1 - γ)).
  Local Notation J := (softmax_objective t reward acts ne γ hγ0 hγ1 μ).
  Local Notation g θ := (softmax_grad t reward acts ne γ hγ0 hγ1 μ θ).
  Local Notation G θ := (grad_sq t reward acts ne γ hγ0 hγ1 μ θ).

  Definition softmax_update `{lem : ExcludedMiddle} `{ua : Univalence}
      (η : R) (θ : forall s, A s -> R) : forall s, A s -> R
    := fun s a => θ s a + η * g θ s a.

  Theorem softmax_update_ascent `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (η : R) (hη : 0 ≤ η) (θ : forall s, A s -> R)
    : J θ + η * G θ - 2 * (η * η * G θ) * (ι * ι * ι) ≤ J (softmax_update η θ).
  Proof.
    set (u := fun s a => η * g θ s a).
    pose proof (grad_sq_nonneg t reward acts ne γ hγ0 hγ1 μ θ) as hG.
    assert (hu : forall x a, InList a (acts x) -> Rabs (u x a) ≤ η * sqrt (G θ)).
    { intros x a i. unfold u. rewrite Rabs_mult, (Rabs_pos_eq η hη).
      exact (Rmult_le_compat_l _ _ _ hη
               (abs_le_sqrt _ _ (grad_coord_sq t reward acts ne γ hγ0 hγ1 μ θ x a i))). }
    assert (hB : forall x, list_sum (list_map (fun a => u x a * u x a) (acts x)) ≤ η * η * G θ).
    { intros x. unfold u.
      transitivity (η * η * list_sum (list_map (fun a => g θ x a * g θ x a) (acts x))).
      - rewrite <- list_sum_map_mult_l. refine (Rle_rewrite_r _ (Rle_refl _)).
        apply list_sum_map_ext. intros a _. cring_paths.
      - apply Rmult_le_compat_l; [exact (Rmult_le_pos _ _ hη hη) |].
        exact (fsum_term_le (fun y => list_sum (list_map (fun a => g θ y a * g θ y a) (acts y)))
                 (fun y => list_sum_map_nonneg _ _ (fun b _ => Rle_0_sqr _)) x). }
    assert (hmB : η * sqrt (G θ) * (η * sqrt (G θ)) ≤ η * η * G θ).
    { refine (Rle_rewrite_r _ (Rle_refl _)).
      transitivity (η * η * (sqrt (G θ) * sqrt (G θ))); [cring_paths |].
      rewrite (sqrt_sqrt _ hG). reflexivity. }
    pose proof (fun s => softmax_ascent t reward hr0 hr1 acts ne γ hγ0 hγ1 θ u
                  (η * sqrt (G θ)) (η * η * G θ) hB hmB hu s) as h.
    pose proof (fsum_le _ _ (fun s => Rmult_le_compat_l _ _ _ (hμ0 s) (h s))) as k.
    unfold softmax_objective.
    change (fun s a => θ s a + u s a) with (softmax_update η θ) in k.
    refine (Rle_trans _ _ _ _ k).
    set (c := 2 * (η * η * G θ) * (ι * ι * ι)).
    set (Vf := fun s => pol_value t reward acts (softmax acts ne θ) γ hγ0 hγ1 s).
    set (Df := fun s => disc_expect (pol_kernel t acts (softmax acts ne θ)) γ hγ0 hγ1 pol_rule s
                           (softmax_dir t reward acts ne γ hγ0 hγ1 θ u)).
    assert (e : fsum (fun s => μ s * (Vf s + Df s - c))
                = fsum (fun s => μ s * Vf s) + fsum (fun s => μ s * Df s) + (- c) * fsum μ).
    { rewrite fsum_mult_l, <- !fsum_plus. apply fsum_ext. intros s. cring_paths. }
    assert (eD : fsum (fun s => μ s * Df s) = η * G θ).
    { unfold Df. rewrite (grad_pairing t reward acts ne γ hγ0 hγ1 μ θ u).
      unfold grad_sq. rewrite fsum_mult_l. apply fsum_ext. intros x.
      rewrite <- list_sum_map_mult_l. apply list_sum_map_ext. intros a _. unfold u. cring_paths. }
    change (fsum (fun s => μ s * Vf s) + η * G θ - c ≤ fsum (fun s => μ s * (Vf s + Df s - c))).
    rewrite e, eD, hμ1. refine (Rle_rewrite_r _ (Rle_refl _)). cring_paths.
  Qed.

  (** The step size [(1 - γ)³ / 4]. *)
  Definition step_size `{lem : ExcludedMiddle} `{ua : Univalence}
      : R := (1 - γ) * (1 - γ) * (1 - γ) / 4.

  Lemma step_size_pos `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < step_size.
  Proof.
    pose proof (Rlt_minus_pos _ _ hγ1) as hg.
    unfold step_size. apply Rmult_lt_0_compat.
    - exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ hg hg) hg).
    - apply Rinv_pos. pose proof Rlt_0_2. linarith.
  Qed.

  (** Every step [0 ≤ η ≤ (1 - γ)³ / 4] gains at least [η G / 2]. *)
  Corollary softmax_step_improves_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (η : R) (hη0 : 0 ≤ η) (hη1 : η ≤ step_size)
    (θ : forall s, A s -> R)
    : J θ + η / 2 * G θ ≤ J (softmax_update η θ).
  Proof.
    pose proof (Rlt_minus_pos _ _ hγ1) as hg.
    pose proof (grad_sq_nonneg t reward acts ne γ hγ0 hγ1 μ θ) as hG.
    refine (Rle_trans _ _ _ _ (softmax_update_ascent hμ1 η hη0 θ)).
    assert (hk : step_size * (ι * ι * ι) = / 4).
    { unfold step_size. cfield_paths. repeat split; apply Rlt_neq; first [assumption | linarith]. }
    assert (hk0 : 0 ≤ ι * ι * ι).
    { pose proof (Rlt_le_incl _ _ (Rinv_pos _ hg)) as hi.
      exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ hi hi) hi). }
    pose proof (Rmult_le_compat_r _ _ _ hk0 hη1) as h1. rewrite hk in h1.
    pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ hη0 hG) h1) as h2.
    assert (e : 2 * (η * η * G θ) * (ι * ι * ι) = 2 * (η * G θ * (η * (ι * ι * ι))))
      by cring_paths.
    assert (e2 : η / 2 * G θ = η * G θ / 2) by cring_paths. rewrite e, e2.
    set (P := η * G θ * _) in *. set (Q := η * G θ) in *. clearbody P Q. linarith.
  Qed.

  (** In particular the step [η = (1 - γ)³ / 4]. *)
  Corollary softmax_step_improves `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (θ : forall s, A s -> R)
    : J θ + step_size / 2 * G θ ≤ J (softmax_update step_size θ).
  Proof.
    exact (softmax_step_improves_le hμ1 step_size (Rlt_le_incl _ _ step_size_pos) (Rle_refl _) θ).
  Qed.

End Step.

(** * 2. Examples *)

Section Examples.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil) (φ : forall s, A s -> R).

  (** A step of size 0 does not move the scores; at [γ = 0] the step is
      [1/4]. *)
  Example softmax_update_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    : softmax_update t reward acts ne γ hγ0 hγ1 (fun _ => 0) 0 φ = φ.
  Proof.
    apply path_forall. intros s. apply path_forall. intros a.
    unfold softmax_update. cring_paths.
  Qed.

  Example step_size_zero `{lem : ExcludedMiddle} `{ua : Univalence} : step_size 0 = / 4.
  Proof. unfold step_size. cring_paths. Qed.

End Examples.
