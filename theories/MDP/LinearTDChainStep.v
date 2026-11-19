(** One step of linear TD along a chain, with the Markov noise moved
    into a perturbed Lyapunov function. At a transition [(x, y)] the
    parameter moves to [θ' = θ + α d] with [d = td_dir θ (x, y)]. Write
    [e = θ - θs] for a TD fixed point [θs], [V = |e|²], and
    [H(θ, x) = eᵀ Ĝ(θ, x)] with [Ĝ] the Poisson solution of the Markov
    noise ([LinearTDPoisson]). Then
    [eᵀ d = M₁ + eᵀ td_mean θ + H(θ, x) - H(θ, y) + M₂], where
    [M₁ = eᵀ (d - td_cond θ x)] and [M₂ = H(θ, y) - (P H(θ, ·))(x)] have
    mean zero over [y ~ t(x)], so that
    [V' + 2α' H(θ', y) = V + 2α H(θ, x) + 2α (M₁ + M₂)
       + 2α eᵀ td_mean θ + α² |d|² + 2 (α' H(θ', y) - α H(θ, y))]:
    the perturbed function [V + 2α H] moves by noise of mean zero, the
    drift of the mean update, a second-order term and a remainder that
    [LinearTDChainBound] bounds.

    Original, following J. N. Tsitsiklis and B. Van Roy, *An analysis of
    temporal-difference learning with function approximation* (IEEE
    Transactions on Automatic Control, 1997), section VI, and A.
    Benveniste, M. Métivier and P. Priouret, *Adaptive Algorithms and
    Stochastic Approximations*, part II, chapter 2, for the perturbation
    by the Poisson solution; nothing copied.

    Contents:
    1. The step, the perturbation and the noise terms
    2. The noise has mean zero given the state
    3. The one-step identity
    4. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import FiniteTypes ListSum FiniteSum
  FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.MDP Require Import Pmf PmfExpectation StationaryNorm ChainMixing
  LinearTDMean FiniteSelect LinearTDSample LinearTDPoisson.

Local Open Scope hierarchy_scope.

Lemma chain_expect_dot `{ua : Univalence} {X : Type} (t : X -> Pmf X) {n : nat} (u : Fin n -> R)
  (f : X -> Fin n -> R) (x : X)
  : chain_expect t (fun y => dot u (f y)) x = dot u (fun j => chain_expect t (fun y => f y j) x).
Proof.
  unfold chain_expect, dot. rewrite pmf_expect_sum_fin. apply sum_fin_ext. intro j.
  exact (pmf_expect_scal _ _ _).
Qed.

Section ChainStep.

  Context `{Funext} {X : Type} `{Finite X} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X}
    (hd : doeblin t m δ ν) (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X) (r : X -> R)
    (γ : R) {n : nat} (φ : X -> Fin n -> R) (θs : Fin n -> R).

  Local Notation G hst := (td_poisson t hd hm hδ hδ1 d hst r γ φ).
  Local Notation dir := (td_dir r γ φ).
  Local Notation err θ := (fun i => θ i - θs i).

  (** * 1. The step, the perturbation and the noise terms *)

  (** [θ + α d(θ, (x, y))]. *)
  Definition td_next (α : R) (θ : Fin n -> R) (x y : X) : Fin n -> R
    := fun i => θ i + α * dir θ (x, y) i.

  (** [H(θ, x) = (θ - θs)ᵀ Ĝ(θ, x)]. *)
  Definition td_H `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (θ : Fin n -> R) (x : X) : R := dot (err θ) ((G hst) θ x).

  (** The update less its mean given the state. *)
  Definition td_M1 (θ : Fin n -> R) (x y : X) : R
    := dot (err θ) (fun j => dir θ (x, y) j - td_cond t r γ φ θ x j).

  (** The perturbation at the next state less its mean given the state. *)
  Definition td_M2 `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t)
      (θ : Fin n -> R) (x y : X) : R := td_H hst θ y - chain_expect t (td_H hst θ) x.

  (** * 2. The noise has mean zero given the state *)

  Lemma chain_expect_dir `{ua : Univalence} (θ : Fin n -> R) (x : X) (j : Fin n)
    : chain_expect t (fun y => dir θ (x, y) j) x = td_cond t r γ φ θ x j.
  Proof.
    unfold chain_expect, td_dir, td_error, td_cond, chain_expect. cbn.
    rewrite (pmf_expect_ext (t x) (fun y => (r x + γ * feat φ θ y - feat φ θ x) * φ x j)
               (fun y => (γ * φ x j) * feat φ θ y + (r x - feat φ θ x) * φ x j)).
    2:{ intro y. cring_paths. }
    rewrite pmf_expect_plus, pmf_expect_scal, pmf_expect_const. cring_paths.
  Qed.

  Theorem td_M1_mean `{ua : Univalence} (θ : Fin n -> R) (x : X) : chain_expect t (td_M1 θ x) x = 0.
  Proof.
    unfold td_M1. rewrite chain_expect_dot.
    transitivity (dot (err θ) (fun _ => 0)).
    - apply ap. apply path_forall. intro j.
      change (pmf_expect (t x) (fun y => dir θ (x, y) j - td_cond t r γ φ θ x j) = 0).
      rewrite pmf_expect_minus, pmf_expect_const.
      change (chain_expect t (fun y => dir θ (x, y) j) x - td_cond t r γ φ θ x j = 0).
      rewrite chain_expect_dir. cring_paths.
    - unfold dot. transitivity (sum_fin n (fun _ : Fin n => 0)); [| exact (sum_fin_zero n)].
      apply sum_fin_ext. intro j. cring_paths.
  Qed.

  Theorem td_M2_mean `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (θ : Fin n -> R) (x : X) : chain_expect t (td_M2 hst θ x) x = 0.
  Proof.
    unfold td_M2. change (pmf_expect (t x) (fun y => (td_H hst) θ y - chain_expect t (td_H hst θ) x) = 0).
    rewrite pmf_expect_minus, pmf_expect_const.
    change (chain_expect t (td_H hst θ) x - chain_expect t (td_H hst θ) x = 0). cring_paths.
  Qed.

  (** * 3. The one-step identity *)

  (** [eᵀ td_cond θ x = eᵀ td_mean θ + H(θ, x) - (P H(θ, ·))(x)], by the
      Poisson equation. *)
  Lemma td_inner_cond `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (θ : Fin n -> R) (x : X)
    : dot (err θ) (td_cond t r γ φ θ x)
      = dot (err θ) (td_mean d t r γ φ θ) + (td_H hst) θ x - chain_expect t (td_H hst θ) x.
  Proof.
    unfold td_H. rewrite chain_expect_dot.
    unfold dot. rewrite <- sum_fin_plus, sum_fin_minus. apply sum_fin_ext. intro j.
    pose proof (td_poisson_equation t hd hm hδ hδ1 d hst r γ φ θ x j) as e.
    assert (e' : td_cond t r γ φ θ x j
                 = td_mean d t r γ φ θ j + ((G hst) θ x j - chain_expect t (fun y => (G hst) θ y j) x))
      by (rewrite e; cring_paths).
    rewrite e'. cring_paths.
  Qed.

  Theorem td_chain_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (α α' : R) (θ : Fin n -> R) (x y : X)
    : dot (err (td_next α θ x y)) (err (td_next α θ x y)) + 2 * α' * (td_H hst) (td_next α θ x y) y
      = dot (err θ) (err θ) + 2 * α * (td_H hst) θ x + 2 * α * (td_M1 θ x y + (td_M2 hst) θ x y)
        + 2 * α * dot (err θ) (td_mean d t r γ φ θ) + α * α * dot (dir θ (x, y)) (dir θ (x, y))
        + 2 * (α' * (td_H hst) (td_next α θ x y) y - α * (td_H hst) θ y).
  Proof.
    assert (e0 : err (td_next α θ x y) = fun i => err θ i + α * dir θ (x, y) i).
    { apply path_forall. intro i. unfold td_next. cring_paths. }
    rewrite e0, dot_step.
    assert (e1 : dot (err θ) (dir θ (x, y)) = td_M1 θ x y + dot (err θ) (td_cond t r γ φ θ x)).
    { unfold td_M1. rewrite dot_minus_r. cring_paths. }
    rewrite e1, (td_inner_cond hst). unfold td_M2. cring_paths.
  Qed.

End ChainStep.

(** * 4. Examples *)

(** With no features the dot product, and so the noise [M₁], vanish. *)
Example dot_fin_zero (u v : Fin 0 -> R) : dot u v = 0 := idpath.

(** A step of size zero stays put. *)
Example td_next_zero `{Funext} {X : Type} (r : X -> R) (γ : R) {n : nat} (φ : X -> Fin n -> R)
  (θ : Fin n -> R) (x y : X) (i : Fin n)
  : td_next r γ φ 0 θ x y i = θ i + 0 * td_dir r γ φ θ (x, y) i
  := idpath.
