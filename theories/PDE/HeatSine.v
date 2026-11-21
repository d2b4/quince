(** The Dirichlet problem for the heat equation on [[0, π]] by sine series. If the
    cosine coefficients [a (N + N)] of a bounded [a] vanish, every term of the series
    solution [u = heat_sol a] is odd in [x], so [u (t, ·)] is odd for [t > 0], hence
    [u (t, 0) = 0], and [u (t, π) = 0] since [u (t, π) = u (t, −π) = −u (t, π)] by
    periodicity. For [L²] data [G] of the circle whose cosine coefficients vanish, the
    series solution is then a classical solution of [u_t = u_xx] for [t > 0] that is zero
    at [x = 0] and [x = π]; [HeatInitial.heat_sol_initial_l2] gives [u (t, ·) → G] in [L²]
    of the circle as [t → 0⁺].

    Written here, following J. K. Hunter, Notes on Partial Differential Equations, the
    problem (6.2), p. 177, with [Ω = (0, π)], [n = 1] and [f = 0]: [u_t = u_xx] for
    [x ∈ Ω] and [t > 0], [u (x, t) = 0] for [x ∈ ∂Ω] and [t > 0], [u (x, 0) = g (x)].
    The initial condition is attained in [L²], and only for data given as a function on
    the circle whose cosine coefficients vanish, such as the odd extension of [g]; that
    extension is not built here.

    Contents:
    1. The terms are odd
    2. The solution is odd and zero at [0] and [π]
    3. The Dirichlet problem

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Abs.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import SeriesValue.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import Pi.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import LpIntegrable.
From Quince.Fourier Require Import CircleMeasure.
From Quince.Fourier Require Import RiemannLebesgue.
From Quince.Fourier Require Import TrigParity.
From Quince.PDE Require Import HeatSolution.
From Quince.PDE Require Import HeatCoefficients.
From Quince.PDE Require Import HeatWellPosed.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The terms are odd *)

Lemma heat_term_reflect `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R)
    (hcos : forall N, a (N + N)%nat = 0) (t x : R) (n : nat)
  : heat_term a t (- x) n = - heat_term a t x n.
Proof.
  unfold heat_term. destruct (nat_double_or_succ n) as [[N p] | [N p]]; rewrite p.
  - rewrite hcos. cring_paths.
  - rewrite trig_odd_reflect. cring_paths.
Qed.

(** * 2. The solution is odd and zero at [0] and [π] *)

Section Odd.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (B : R)
    (hB : forall n, Rabs (a n) ≤ B) (hcos : forall N, a (N + N)%nat = 0).

  Lemma heat_sol_odd (t x : R) (ht : 0 < t) : heat_sol a t (- x) = - heat_sol a t x.
  Proof.
    pose proof (infinite_sum_scal (- 1) _ _ (heat_sol_sum a B hB t x ht)) as s.
    assert (e : - heat_sol a t x = - 1 * heat_sol a t x) by cring_paths.
    rewrite e. unfold heat_sol at 1. apply series_value_eq.
    refine (infinite_sum_ext _ _ _ _ s).
    intros n. rewrite (heat_term_reflect a hcos t x n). cring_paths.
  Qed.

  Theorem heat_sol_ends (t : R) (ht : 0 < t)
    : (heat_sol a t 0 = 0) * (heat_sol a t pi = 0).
  Proof.
    split.
    - pose proof (heat_sol_odd t 0 ht) as ho.
      assert (z : - 0 = 0) by cring_paths. rewrite z in ho.
      exact (opp_eq_self_zero _ ho^).
    - pose proof (heat_sol_periodic a t (- pi)) as hp.
      assert (z : - pi + 2 * pi = pi) by cring_paths. rewrite z in hp.
      exact (opp_eq_self_zero _ (hp @ heat_sol_odd t pi ht)^).
  Qed.
End Odd.

(** * 3. The Dirichlet problem *)

Section Dirichlet.
  Context `{HasTrChoice 0 nat}.

  (** For [L²] data with vanishing cosine coefficients the series solution solves the
      heat equation on [t > 0] and is zero at [x = 0] and [x = π]. *)
  Theorem heat_dirichlet_sine `{lem : ExcludedMiddle} `{ua : Univalence} (G : R -> R)
      `{!IsLp circle_measure 2 G} (hcos : forall N, fourier_coef G (N + N)%nat = 0)
      (t x : R) (ht : 0 < t)
    : (heat_sol (fourier_coef G) t 0 = 0) * (heat_sol (fourier_coef G) t pi = 0)
      * derivable_pt_lim (heat_sol (fourier_coef G) t) x (heat_sol_x (fourier_coef G) t x)
      * derivable_pt_lim (heat_sol_x (fourier_coef G) t) x (heat_sol_xx (fourier_coef G) t x)
      * derivable_pt_lim (fun s => heat_sol (fourier_coef G) s x) t
          (heat_sol_t (fourier_coef G) t x)
      * (heat_sol_t (fourier_coef G) t x = heat_sol_xx (fourier_coef G) t x).
  Proof.
    destruct (heat_sol_classical G t x ht) as [[[[[[_ dx] dxx] dt] eq] _] _].
    destruct (heat_sol_ends (fourier_coef G) _ (fourier_coef_bounded G) hcos t ht) as [e0 epi].
    exact (e0, epi, dx, dxx, dt, eq).
  Qed.
End Dirichlet.
