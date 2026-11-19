(** Differentiable dependence on the initial value, assuming a uniform linearization. Let [f]
    be [L]-Lipschitz in its second argument on [[a, b] × Rⁿ], with solutions [φ y] of
    [x' = f (t, x)] from every [y], and let [A (t)] be continuous linear maps bounded by [K]
    that approximate [f t] to first order along [φ x₀], uniformly in [t]
    (Differential/DependenceRemainder's [uniformly_linearized]). If [Ψ v] solves the
    variational equation [Ψ' = A (t) Ψ] from [v], then [y ↦ φ y t] has the derivative
    [v ↦ Ψ v t] at [x₀] for every [t] in [[a, b]] ([differentiable_dependence]).

    Given [ε], take [e = ε / (Q + 1)] with [Q = n (b - a) e^{n L (b - a)} e^{n K (b - a)}] and
    the radius [r] the linearization gives for [e]; for [‖h‖ < r e^{-n L (b - a)}]
    Differential/DependenceRemainder bounds the remainder by [e Q ‖h‖ ≤ ε ‖h‖]
    ([dependence_remainder]). Linearity of [v ↦ Ψ v t] is Differential/VariationalEquation's,
    and Differential/FDerivEuclid turns the norm form of the derivative into
    [HasDerivativeAt].

    Original; G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, the author's
    preliminary version of the AMS book (preface dated April 2012), section 2.4, pp. 46–47:
    one step of the proof of Theorem 2.10 for [k = 1], the limit [θ (t, x) → 0] that makes
    [φ] differentiable in [x] at one point, here with the initial time [a] fixed. Theorem 2.10
    itself is not proved here. Its hypothesis is [f ∈ C¹]; here the solutions [φ y] and
    [Ψ v] on all of [[a, b]], the global Lipschitz bound [L], the bound [K] and continuity of
    [A], and [uniformly_linearized] (which Teschl derives from [f ∈ C¹] as (2.52) and the
    estimate after it, p. 47) are hypotheses. Its conclusion, that [φ (t, s, x)] is [C¹]
    jointly in [(t, s, x)] near [(t₀, x₀)] with [∂φ/∂x] solving the variational equation, and
    the case [k > 1], are not reached: here [y ↦ φ y t] is differentiable at [x₀] alone, and
    neither the continuity of the derivative nor the dependence on [t] and [s] is shown.

    Contents:
    1. The remainder is small
    2. Differentiable dependence
    3. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations OrderedRing OrderedField CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule ModuleHom.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Exp FrechetDerivative.
From Quince.Topology Require Import InnerNorm Hilbert.
From Quince.Differential Require Import PicardMap PicardBounds VariationalEquation
  DependenceRemainder FDerivEuclid.

Local Open Scope hierarchy_scope.

Section DifferentiableDependence.

  Context `{Funext} {n : nat} (a b : R) (hab : a ≤ b).

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).

  Context (f : R -> V -> V) (L : R) (L0 : 0 ≤ L) (A : R -> V -> V) (hA : forall t, IsModuleHom (A t))
    (K : R) (K0 : 0 ≤ K) (phi : V -> R -> V) (x0 : V) (Psi : V -> R -> V).

  Local Notation E := (exp (of_nat n * L * (b - a))).

  (** * 1. The remainder is small *)

  Local Notation E2 := (exp (of_nat n * K * (b - a))).

  Theorem dependence_remainder `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f)
      (hL : forall t y z, a ≤ t -> t ≤ b -> nV (f t y - f t z) ≤ L * nV (y - z))
      (cA : IsContinuousField A) (hK : forall t v, a ≤ t -> t ≤ b -> nV (A t v) ≤ K * nV v)
      (hphi : forall y, solves_ivp f a b y (phi y)) (hPsi : forall v, solves_ivp A a b v (Psi v))
      (hR : uniformly_linearized f A (phi x0) a b) (eps : R) (pe : 0 < eps)
    : merely {d : R & prod (0 < d)
        (forall h t, nV h < d -> a ≤ t -> t ≤ b
         -> nV (phi (x0 + h) t - phi x0 t - Psi h t) ≤ eps * nV h)}.
  Proof.
    set (Q := of_nat n * (b - a) * E * E2).
    assert (Q0 : 0 ≤ Q).
    { refine (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rmult_le_pos _ _ (of_nat_nonneg n) _)
                                  (Rlt_le_incl _ _ (exp_pos _))) (Rlt_le_incl _ _ (exp_pos _))).
      linarith. }
    pose proof (Rdiv_pos _ _ pe (ltac:(linarith) : 0 < Q + 1)) as pe'.
    pose proof (hR (eps / (Q + 1)) pe') as hr. strip_truncations. destruct hr as [r [r0 hr]].
    pose proof (exp_pos (- (of_nat n * L * (b - a)))) as pE.
    refine (tr (r * exp (- (of_nat n * L * (b - a))); (Rmult_lt_0_compat _ _ r0 pE,
                                                       fun h t hh t1 t2 => _))).
    pose proof (exp_mult_opp (of_nat n * L * (b - a))) as eo.
    assert (hh' : nV h * E ≤ r).
    { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (exp_pos (of_nat n * L * (b - a))))
                    (Rlt_le_incl _ _ hh)) as k.
      assert (z : r * exp (- (of_nat n * L * (b - a))) * E = r * (E * exp (- (of_nat n * L * (b - a)))))
        by cring_paths.
      rewrite z, eo in k. linarith. }
    pose proof (dep_remainder_le a b hab f cf L L0 hL A hA cA K K0 hK phi hphi x0 Psi hPsi
                  _ r (Rlt_le_incl _ _ pe') hr h hh' t t1 t2) as k.
    assert (q : of_nat n * K * (t - a) ≤ of_nat n * K * (b - a)).
    { refine (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ (of_nat_nonneg n) K0) _). linarith. }
    set (B := eps / (Q + 1) * nV h).
    assert (B0 : 0 ≤ B).
    { exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ pe') (inner_norm_nonneg dot h)). }
    pose proof (Rmult_le_compat_l _ _ _
                  (Rmult_le_pos _ _ B0
                     (Rmult_le_pos _ _ (Rmult_le_pos _ _ (of_nat_nonneg n)
                                          (ltac:(linarith) : 0 ≤ b - a))
                        (Rlt_le_incl _ _ (exp_pos (of_nat n * L * (b - a))))))
                  (exp_le _ _ q)) as k'.
    assert (z1 : of_nat n * (eps / (Q + 1) * (nV h * E)) * (b - a)
                   * exp (of_nat n * K * (t - a))
                 = B * (of_nat n * (b - a) * E) * exp (of_nat n * K * (t - a)))
      by (unfold B; cring_paths).
    assert (z2 : B * (of_nat n * (b - a) * E) * E2 = eps / (Q + 1) * Q * nV h)
      by (unfold B, Q; cring_paths).
    assert (z3 : eps / (Q + 1) * Q = eps - eps / (Q + 1)).
    { cfield_paths. repeat split; positivity. }
    rewrite z1 in k. rewrite z2, z3 in k'.
    pose proof (Rmult_le_compat_r _ _ _ (inner_norm_nonneg dot h)
                  (ltac:(linarith) : eps - eps / (Q + 1) ≤ eps)) as k''.
    linarith.
  Qed.

  (** * 2. Differentiable dependence *)

  (** The differentiability step of the proof of Teschl's Theorem 2.10 for [k = 1]: [y ↦ φ y t]
      differentiable at [x₀], assuming [uniformly_linearized] and the solutions [φ y], [Ψ v]
      (see the header for what the theorem has that this lacks). *)
  Theorem differentiable_dependence `{lem : ExcludedMiddle} `{ua : Univalence}
      (cf : IsContinuousField f)
      (hL : forall t y z, a ≤ t -> t ≤ b -> nV (f t y - f t z) ≤ L * nV (y - z))
      (cA : IsContinuousField A) (hK : forall t v, a ≤ t -> t ≤ b -> nV (A t v) ≤ K * nV v)
      (hphi : forall y, solves_ivp f a b y (phi y)) (hPsi : forall v, solves_ivp A a b v (Psi v))
      (hR : uniformly_linearized f A (phi x0) a b) (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : HasDerivativeAt (fun y => phi y t) x0 (fun h => Psi h t).
  Proof.
    pose proof (variational_hom a b hab Psi A hA cA K K0 hK hPsi t t1 t2) as hom.
    apply fderiv_iff_deriv. refine (isboundedlinear_hom _, fun eps pe => _).
    refine (Trunc_functor (-1) _ (dependence_remainder cf hL cA hK hphi hPsi hR eps pe)). intros [d [d0 hd]].
    exact (d; (d0, fun h hh => hd h t hh t1 t2)).
  Qed.

End DifferentiableDependence.

(** * 3. Examples *)

(** The zero field: [φ y t = y] and [Ψ v t = v], so [y ↦ φ y t] has the identity as its
    derivative. *)
Example differentiable_dependence_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n : nat} (t : R)
  (t1 : 0 ≤ t) (t2 : t ≤ 1)
  : HasDerivativeAt (fun y : fvec (R := R) n => y) 0 (fun h => h).
Proof.
  assert (m0 : (0 : fvec (R := R) n) - 0 = 0).
  { apply path_forall. intro i. change (0 + - 0 = 0 :> R). cring_paths. }
  pose proof (inner_norm_zero (V := fvec (R := R) n) dot) as n0.
  refine (differentiable_dependence 0 1 (Rlt_le_incl _ _ Rlt_0_1) (fun _ _ => 0)
            0 (Rle_refl 0) (fun _ _ => 0) (fun _ => ismodulehom_zero_map) 0 (Rle_refl 0)
            (fun y _ => y) 0 (fun v _ => v) iscontinuousfield_zero _
            iscontinuousfield_zero _ (fun y => variational_zero_const 0 1 y)
            (fun v => variational_zero_const 0 1 v) _ t t1 t2).
  - intros s y w _ _. rewrite m0, n0.
    assert (q : 0 * inner_norm dot (y - w) = 0) by cring_paths. rewrite q. exact (Rle_refl 0).
  - intros s v _ _. rewrite n0.
    assert (q : 0 * inner_norm dot v = 0) by cring_paths. rewrite q. exact (Rle_refl 0).
  - intros e pe. refine (tr (1; (Rlt_0_1, fun s u _ _ _ => _))). rewrite !m0, n0.
    exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ pe) (inner_norm_nonneg dot _)).
Qed.
