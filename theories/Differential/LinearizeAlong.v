(** A field linearized along a curve by its partial derivative. Let [f t] have the Fréchet
    derivative [D t z] at every [z], and let [D t z] be uniformly close to [D t (X t)] near the
    curve [X]: for every [k > 0] some [ρ > 0] gives [‖D t z v - D t (X t) v‖ ≤ k ‖v‖] whenever
    [‖z - X t‖ < ρ] and [t ∈ [a, b]] ([uniform_deriv_along]). Then [f] is uniformly linearized
    along [X] by [t ↦ D t (X t)] ([linearized_of_deriv]): Differential/MeanValueIneq's
    [lipschitz_near], on the ball of radius [ρ] around [X t], bounds
    [f t u - f t (X t) - D t (X t) (u - X t)] by [k ‖u - X t‖].

    With Differential/DifferentiableDependence, the solutions [φ y] of [x' = f (t, x)] are then
    differentiable in the initial value at [x₀], with derivative the solution of the
    variational equation [Ψ' = D t (φ x₀ t) Ψ] ([differentiable_dependence_deriv]). The
    solutions [φ y] and [Ψ v], the bound [K] on [D t (φ x₀ t)] and the continuity of
    [t ↦ D t (φ x₀ t)] remain hypotheses here, so this is still the differentiability step of
    the proof of Teschl's Theorem 2.10 for [k = 1], p. 46, not the theorem
    (Differential/DifferentiableDependence's header says what the theorem has besides).

    Original; G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, the author's
    preliminary version of the AMS book (preface dated April 2012), section 2.4, (2.52) and the
    estimate after it, p. 47, from the uniform continuity of [∂f/∂x], here through the mean
    value inequality in place of Teschl's integral form of the remainder.

    Contents:
    1. The partial derivative uniformly close along a curve
    2. Uniform linearization
    3. Differentiable dependence
    4. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Monoid CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule ModuleHom GroupHom.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import FrechetDerivative.
From Quince.Topology Require Import InnerNorm Hilbert.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear.
From Quince.Differential Require Import FDeriv MeanValueIneq PicardMap PicardBounds
  DependenceRemainder DifferentiableDependence.

Local Open Scope hierarchy_scope.

(** * 1. The partial derivative uniformly close along a curve *)

Definition uniform_deriv_along `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} {n : nat}
  (D : R -> fvec (R := R) n -> fvec (R := R) n -> fvec (R := R) n) (X : R -> fvec (R := R) n)
  (a b : R) : Type
  := forall k, 0 < k
     -> merely {rho : R & prod (0 < rho)
          (forall t z v, a ≤ t -> t ≤ b -> inner_norm dot (z - X t) < rho
           -> inner_norm dot (D t z v - D t (X t) v) ≤ k * inner_norm dot v)}.

Section LinearizeAlong.

  Context `{Funext} {n : nat} (a b : R).

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).

  #[local] Instance isnormed_V `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsNormedModule V Rabs nV := isnormed_inner dot.

  Context (f : R -> V -> V) (D : R -> V -> V -> V).

  (** * 2. Uniform linearization *)

  Theorem linearized_of_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      (hD : forall t z, HasFDerivAt nV nV (f t) z (D t z))
      (X : R -> V) (hU : uniform_deriv_along D X a b)
    : uniformly_linearized f (fun t => D t (X t)) X a b.
  Proof.
    intros e pe. refine (Trunc_functor (-1) _ (hU e pe)). intros [rho [rho0 h]].
    refine (rho / 2; (Rdiv_pos _ _ rho0 Rlt_0_2, fun t u t1 t2 hu => _)).
    pose proof (fst (hD t (X t))) as bl.
    pose proof (bounded_hom (A := D t (X t))) as hom.
    assert (hu' : nV (u - X t) < rho).
    { refine (Rle_lt_trans _ _ _ hu _). linarith. }
    assert (hw : nV (X t - X t) < rho).
    { rewrite (group_inv_r (op := plus) (X t)), (inner_norm_zero dot). exact rho0. }
    pose proof (lipschitz_near nV nV (f t) (D t) (D t (X t)) (X t) rho e
                  (fun z _ => hD t z) (fun z v hz => h t z v t1 t2 hz) u (X t) hu' hw) as k.
    assert (q : f t u - D t (X t) u - (f t (X t) - D t (X t) (X t))
                = f t u - f t (X t) - D t (X t) (u - X t)).
    { pose proof (bounded_hom (A := D t (X t))).
      rewrite (modulehom_plus (D t (X t))), (grouphom_inv (D t (X t)) (X t)).
      apply path_forall. intro i.
      change (f t u i + - D t (X t) u i + - (f t (X t) i + - D t (X t) (X t) i)
              = f t u i + - f t (X t) i + - (D t (X t) u i + - D t (X t) (X t) i)).
      cring_paths. }
    rewrite q in k. exact k.
  Qed.

  (** * 3. Differentiable dependence *)

  Context (hab : a ≤ b) (L : R) (L0 : 0 ≤ L) (phi : V -> R -> V) (x0 : V).

  Local Notation A := (fun t => D t (phi x0 t)).

  Context (K : R) (K0 : 0 ≤ K) (Psi : V -> R -> V).

  (** The differentiability step of the proof of Teschl's Theorem 2.10 for [k = 1], with
      [A (t) = ∂f/∂x (t, φ x₀ t)]: [y ↦ φ y t] differentiable at [x₀], assuming the solutions
      [φ y], [Ψ v], the bound [K] and continuity of [A], and [uniform_deriv_along]. *)
  Theorem differentiable_dependence_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      (hD : forall t z, HasFDerivAt nV nV (f t) z (D t z)) (cf : IsContinuousField f)
      (hL : forall t y z, a ≤ t -> t ≤ b -> nV (f t y - f t z) ≤ L * nV (y - z))
      (hphi : forall y, solves_ivp f a b y (phi y)) (hU : uniform_deriv_along D (phi x0) a b)
      (cA : IsContinuousField A) (hK : forall t v, a ≤ t -> t ≤ b -> nV (A t v) ≤ K * nV v)
      (hPsi : forall v, solves_ivp A a b v (Psi v)) (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : HasDerivativeAt (fun y => phi y t) x0 (fun h => Psi h t).
  Proof.
    exact (differentiable_dependence a b hab f L L0 A (fun s => bounded_hom (IsBoundedLinear := fst (hD s (phi x0 s)))) K
             K0 phi x0 Psi cf hL cA
             hK hphi hPsi (linearized_of_deriv hD (phi x0) hU) t t1 t2).
  Qed.

End LinearizeAlong.

(** * 4. Examples *)

Example uniform_deriv_along_at `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} {n : nat}
  (D : R -> fvec (R := R) n -> fvec (R := R) n -> fvec (R := R) n) (X : R -> fvec (R := R) n)
  (a b : R)
  : uniform_deriv_along D X a b
    = forall k, 0 < k
      -> merely {rho : R & prod (0 < rho)
           (forall t z v, a ≤ t -> t ≤ b -> inner_norm dot (z - X t) < rho
            -> inner_norm dot (D t z v - D t (X t) v) ≤ k * inner_norm dot v)}
  := idpath.

(** A derivative constant in [z], as for the field [f (t, u) = u], is uniformly close along
    every curve. *)
Example uniform_deriv_along_const `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n : nat} (X : R -> fvec (R := R) n) (a b : R)
  : uniform_deriv_along (fun _ _ v => v) X a b.
Proof.
  intros k pk. refine (tr (1; (Rlt_0_1, fun t z v _ _ _ => _))).
  rewrite (group_inv_r (op := plus) v), (inner_norm_zero dot).
  exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ pk) (inner_norm_nonneg dot v)).
Qed.
