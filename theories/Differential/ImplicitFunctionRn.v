(** The implicit function theorem on [Rⁿ × Rᵐ]. Let
    [f : Rⁿ × Rᵐ → Rᵐ] have derivatives [L z] at every [z] near [(a, b)],
    tending to [D = L (a, b)], and let [w ↦ D (0, w)] have a linear inverse
    [C]. Then there are [r, s > 0] and [g : Rⁿ → Rᵐ] with [g a = b] such
    that, for [|x - a|² < s], [g x] is the unique [y] with [|y - b|² ≤ r]
    and [f (x, y) = f (a, b)]; and [g] has derivative
    [u ↦ - C (D (u, 0))] at [a] in the sense of section 5
    ([implicit_function_rn]).

    On [Rⁿ] and [Rᵐ] the distances are squared dot products, as in section
    5 and Differential/InverseFunctionRn. [Rⁿ × Rᵐ] carries the larger of
    the two Euclidean norms ([prod_norm]), which is equivalent to the
    Euclidean norm of [Rⁿ⁺ᵐ]; the library has no concatenation
    [fvec n × fvec m ≃ fvec (n + m)] to state the hypotheses through
    section 5's derivative instead.

    The proof is [implicit_function_of_deriv] of
    Differential/ImplicitFunction with [E = Rⁿ], [F = G = Rᵐ], Banach by
    Topology/Hilbert. [C] is bounded because every linear map on [fvec m]
    is ([isboundedlinear_hom]), and [D] is bounded because it is a Fréchet
    derivative. [fderiv_iff_deriv] turns [g]'s Fréchet derivative into
    section 5's.

    No excluded middle and no choice are used.

    Original; J. Lebl, *Basic Analysis II*, version 6.3 (2026-05-15),
    Theorem 8.5.6, p. 55, for the statement, there with [f] continuously
    differentiable on an open subset of [Rⁿ⁺ᵐ] and the Jacobian
    [∂ (f₁, …, fₘ) / ∂ (y₁, …, yₘ)] non-zero at [(p, q)]. Lebl's [g] is
    [C¹] on an open [W]; here [g] has a derivative at [a] only, the one his
    formula for [g' (p)] gives.

    Contents:
    1. The implicit function theorem on Rⁿ × Rᵐ

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Notations Monoid.
From Quince.Reals Require Import Axioms Derived Inequalities MinMax.
From Quince.Algebra Require Import Module ModuleHom FreeModule ProductRing ProductModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import FrechetDerivative.
From Quince.Topology Require Import InnerNorm Hilbert.
From Quince.Functional Require Import NormedInstances ProductNorm.
From Quince.Differential Require Import FDeriv FDerivEuclid ImplicitFunction InverseFunctionRn.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Section Rn.

  Context `{Funext}.

  #[local] Existing Instance isinnerproduct_dot.

  (** * 1. The implicit function theorem on Rⁿ × Rᵐ *)

  Theorem implicit_function_rn {n m : nat}
    (f : fvec (R := R) n * fvec (R := R) m -> fvec (R := R) m)
    (L : fvec n * fvec m -> fvec n * fvec m -> fvec m) (C : fvec m -> fvec m)
    `{!IsModuleHom (R := R) C} (a : fvec n) (b : fvec m)
    (hCD : forall w, C (L (a, b) (0, w)) = w) (hDC : forall z, L (a, b) (0, C z) = z)
    (r0 : R) (pr0 : 0 < r0)
    (hd : forall z, prod_norm (inner_norm dot) (inner_norm dot) (z - (a, b)) < r0
          -> HasFDerivAt (prod_norm (inner_norm dot) (inner_norm dot)) (inner_norm dot) f z (L z))
    (hc : forall eps, 0 < eps
          -> merely {d : R & prod (0 < d)
               (forall z v, prod_norm (inner_norm dot) (inner_norm dot) (z - (a, b)) < d
                -> inner_norm dot (L z v - L (a, b) v)
                   ≤ eps * prod_norm (inner_norm dot) (inner_norm dot) v)})
    : merely {r : R & {s : R & {g : fvec n -> fvec m & prod (prod (prod (0 < r) (0 < s)) (g a = b))
        (prod (forall x, dot (x - a) (x - a) < s
                 -> prod (prod (dot (g x - b) (g x - b) ≤ r) (f (x, g x) = f (a, b)))
                      (forall y, dot (y - b) (y - b) ≤ r -> f (x, y) = f (a, b) -> y = g x))
          (HasDerivativeAt g a (fun u => - C (L (a, b) (u, 0)))))}}}.
  Proof.
    pose (nE := inner_norm (dot (n := n))). pose (nF := inner_norm (dot (n := m))).
    assert (z0 : prod_norm nE nF ((a, b) - (a, b)) < r0).
    { rewrite group_inv_r. change (prod_norm nE nF (0, 0) < r0).
      unfold prod_norm, nE, nF. simpl. rewrite !(inner_norm_zero dot).
      exact (Rmax_lub_lt _ _ _ pr0 pr0). }
    pose proof (fst (hd (a, b) z0)) as bD.
    pose proof (isboundedlinear_hom C) as bC.
    pose proof (implicit_function_of_deriv nE nF nF f L (L (a, b)) C hCD hDC a b r0 pr0 hd hc)
      as imp.
    strip_truncations. destruct imp as [r [s [g [[[pr ps] ga] [hg dg]]]]].
    refine (tr (r * r; (s * s; (g; (((Rmult_lt_0_compat _ _ pr pr, Rmult_lt_0_compat _ _ ps ps),
                                     ga), (fun x hx => _, _)))))).
    - destruct (hg x (norm_lt_of_dot_lt _ s ps hx)) as [[h1 h2] h3].
      refine ((dot_le_of_norm_le _ r h1, h2), fun y hy e => h3 y _ e).
      exact (norm_le_of_dot_le _ r (Rlt_le_incl _ _ pr) hy).
    - exact (fst (fderiv_iff_deriv g a _) dg).
  Qed.

End Rn.

End Classical.
