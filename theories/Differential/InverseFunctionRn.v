(** The inverse function theorem on [Rⁿ]. Let [f : Rⁿ → Rⁿ] have
    derivatives [L z] in the sense of section 5 ([HasDerivativeAt]) at
    every [z] near [x₀], tending to [L x₀] as [z → x₀], and let [L x₀] have
    a linear inverse [B]. Then there are [r, s > 0] and [g : Rⁿ → Rⁿ] such
    that, for [|y - f x₀|² < s], [g y] is the unique [x] with
    [|x - x₀|² ≤ r] and [f x = y]; and [g] has derivative [B] at [f x₀]
    ([inverse_function_rn]). Every distance is a squared dot product, as in
    section 5.

    The proof is [inverse_function_fderiv] of Differential/InverseFunctionDeriv
    on the Banach space [(fvec n, inner_norm dot)] (Topology/Hilbert).
    [fderiv_iff_deriv] of Differential/FDerivEuclid turns section 5's
    derivatives into Fréchet ones and back, every linear map on [fvec n] is
    bounded ([isboundedlinear_hom]), and a squared distance below [d] is a
    distance below [√d].

    No excluded middle and no choice are used.

    Original; J. Lebl, *Basic Analysis II*, version 6.3 (2026-05-15),
    Theorem 8.5.1, p. 51, for the statement, there with [f] continuously
    differentiable on an open set and [f' (p)] invertible. Lebl's
    conclusion is stronger: open [V], [W] with [f (V) = W], and [g]
    continuously differentiable on [W] with [g' (y) = f' (g y)⁻¹]; here [g]
    has a derivative at [f x₀] only.

    Contents:
    1. Squared distances and distances
    2. The inverse function theorem on Rⁿ

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Notations Monoid OrderedSquares CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle.
From Quince.Algebra Require Import Module ModuleHom FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Sqrt FrechetDerivative.
From Quince.Topology Require Import InnerNorm Hilbert.
From Quince.Functional Require Import NormedInstances BoundedLinear.
From Quince.Differential Require Import FDeriv StrictDeriv FDerivEuclid InverseFunctionDeriv.

Local Open Scope hierarchy_scope.

Section Rn.

  #[local] Existing Instance isinnerproduct_dot.

  (** * 1. Squared distances and distances *)

  Lemma dot_lt_of_norm_lt `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (v : fvec (R := R) n) (d : R) (pd : 0 < d)
    (h : inner_norm dot v < sqrt d) : dot v v < d.
  Proof.
    pose proof (sqr_lt_compat _ _ (inner_norm_nonneg dot v) h) as q.
    rewrite (sqrt_sqrt d (Rlt_le_incl _ _ pd)), dot_norm_square in q. exact q.
  Qed.

  Lemma norm_lt_of_dot_lt `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (v : fvec (R := R) n) (s : R) (ps : 0 < s)
    (h : dot v v < s * s) : inner_norm dot v < s.
  Proof.
    rewrite <- (dot_norm_square v) in h.
    pose proof (abs_lt_of_sqr_lt _ _ ps h) as q.
    rewrite (Rabs_pos_eq _ (inner_norm_nonneg dot v)) in q. exact q.
  Qed.

  Lemma dot_le_of_norm_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (v : fvec (R := R) n) (r : R)
    (h : inner_norm dot v ≤ r) : dot v v ≤ r * r.
  Proof.
    rewrite <- (dot_norm_square v). exact (square_le _ _ (inner_norm_nonneg dot v) h).
  Qed.

  Lemma norm_le_of_dot_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (v : fvec (R := R) n) (r : R) (pr : 0 ≤ r)
    (h : dot v v ≤ r * r) : inner_norm dot v ≤ r.
  Proof.
    rewrite <- (dot_norm_square v) in h.
    exact (le_of_square_le _ _ pr h).
  Qed.

  (** Derivatives tending to [A] in squared distances tend to it in
      distances: given [ε], ask the squared form for [ε²] and take [√d]. *)
  Lemma deriv_near_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (L : fvec (R := R) n -> fvec (R := R) n -> fvec (R := R) m)
    (A : fvec n -> fvec m) (x0 : fvec n)
    (hc : forall eps, 0 < eps
          -> merely {d : R & prod (0 < d)
               (forall z v, dot (z - x0) (z - x0) < d
                -> dot (L z v - A v) (L z v - A v) ≤ eps * dot v v)})
    : forall eps, 0 < eps
      -> merely {d : R & prod (0 < d)
           (forall z v, inner_norm dot (z - x0) < d
            -> inner_norm dot (L z v - A v) ≤ eps * inner_norm dot v)}.
  Proof.
    intros eps pe.
    refine (Trunc_functor (-1) _ (hc (eps * eps) (Rmult_lt_0_compat _ _ pe pe))).
    intros [d [pd h1]].
    refine (sqrt d; (sqrt_lt_pos d pd, fun z v hz => _)).
    pose proof (h1 z v (dot_lt_of_norm_lt _ d pd hz)) as b.
    apply norm_le_of_dot_le.
    - exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ pe) (inner_norm_nonneg dot v)).
    - assert (e : eps * inner_norm dot v * (eps * inner_norm dot v)
                  = (eps * eps) * (inner_norm dot v * inner_norm dot v)) by cring_paths.
      rewrite e, dot_norm_square. exact b.
  Qed.

  (** * 2. The inverse function theorem on Rⁿ *)

  Theorem inverse_function_rn `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (f : fvec (R := R) n -> fvec (R := R) n)
    (L : fvec n -> fvec n -> fvec n) (B : fvec n -> fvec n) `{!IsModuleHom (R := R) B}
    (x0 : fvec n) (hBA : forall v, B (L x0 v) = v) (hAB : forall w, L x0 (B w) = w)
    (r0 : R) (pr0 : 0 < r0)
    (hd : forall z, dot (z - x0) (z - x0) < r0 -> HasDerivativeAt f z (L z))
    (hc : forall eps, 0 < eps
          -> merely {d : R & prod (0 < d)
               (forall z v, dot (z - x0) (z - x0) < d
                -> dot (L z v - L x0 v) (L z v - L x0 v) ≤ eps * dot v v)})
    : merely {r : R & {s : R & {g : fvec n -> fvec n & prod (prod (prod (0 < r) (0 < s))
        (forall y, dot (y - f x0) (y - f x0) < s
          -> prod (prod (dot (g y - x0) (g y - x0) ≤ r) (f (g y) = y))
               (forall x, dot (x - x0) (x - x0) ≤ r -> f x = y -> x = g y)))
        (HasDerivativeAt g (f x0) B)}}}.
  Proof.
    pose (nd := inner_norm (dot (n := n))).
    assert (hd' : forall z, nd (z - x0) < sqrt r0 -> HasFDerivAt nd nd f z (L z)).
    { intros z hz. apply (snd (fderiv_iff_deriv f z (L z))).
      exact (hd z (dot_lt_of_norm_lt _ r0 pr0 hz)). }
    assert (z0 : nd (x0 - x0) < sqrt r0).
    { rewrite group_inv_r. unfold nd. rewrite (inner_norm_zero dot). exact (sqrt_lt_pos r0 pr0). }
    pose proof (fst (hd' x0 z0)) as bA.
    pose proof (isboundedlinear_hom B) as bB.
    pose proof (strict_of_deriv nd nd f L (L x0) x0 (sqrt r0) (sqrt_lt_pos r0 pr0) hd'
                  (deriv_near_norm L (L x0) x0 hc)) as hs.
    pose proof (bounded_const nd nd B) as kB. strip_truncations. destruct kB as [KB [pK hK]].
    pose proof (inverse_function_fderiv nd nd f (L x0) B hBA hAB KB pK hK x0 hs) as inv.
    strip_truncations. destruct inv as [r [s [g [[[pr ps] hg] dg]]]].
    refine (tr (r * r; (s * s; (g; (((Rmult_lt_0_compat _ _ pr pr, Rmult_lt_0_compat _ _ ps ps),
                                     fun y hy => _), _))))).
    - destruct (hg y (norm_lt_of_dot_lt _ s ps hy)) as [[h1 h2] h3].
      refine ((dot_le_of_norm_le _ r h1, h2), fun x hx e => h3 x _ e).
      exact (norm_le_of_dot_le _ r (Rlt_le_incl _ _ pr) hx).
    - exact (fst (fderiv_iff_deriv g (f x0) B) dg).
  Qed.

End Rn.
