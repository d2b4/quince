(** Least squares over the reals is a convex problem. Section 11's
    residual sum of squares [rss A b x = |b - A x|²] is [|A x - b|²],
    which satisfies
    [|A y - b|² = |A x - b|² + 2 ⟨A x - b, A (y - x)⟩ + |A (y - x)|²],
    and [⟨A x - b, A (y - x)⟩ = ⟨Aᵀ (A x - b), y - x⟩], so it is
    supported by [2 Aᵀ (A x - b)] and convex (Optimization/ConvexVec).
    That vector is its gradient, by the chain rule through the square
    of the norm. A zero of [Aᵀ (A x - b)], a solution of the normal
    equations, minimises it, by section 11's [least_squares_iff_normal]
    over the reals' decidable paths.

    Original; Boyd and Vandenberghe, *Convex Optimization* (2004,
    seventh printing 2009), section 3.1.3, (3.2), p. 69, and section
    4.2.3, Example 4.5, p. 140, for the statements: least squares is
    that example's quadratic with [P = 2 AᵀA], and of its criterion
    [P x + q = 0] this file proves that a solution minimises.

    Contents:
    1. The supporting gradient of the residual sum of squares
    2. Convexity, gradient and minimisers

    Layer: Optimization.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders
  Monoid Group HPropLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module ModuleHom FreeModule Matrix MatrixRing MatrixTranspose
  Convex.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm LeastSquares.
From Quince.Analysis Require Import FrechetDerivative Gradient VecChainRule.
From Quince.Optimization Require Import ConvexVec.

Local Open Scope hierarchy_scope.

(** * 1. The supporting gradient of the residual sum of squares *)

(** [2 Aᵀ (A x - b)]. *)
Definition rss_grad {m n : nat} (A : matrix (R := R) m n) (b : fvec m) (x : fvec n) : fvec n
  := scalar 2 (matrix_apply (matrix_transpose A) (matrix_apply A x - b)).

Example rss_grad_at {m n : nat} (A : matrix (R := R) m n) (b : fvec m) (x : fvec n)
  : rss_grad A b x = scalar 2 (matrix_apply (matrix_transpose A) (matrix_apply A x - b))
  := idpath.

Section LeastSquaresConvex.

  (** Section 11's [rss A b x = |b - A x|²] is [|A x - b|²]. *)
  Lemma rss_flip `{ua : Univalence}
      `{H : Funext} {m n : nat} (A : matrix (R := R) m n) (b : fvec (R := R) m)
      (x : fvec n) : rss A b x = dot (matrix_apply A x - b) (matrix_apply A x - b).
  Proof.
    assert (e : b - matrix_apply A x = - (matrix_apply A x - b)).
    { apply path_forall. intros k. change (b k + - matrix_apply A x k
        = - (matrix_apply A x k + - b k)). cring_paths. }
    unfold rss. rewrite e, dot_neg_l, (dot_comm _ (- _)), dot_neg_l. cring_paths.
  Qed.

  Lemma rss_supported `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {m n : nat} (A : matrix (R := R) m n) (b : fvec (R := R) m)
      : IsSupportedOnVec ⊤ (rss A b) (rss_grad A b).
  Proof.
    intros x y _ _. rewrite (rss_flip A b x), (rss_flip A b y).
    pose (r := matrix_apply A x - b). pose (d := matrix_apply A (y - x)).
    assert (ey : matrix_apply A y - b = r + d).
    { unfold r, d. rewrite matrix_apply_plus, (modulehom_neg (matrix_apply A)).
      apply path_forall. intros k. change (matrix_apply A y k + - b k
        = matrix_apply A x k + - b k + (matrix_apply A y k + - matrix_apply A x k)).
      cring_paths. }
    assert (eg : dot (rss_grad A b x) (y - x) = 2 * dot r d).
    { unfold rss_grad. rewrite dot_scalar_l.
      exact (ap (fun s => 2 * s) (dot_transpose_apply A r _)). }
    assert (e2 : dot (matrix_apply A y - b) (matrix_apply A y - b)
                 = dot r r + dot r d + (dot r d + dot d d)).
    { rewrite ey, dot_plus_l, (dot_plus_r r r d), (dot_plus_r d r d), (dot_comm d r).
      reflexivity. }
    rewrite eg, e2. change (dot r r + 2 * dot r d ≤ dot r r + dot r d + (dot r d + dot d d)).
    pose proof (dot_self_nonneg d). linarith.
  Qed.

  (** * 2. Convexity, gradient and minimisers *)

  Theorem rss_convex `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {m n : nat} (A : matrix (R := R) m n) (b : fvec (R := R) m)
      : IsConvexOnVec ⊤ (rss A b).
  Proof. exact (convex_of_supported_vec ⊤ (convex_top R) _ _ (rss_supported A b)). Qed.

  Theorem rss_gradient `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {m n : nat} (A : matrix (R := R) m n) (b : fvec (R := R) m)
      (x : fvec n) : HasGradientAt (rss A b) x (rss_grad A b x).
  Proof.
    rewrite (path_forall (rss A b) _ (rss_flip A b)).
    pose proof (deriv_plus (matrix_apply A) (fun _ => - b) x (matrix_apply A) (fun _ => 0)
                  (deriv_linear (matrix_apply A) x) (deriv_const (- b) x)) as ha.
    pose proof (deriv_compose _ (as_vec1 (fun y => dot y y)) x _ _ ha
                  (grad_sq (matrix_apply A x - b))) as hc.
    refine (transport (HasDerivativeAt
                        (as_vec1 (fun y => dot (matrix_apply A y - b) (matrix_apply A y - b))) x)
              _ hc).
    apply path_forall. intros v. apply path_forall. intros k.
    change (dot (scalar 2 (matrix_apply A x - b)) (matrix_apply A v + 0)
            = dot (rss_grad A b x) v).
    unfold rss_grad. rewrite !dot_scalar_l, dot_transpose_apply.
    apply ap. apply ap. apply path_forall. intros i.
    change (matrix_apply A v i + 0 = matrix_apply A v i).
    cring_paths.
  Qed.

  (** A solution of the normal equations minimises: section 11's
      [least_squares_iff_normal], over the reals' decidable paths. *)
  Theorem rss_min_of_normal `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {m n : nat} (A : matrix (R := R) m n) (b : fvec (R := R) m) (x : fvec n)
    (hx : matrix_apply (matrix_transpose A) (matrix_apply A x - b) = 0)
    : forall y, rss A b x ≤ rss A b y.
  Proof.
    apply (snd (least_squares_iff_normal (DecidablePaths0 := R_decpaths) A b x)).
    rewrite matrix_apply_plus, (modulehom_neg (matrix_apply (matrix_transpose A))) in hx.
    exact (group_cancel_r (op := plus) _ _ _ (hx @ (group_inv_r (op := plus) _)^)).
  Qed.

End LeastSquaresConvex.
