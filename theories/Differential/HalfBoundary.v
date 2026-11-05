(** The boundary of a manifold with boundary does not depend on the chart. If
    two smooth maps between open subsets of the half-space are inverse on one
    side, the first sends the boundary into the boundary
    ([half_inverse_boundary]): at a boundary point [x] sent off the boundary,
    the [0]th coordinate of the inverse has a local maximum at [h x], so the top
    row of its Jacobian [K] vanishes, while the Jacobian's uniqueness gives
    [K J = I] at [x]. So a transition preserves the boundary in both directions
    ([half_transition_boundary_iff]), and the boundary points of [M]
    ([boundary_point]) are those some chart, equivalently any chart at the
    point, sends to [x₀ = 0] ([boundary_point_chart]).

    Original, following Michor, *Topics in Differential Geometry* (2008),
    author's PDF, 10.8 (p. 128), who cites the inverse function theorem for this
    step. The argument here needs only the chain rule and a local maximum.

    Contents:
    1. Smooth inverses preserve the boundary
    2. Boundary points of a manifold with boundary
    3. The half-space

    Layer: Differential.
    Dependencies: C1On, CkOn, HalfSpace, HalfJacobian, HalfAtlas; Topology Space; Analysis Derivatives,
    FrechetDerivative, PartialIncrement, Rolle, DirectionalDerivative; LinearAlgebra
    DotProduct; Algebra Module, FreeModule, Matrix, MatrixRing; Combinatorics
    ListSum, FiniteSum; Reals Axioms, Derived, Ring, Inequalities, Abs, Dist, MinMax;
    Hierarchy FinSets, Operations, Notations, Subsets; HoTT Basics, Types,
    Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets.
From Quince.Reals Require Import Axioms Derived Ring Inequalities Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives FrechetDerivative PartialIncrement Rolle
  DirectionalDerivative.
From Quince.Topology Require Import Space.
From Quince.Differential Require Import CkOn C1On HalfSpace HalfJacobian HalfAtlas.

Local Open Scope hierarchy_scope.

Section Boundary.

  Context `{ExcludedMiddle} `{Funext}.

  (** * 1. Smooth inverses preserve the boundary *)

  Lemma hashalfjacobian_identity {n : nat} (A : fvec (R := R) n.+1 -> HProp)
    (f : fvec (R := R) n.+1 -> fvec (R := R) n.+1) (y : fvec (R := R) n.+1)
    (e : forall z, A z -> f z = z)
    : HasHalfJacobian A f y (identity_matrix n.+1).
  Proof.
    apply tr. exists (matrix_apply (identity_matrix n.+1)), 1.
    refine (Rlt_0_1, (fun k _ az => matrix_apply_identity _ @ (e _ az)^, _)).
    exact (deriv_linear (matrix_apply (identity_matrix n.+1)) y).
  Qed.

  Theorem half_inverse_boundary {n : nat} (A B : fvec (R := R) n.+1 -> HProp)
    (oA : IsOpenHalf A) (oB : IsOpenHalf B) (h k : fvec (R := R) n.+1 -> fvec (R := R) n.+1)
    (sh : IsSmoothHalf A h) (sk : IsSmoothHalf B k)
    (hAB : forall x, A x -> B (h x)) (hBA : forall y, B y -> A (k y))
    (e : forall x, A x -> k (h x) = x)
    (x : fvec (R := R) n.+1) (ax : A x) (x0 : x fin_zero = 0)
    : h x fin_zero = 0.
  Proof.
    pose proof (fst oB _ (hAB x ax)) as hy. change (h x fin_zero ≤ 0) in hy.
    destruct (Rle_lt_dec 0 (h x fin_zero)) as [p | p].
    { exact (Rle_antisym _ _ hy p). }
    apply Empty_rec.
    pose proof (hashalfjacobian_of_smooth A h sh x ax) as hJ.
    pose proof (hashalfjacobian_of_smooth B k sk (h x) (hAB x ax)) as hK.
    strip_truncations. destruct hJ as [J hJ], hK as [K hK].
    pose proof (hashalfjacobian_compose A B h k hAB x ax J K hJ hK) as hc.
    pose proof (hashalfjacobian_unique A oA _ x ax _ _ hc (hashalfjacobian_identity A _ x e)) as q.
    assert (row : forall j, K fin_zero j = 0).
    { intro j. strip_truncations. destruct hK as [G [s [ps [eG dG]]]].
      pose proof (isopenhalf_interior B oB _ (hAB x ax) p) as hb. strip_truncations.
      destruct hb as [r [pr hb]].
      assert (pa : 0 < Rmin r s) by exact (Rmin_pos _ _ pr ps).
      assert (val : forall t : R, t * t < Rmin r s
                -> prod (G (h x + scalar t (fbasis n.+1 j)) = k (h x + scalar t (fbasis n.+1 j)))
                     (B (h x + scalar t (fbasis n.+1 j)))).
      { intros t ht.
        assert (hd : dot (scalar t (fbasis n.+1 j)) (scalar t (fbasis n.+1 j)) = t * t)
          by exact (dot_scalar_basis t j).
        pose proof (Rmin_l r s) as a1. pose proof (Rmin_r r s) as a2.
        assert (u1 : dot (scalar t (fbasis n.+1 j)) (scalar t (fbasis n.+1 j)) < r)
          by (rewrite hd; linarith).
        assert (u2 : dot (scalar t (fbasis n.+1 j)) (scalar t (fbasis n.+1 j)) < s)
          by (rewrite hd; linarith).
        pose proof (hb _ u1) as bz. exact (eG _ u2 bz, bz). }
      refine (deriv_local_max (fun t => G (h x + scalar t (fbasis n.+1 j)) fin_zero) 0 _
                (Rmin 1 (Rmin r s)) (rpartial_of_deriv G K (h x) dG fin_zero j)
                (Rmin_pos _ _ Rlt_0_1 pa) _).
      intros t ht.
      assert (ha : Rabs t < Rmin 1 (Rmin r s)).
      { unfold Rdist in ht. assert (e0 : t - 0 = t) by ring_paths. rewrite e0 in ht. exact ht. }
      pose proof (val t (sq_lt_of_abs_lt t _ pa ha)) as [v1 v2].
      assert (m0 : 0 * 0 < Rmin r s).
      { assert (e0 : 0 * 0 = 0 :> R) by ring_paths. rewrite e0. exact pa. }
      pose proof (val 0 m0) as [v3 v4].
      assert (z : h x + scalar 0 (fbasis n.+1 j) = h x) by exact (add_scalar_zero (h x) _).
      cbn beta. rewrite v1, v3, z, (e x ax), x0.
      exact (fst oA _ (hBA _ v2)). }
    pose proof (ap (fun Q => Q fin_zero fin_zero) q) as q0. cbn beta in q0.
    assert (e0 : matrix_mult K J fin_zero fin_zero = 0).
    { unfold matrix_mult.
      refine (sum_fin_ext _ _ (fun _ => 0) (fun l => _) @ sum_fin_zero _).
      rewrite (row l). ring_paths. }
    assert (e1 : identity_matrix (R := R) n.+1 fin_zero fin_zero = 1)
      by exact (kronecker_refl n.+1 fin_zero).
    rewrite e0, e1 in q0.
    pose proof Rlt_0_1 as h1. rewrite <- q0 in h1. exact (Rlt_irrefl _ h1).
  Qed.

  (** * 2. Boundary points of a manifold with boundary *)

  Context {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n.+1) (psi : I -> fvec (R := R) n.+1 -> M)
    (Vc : I -> fvec (R := R) n.+1 -> HProp) `{!IsHalfAtlas Uc phi psi Vc}.

  Theorem half_transition_boundary (i j : I) (y : fvec (R := R) n.+1)
    (hy : half_transition_dom Uc psi Vc i j y) (y0 : y fin_zero = 0)
    : half_transition_map phi psi i j y fin_zero = 0.
  Proof.
    exact (half_inverse_boundary _ _ (half_transition_dom_open Uc phi psi Vc i j)
             (half_transition_dom_open Uc phi psi Vc j i) _ _
             (half_transition_smooth Uc phi psi Vc i j) (half_transition_smooth Uc phi psi Vc j i)
             (half_transition_maps Uc phi psi Vc i j) (half_transition_maps Uc phi psi Vc j i)
             (half_transition_inverse Uc phi psi Vc i j) y hy y0).
  Qed.

  Theorem half_transition_boundary_iff (i j : I) (y : fvec (R := R) n.+1)
    (hy : half_transition_dom Uc psi Vc i j y)
    : half_transition_map phi psi i j y fin_zero = 0 <-> y fin_zero = 0.
  Proof.
    split.
    - intro h0.
      pose proof (half_transition_boundary j i _ (half_transition_maps Uc phi psi Vc i j y hy) h0)
        as h1.
      rewrite (half_transition_inverse Uc phi psi Vc i j y hy) in h1. exact h1.
    - exact (half_transition_boundary i j y hy).
  Qed.

  (** [x] is a boundary point: some chart at [x] sends it to [x₀ = 0]. *)
  Definition boundary_point (x : M) : HProp
    := Build_HProp (merely {i : I & prod (Uc i x) (phi i x fin_zero = 0)}).

  Example boundary_point_at (x : M)
    : boundary_point x = Build_HProp (merely {i : I & prod (Uc i x) (phi i x fin_zero = 0)})
    := idpath.

  Theorem boundary_point_chart (i : I) (x : M) (u : Uc i x)
    : boundary_point x <-> phi i x fin_zero = 0.
  Proof.
    split.
    - intro hb. refine (Trunc_rec _ hb). intros [j [uj h0]].
      assert (hy : half_transition_dom Uc psi Vc j i (phi j x)).
      { refine (hchart_maps_to (IsHalfChart := hatlas_chart j) x uj, _).
        change (Uc i (psi j (phi j x))).
        rewrite (hchart_left (IsHalfChart := hatlas_chart j) x uj). exact u. }
      pose proof (half_transition_boundary j i _ hy h0) as h1.
      unfold half_transition_map in h1.
      rewrite (hchart_left (IsHalfChart := hatlas_chart j) x uj) in h1. exact h1.
    - intro h0. exact (tr (i; (u, h0))).
  Qed.

End Boundary.

(** * 3. The half-space *)

Section Model.

  Context `{ExcludedMiddle} `{Funext} (n : nat).

  Example boundary_point_model (x : half_model n)
    : boundary_point (I := Unit) (fun _ (_ : half_model n) => Build_HProp Unit) (fun _ => pr1) x
      <-> x.1 fin_zero = 0.
  Proof.
    exact (boundary_point_chart (M := half_model n) (H1 := open_half_model n)
             (fun _ _ => Build_HProp Unit) (fun _ => pr1) (fun _ => half_model_psi n)
             (fun _ => halfspace n) tt x tt).
  Qed.

End Model.
