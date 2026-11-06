(** The orientation the boundary inherits. At a boundary point [(0, t)], the
    Jacobian [J] of a transition [τ] of [M] restricts to the Jacobian of the
    transition of the boundary: dropping the first row and column of [J] gives
    [J'] ([boundary_jacobian_rest]), since along the slice [x₀ = 0] the boundary's
    transition is [τ] with its [0]th coordinate dropped. By
    [Differential/HalfOrientation], [det J = λ · det J'] with both factors positive
    over an oriented atlas, so the boundary atlas is oriented
    ([isorientedatlas_boundary]), by the same charts with [x₀] dropped and no sign.

    Original, following Michor, *Topics in Differential Geometry* (2008),
    author's PDF, Lemma 10.10 (p. 129). With Michor's half-space [x₀ ≤ 0] the
    restricted charts carry no sign. The theorem holds for all [n], but in
    dimension [1] it says nothing: a [0 × 0] determinant is [1], so every
    atlas of a [0]-manifold is oriented ([isorientedatlas_dim_zero]), and the sign
    a boundary point of a [1]-manifold would carry is not recorded.

    Contents:
    1. The boundary's Jacobian
    2. The boundary atlas is oriented
    3. The half-space and dimension zero

    Layer: Differential.
    Dependencies: CkOn, C1On, Chart, Atlas, SmoothMap, ChartJacobian, VecInsert, VecPrepend, HalfSpace,
    HalfJacobian, HalfJacobianTop, HalfAtlas, HalfBoundary, HalfOrientation, BoundaryChart,
    BoundaryAtlas,
    DetFirstRow, TransitionJacobian, Orientation; Tensor WedgeOne; Topology Space;
    Analysis Derivatives, PartialIncrement, FunctionLimits; LinearAlgebra DotProduct,
    Determinant; Algebra Module, FreeModule, Matrix; Reals Axioms, Derived, Ring, Order,
    Inequalities, Abs, Dist, MinMax; Hierarchy FinSets, Operations, Notations, Subsets;
    HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule Matrix.
From Quince.LinearAlgebra Require Import DotProduct Determinant.
From Quince.Tensor Require Import WedgeOne.
From Quince.Topology Require Import Space.
From Quince.Analysis Require Import Derivatives FunctionLimits PartialIncrement.
From Quince.Differential Require Import CkOn C1On Chart Atlas SmoothMap ChartJacobian VecInsert VecPrepend HalfSpace
  HalfJacobian HalfJacobianTop HalfAtlas HalfBoundary HalfOrientation DetFirstRow BoundaryChart BoundaryAtlas
  TransitionJacobian Orientation.

Local Open Scope hierarchy_scope.

Section BoundaryOrientation.

  Context `{ExcludedMiddle} `{Univalence} {M : Type} `{Open M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n.+1)
    (psi : I -> fvec (R := R) n.+1 -> M) (Vc : I -> fvec (R := R) n.+1 -> HProp)
    `{!IsHalfAtlas Uc phi psi Vc}.

  Local Notation bdom := (boundary_dom Uc phi).
  Local Notation chi := (boundary_phi Uc phi).
  Local Notation theta := (boundary_psi Uc phi psi Vc).
  Local Notation cod := (boundary_cod Uc phi Vc).
  Local Notation hdom := (half_transition_dom Uc psi Vc).
  Local Notation tau := (half_transition_map phi psi).

  (** * 1. The boundary's Jacobian *)

  (** The slice point of an overlap of boundary charts is in the overlap of [M]. *)
  Lemma boundary_transition_dom (c d : boundary_index Uc phi) (t : fvec (R := R) n)
    (ht : transition_dom bdom theta cod c d t) : hdom c.1 d.1 (fprepend 0 t).
  Proof.
    refine (fst ht, _).
    exact (transport (Uc d.1) (boundary_psi_on Uc phi psi Vc c t (fst ht)) (snd ht)).
  Qed.

  Lemma prepend_line {k : nat} (t : fvec (R := R) k) (s : R) (q : Fin k)
    : fprepend 0 t + scalar s (fbasis k.+1 (fskip k fin_zero q))
      = fprepend 0 (t + scalar s (fbasis k q)).
  Proof. rewrite fprepend_plus, fprepend_scalar, fprepend_basis. reflexivity. Qed.

  (** Dropping the first row and column of [J] gives the boundary's Jacobian. *)
  Theorem boundary_jacobian_rest (c d : boundary_index Uc phi) (t : fvec (R := R) n)
    (ht : transition_dom bdom theta cod c d t) (J : matrix (R := R) n.+1 n.+1)
    (hJ : HasHalfJacobian (hdom c.1 d.1) (tau c.1 d.1) (fprepend 0 t) J)
    : transition_jacobian bdom chi theta cod c d t
      = fun l k => J (fskip n fin_zero l) (fskip n fin_zero k).
  Proof.
    apply path_forall; intro l; apply path_forall; intro k.
    pose proof (boundary_transition_dom c d t ht) as hy.
    strip_truncations. destruct hJ as [F [r [pr [eF dF]]]].
    pose proof (halfjacobian_line (hdom c.1 d.1) (half_transition_dom_open Uc phi psi Vc c.1 d.1)
                  F (tau c.1 d.1) (fprepend 0 t) hy r pr eF (fskip n fin_zero k)) as hl.
    strip_truncations. destruct hl as [a [pa hl]].
    assert (val : forall s : R, Rabs s < a
              -> transition_map chi theta c d (t + scalar s (fbasis n k)) l
                 = F (fprepend 0 t + scalar s (fbasis n.+1 (fskip n fin_zero k))) (fskip n fin_zero l)).
    { intros s hs.
      assert (h0 : fprepend (0 : R) t fin_zero + s * fbasis n.+1 (fskip n fin_zero k) fin_zero ≤ 0).
      { rewrite fprepend_zero, fskip_basis_zero.
        assert (e0 : (0 : R) + s * 0 = 0) by ring_paths. rewrite e0. exact (Rle_refl 0). }
      destruct (hl s hs h0) as [az eq].
      rewrite eq. rewrite (prepend_line t s k) in az |- *.
      unfold half_transition_map, transition_map, read_map. cbn.
      unfold boundary_phi. rewrite (boundary_psi_on Uc phi psi Vc c _ (fst az)).
      reflexivity. }
    refine (limit_eq_frequent _ _ _ _ (transition_jacobian_spec bdom chi theta cod c d t ht l k)
              (rpartial_of_deriv F J (fprepend 0 t) dF (fskip n fin_zero l) (fskip n fin_zero k)) _).
    intros e pe.
    set (b := Rmin e a).
    assert (pb : 0 < b) by exact (Rmin_pos _ _ pe pa).
    assert (p2 : 0 < b / 2) by linarith.
    assert (b1 : b ≤ e) by exact (Rmin_l e a). assert (b2 : b ≤ a) by exact (Rmin_r e a).
    apply tr. exists (b / 2). refine (Rlt_neq _ p2, (_, _)).
    - unfold Rdist. assert (e0 : b / 2 - 0 = b / 2) by ring_paths. rewrite e0.
      rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ p2)). linarith.
    - assert (a0 : Rabs 0 < a) by (rewrite Rabs_R0; exact pa).
      assert (a1 : Rabs (0 + b / 2) < a).
      { assert (e1 : (0 : R) + b / 2 = b / 2) by ring_paths. rewrite e1.
        rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ p2)). linarith. }
      cbn beta. rewrite (val _ a1), (val 0 a0). reflexivity.
  Qed.

  (** * 2. The boundary atlas is oriented *)

  (** Michor's Lemma 10.10. *)
  Theorem isorientedatlas_boundary (ho : IsOrientedHalfAtlas Uc phi psi Vc)
    : IsOrientedAtlas bdom chi theta cod.
  Proof.
    intros c d t ht.
    pose proof (boundary_transition_dom c d t ht) as hy.
    pose proof (hashalfjacobian_of_smooth _ _ (half_transition_smooth Uc phi psi Vc c.1 d.1)
                  (fprepend 0 t) hy) as hJ.
    strip_truncations. destruct hJ as [J hJ].
    rewrite (boundary_jacobian_rest c d t ht J hJ).
    exact (snd (half_transition_factors_pos Uc phi psi Vc c.1 d.1 _ hy
                  (fprepend_zero (0 : R) t) J hJ ho)).
  Qed.

End BoundaryOrientation.

(** * 3. The half-space and dimension zero *)

Section Examples.

  Context `{ExcludedMiddle} `{Univalence}.

  Local Instance open_half_model_inst' (n : nat) : Open (half_model n) := open_half_model n.

  Example isorientedatlas_boundary_model (n : nat)
    : IsOrientedAtlas
        (boundary_dom (I := Unit) (M := half_model n) (fun _ _ => Build_HProp Unit) (fun _ => pr1))
        (boundary_phi (fun _ _ => Build_HProp Unit) (fun _ => pr1))
        (boundary_psi (fun _ _ => Build_HProp Unit) (fun _ => pr1) (fun _ => half_model_psi n)
           (fun _ => halfspace n))
        (boundary_cod (fun _ _ => Build_HProp Unit) (fun _ => pr1) (fun _ => halfspace n))
    := isorientedatlas_boundary _ _ _ _ (isorientedhalfatlas_model n).

  (** A [0 × 0] determinant is [1]. *)
  Theorem isorientedatlas_dim_zero {M : Type} `{Open M} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) 0) (psi : I -> fvec (R := R) 0 -> M)
    (Vc : I -> fvec (R := R) 0 -> HProp) `{!IsSmoothAtlas Uc phi psi Vc}
    : IsOrientedAtlas Uc phi psi Vc.
  Proof.
    intros i j y _.
    assert (e : transition_jacobian Uc phi psi Vc i j y = identity_matrix 0).
    { apply path_forall; intro l. exact (Empty_rec l). }
    rewrite e, det_identity. exact Rlt_0_1.
  Qed.

End Examples.
