(** Oriented atlases with boundary. An atlas with boundary is oriented when every
    Jacobian of every transition has positive determinant
    ([IsOrientedHalfAtlas]). A transition keeps the boundary, so
    [Differential/HalfJacobianTop] applies at a boundary point: the top row of the
    Jacobian is [(λ, 0, …, 0)] ([half_transition_top_zero]) with [λ ≥ 0]
    ([half_transition_top_nonneg]), and over an oriented atlas [λ] and the
    determinant of the rest are positive ([half_transition_factors_pos]). The
    half-space is oriented ([isorientedhalfatlas_model]).

    Original, following Michor, *Topics in Differential Geometry* (2008),
    author's PDF, Lemma 10.10 (p. 129). All dimensions [n.+1] are covered. In
    dimension [1] the rest is the empty matrix, and [[0, 1]] has no oriented
    atlas in this sense: the two ends need charts into [x₀ ≤ 0] with opposite
    signs. In dimension at least [2] a chart can be reflected in another coordinate.

    Contents:
    1. Oriented atlases with boundary
    2. The half-space

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets.
From Quince.Reals Require Import Axioms Inequalities.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.LinearAlgebra Require Import Determinant.
From Quince.Tensor Require Import WedgeOne.
From Quince.Topology Require Import Space.
From Quince.Differential Require Import HalfSpace HalfJacobian HalfJacobianTop HalfAtlas
  HalfBoundary.

Local Open Scope hierarchy_scope.

(** * 1. Oriented atlases with boundary *)

Section OrientedHalf.

  Context `{Funext} {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n.+1) (psi : I -> fvec (R := R) n.+1 -> M)
    (Vc : I -> fvec (R := R) n.+1 -> HProp).

  Local Notation dom := (half_transition_dom Uc psi Vc).
  Local Notation tau := (half_transition_map phi psi).

  (** Michor's [det d(u_α ∘ u_β⁻¹) > 0], boundary points included. A Jacobian
      exists at each point ([hashalfjacobian_of_smooth]) and is unique
      ([hashalfjacobian_unique]), so "every" here is "the". *)
  Definition IsOrientedHalfAtlas `{ua : Univalence} : Type
    := forall i j y, dom i j y -> forall J, HasHalfJacobian (dom i j) (tau i j) y J -> 0 < det J.

  Global Instance ishprop_isorientedhalfatlas `{ua : Univalence} : IsHProp IsOrientedHalfAtlas.
  Proof. unfold IsOrientedHalfAtlas. exact _. Qed.

  Lemma half_transition_nonpos `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsHalfAtlas0 : !IsHalfAtlas Uc phi psi Vc}
      (i j : I) (z : fvec (R := R) n.+1) (hz : dom i j z)
    : tau i j z fin_zero ≤ 0.
  Proof.
    exact (fst (half_transition_dom_open Uc phi psi Vc j i) _ (half_transition_maps Uc phi psi Vc i j z hz)).
  Qed.

  Example isorientedhalfatlas_at `{ua : Univalence}
    : IsOrientedHalfAtlas
      = forall i j y, dom i j y
          -> forall J, HasHalfJacobian (dom i j) (tau i j) y J -> 0 < det J
    := idpath.

  Section Boundary.

    Context (i j : I) (y : fvec (R := R) n.+1) (hy : dom i j y) (y0 : y fin_zero = 0)
      (J : matrix (R := R) n.+1 n.+1) (hJ : HasHalfJacobian (dom i j) (tau i j) y J).

    Theorem half_transition_top_zero `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsHalfAtlas0 : !IsHalfAtlas Uc phi psi Vc}
        (q : Fin n) : J fin_zero (fskip n fin_zero q) = 0.
    Proof.
      exact (halfjacobian_top_zero (dom i j) (tau i j) (half_transition_boundary Uc phi psi Vc i j)
               y hy y0 J hJ (half_transition_dom_open Uc phi psi Vc i j) q).
    Qed.

    Theorem half_transition_top_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsHalfAtlas0 : !IsHalfAtlas Uc phi psi Vc} : 0 ≤ J fin_zero fin_zero.
    Proof.
      exact (halfjacobian_top_nonneg (dom i j) (tau i j) (half_transition_boundary Uc phi psi Vc i j)
               (fun z hz => half_transition_nonpos i j z hz)
               y hy y0 J hJ (half_transition_dom_open Uc phi psi Vc i j)).
    Qed.

    Theorem half_transition_factors_pos `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsHalfAtlas0 : !IsHalfAtlas Uc phi psi Vc} (ho : IsOrientedHalfAtlas)
      : prod (0 < J fin_zero fin_zero)
          (0 < det (fun l k => J (fskip n fin_zero l) (fskip n fin_zero k))).
    Proof.
      exact (halfjacobian_factors_pos (dom i j) (tau i j)
               (half_transition_boundary Uc phi psi Vc i j) (fun z hz => half_transition_nonpos i j z hz)
               y hy y0 J hJ (half_transition_dom_open Uc phi psi Vc i j)
               (ho i j y hy J hJ)).
    Qed.

  End Boundary.

End OrientedHalf.

(** * 2. The half-space *)

Section Model.

  Context `{Funext} (n : nat).

  Local Instance open_half_model_inst `{ua : Univalence} : Open (half_model n) := open_half_model n.

  Theorem isorientedhalfatlas_model `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsOrientedHalfAtlas (I := Unit) (M := half_model n)
        (fun _ _ => Build_HProp Unit) (fun _ => pr1) (fun _ => half_model_psi n) (fun _ => halfspace n).
  Proof.
    intros i j y hy J hJ.
    assert (oA := half_transition_dom_open (M := half_model n)
                    (fun _ _ => Build_HProp Unit) (fun _ => pr1) (fun _ => half_model_psi n)
                    (fun _ => halfspace n) i j).
    pose proof (hashalfjacobian_unique _ oA _ y hy _ _ hJ
                  (hashalfjacobian_identity _ _ y (fun z hz => half_model_psi_on n z (fst hz)))) as e.
    rewrite e, det_identity. exact Rlt_0_1.
  Qed.

End Model.
