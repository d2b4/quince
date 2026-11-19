(** A transition of a smooth atlas is a C¹ diffeomorphism. The transitions
    [τᵢⱼ] and [τⱼᵢ], with the Jacobians [Jᵢⱼ] and [Jⱼᵢ], are inverse to each other
    between the overlaps ([isc1diffeoon_transition]): the entries of the Jacobians
    are smooth, hence continuous ([continuous_transition_jacobian]), and
    continuous partials are a derivative. This is the hypothesis of
    [Differential/DiffeoIntegral]'s change of variables.

    Original, over [Differential/TransitionJacobian], [C1Diffeo] and [SmoothForm].
    Michor, *Topics in Differential Geometry* (2008), author's PDF, 10.3 (p. 125):
    "the diffeomorphisms [u_α ∘ v_β⁻¹ : v_β(U_α ∩ V_β) → u_α(U_α ∩ V_β)]".

    Contents:
    1. The Jacobian is continuous
    2. The diffeomorphism

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import FreeModule MatrixRing.
From Quince.Topology Require Import Space.
From Quince.Analysis Require Import ContinuityVec FrechetDerivative OpenSubsets.
From Quince.Differential Require Import CkOn CkOnCompose Chart Atlas SmoothMap
  SmoothForm TransitionJacobian C1Diffeo.

Local Open Scope hierarchy_scope.

Section TransitionDiffeo.

  Context {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp).

  Local Notation dom := (transition_dom Uc psi Vc).
  Local Notation tau := (transition_map phi psi).
  Local Notation jac := (transition_jacobian Uc phi psi Vc).

  (** * 1. The Jacobian is continuous *)

  Lemma continuous_transition_jacobian `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (i j : I) (y : fvec (R := R) n) (hy : dom i j y)
    (l : Fin n) : continuous_at_vec (fun z => jac i j z l) y.
  Proof.
    apply continuous_at_vec_of_coords; intro k.
    exact (isckon_continuous _ (transition_dom_open Uc phi psi Vc i j) 0 _
             (issmoothon_isckon _ _
                (issmoothon_read_jacobian Uc phi psi Vc Uc phi psi Vc idmap
                   (issmoothmap_idmap Uc phi psi Vc) i j l k) 1) y hy).
  Qed.

  (** * 2. The diffeomorphism *)

  Lemma hasderivative_transition `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (i j : I) (y : fvec (R := R) n) (hy : dom i j y)
    : HasDerivativeAt (tau i j) y (matrix_apply (jac i j y)).
  Proof.
    exact (deriv_of_partials_on (dom i j) (transition_dom_open Uc phi psi Vc i j) (tau i j)
             (jac i j) (fun z hz l k => transition_jacobian_spec Uc phi psi Vc i j z hz l k)
             (continuous_transition_jacobian i j) y hy).
  Qed.

  Lemma transition_map_inv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (i j : I) (y : fvec (R := R) n) (hy : dom i j y)
    : tau j i (tau i j y) = y.
  Proof.
    exact (chart_transition_inv _ _ _ _ _ _ _ _ (ci := atlas_chart i) (cj := atlas_chart j) y hy).
  Qed.

  Lemma transition_dom_swap `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (i j : I) (y : fvec (R := R) n) (hy : dom i j y)
    : dom j i (tau i j y).
  Proof. exact (transition_dom_next Uc phi psi Vc i j i y hy (transition_dom_self Uc phi psi Vc i y (fst hy))). Qed.

  Global Instance isc1diffeoon_transition `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (i j : I)
    : IsC1DiffeoOn (dom i j) (dom j i) (tau i j) (tau j i) (jac i j) (jac j i).
  Proof.
    snapply Build_IsC1DiffeoOn.
    - exact (transition_dom_open Uc phi psi Vc i j).
    - exact (transition_dom_open Uc phi psi Vc j i).
    - exact (transition_dom_swap i j).
    - exact (transition_dom_swap j i).
    - exact (transition_map_inv i j).
    - exact (transition_map_inv j i).
    - exact (hasderivative_transition i j).
    - exact (hasderivative_transition j i).
    - exact (continuous_transition_jacobian i j).
    - exact (continuous_transition_jacobian j i).
  Qed.

End TransitionDiffeo.

(** The one chart of [Rⁿ]: its transition is the identity, a diffeomorphism. *)
Example isc1diffeoon_transition_id `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
  : IsC1DiffeoOn (n := n)
      (transition_dom (fun _ _ => Build_HProp Unit) (fun _ => idmap) (fun _ _ => Build_HProp Unit) tt tt)
      (transition_dom (fun _ _ => Build_HProp Unit) (fun _ => idmap) (fun _ _ => Build_HProp Unit) tt tt)
      (transition_map (fun _ => idmap) (fun _ => idmap) tt tt)
      (transition_map (fun _ => idmap) (fun _ => idmap) tt tt) _ _
  := isc1diffeoon_transition (M := fvec n) (H := open_fvec n) (n := n) (I := Unit) _ _ _ _
       (A := issmoothatlas_id n) tt tt.
