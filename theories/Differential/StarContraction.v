(** The contraction of a star-shaped open set, smooth on all of [U × R]. For [U]
    star-shaped about [x₀], [h (x, t) = x₀ + λ t (x - x₀)] ([star_homotopy]) maps
    [U × R] into [U], with [h (·, 1)] the identity and [h (·, 0)] constant at [x₀].
    The ray [x₀ + t (x - x₀)] leaves [U] for [t] outside [[0, 1]], so [λ]
    ([unit_ramp]) is smooth with values in [[0, 1]], [λ 0 = 0] and [λ 1 = 1]. Also
    a Jacobian of any smooth map, with no choice ([smooth_jacobian]).

    Original: the contraction that the proof of Theorem 10.17 (p. 131) assumes in
    Sjamaar, *Manifolds and Differential Forms*, revised edition (2017). The ramp
    is [Differential/SmoothPlateau] on the line.

    Contents:
    1. A Jacobian of a smooth map
    2. The ramp
    3. The contraction

    Layer: Differential.
    Dependencies: SmoothPlateau, CkOn, SmoothOn, FormSums, ClosedForms; Analysis
    CylinderIntegral, RadialIntegral, Derivatives, OpenVec, OpenSubsets,
    PartialIncrement; Algebra FreeModule, Matrix, MatrixRing, MatrixTranspose;
    LinearAlgebra DotProduct; Numbers Linarith; Reals Axioms, Derived, Ring,
    Inequalities; Hierarchy List, FinSets, Operations, Notations; HoTT Basics, Types,
    Truncations, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule Matrix MatrixRing MatrixTranspose.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives OpenVec OpenSubsets PartialIncrement
  CylinderIntegral RadialIntegral.
From Quince.Differential Require Import CkOn SmoothOn SmoothPlateau FormSums ClosedForms.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. A Jacobian of a smooth map *)

Section Jacobian.

  Context `{ExcludedMiddle} `{Funext} {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (f : fvec (R := R) n -> fvec (R := R) m) (sf : IsSmoothMapOn U f).

  (** The first partials of each component, with no choice. *)
  Definition smooth_jacobian (y : fvec (R := R) n) : matrix (R := R) m n
    := fun l j => smooth_family U oU (fun z => f z l) (issmoothon_isckon U _ (sf l)) [j] y.

  Example smooth_jacobian_at (y : fvec (R := R) n) (l : Fin m) (j : Fin n)
    : smooth_jacobian y l j
      = smooth_family U oU (fun z => f z l) (issmoothon_isckon U _ (sf l)) [j] y
    := idpath.

  Lemma smooth_jacobian_spec (y : fvec (R := R) n) (uy : U y) (l : Fin m) (j : Fin n)
    : rpartial (fun z => f z l) y j (smooth_jacobian y l j).
  Proof.
    pose proof (fst (smooth_family_spec U oU (fun z => f z l)
                       (issmoothon_isckon U _ (sf l)) 1%nat)) as s.
    exact (rpartial_eq_on U oU _ _ y uy j _ (fst s) (snd s nil _ y uy j)).
  Qed.

End Jacobian.

(** * 2. The unit_ramp *)

(** Smooth, valued in [[0, 1]], [0] at [0] and [1] at [1]: the plateau on the line
    about [1], which is [1] only at [1] and [0] from distance [1]. *)
Definition unit_ramp (t : R) : R := ball_plateau (n := 1) (fun _ => 1) 0 1 (fun _ => t).

Example unit_ramp_at (t : R) : unit_ramp t = ball_plateau (n := 1) (fun _ => 1) 0 1 (fun _ => t)
  := idpath.

Lemma unit_ramp_dot (t : R)
  : dot (n := 1) ((fun _ => t) - (fun _ => 1)) ((fun _ => t) - (fun _ => 1)) = (t - 1) * (t - 1).
Proof. change (0 + (t - 1) * (t - 1) = (t - 1) * (t - 1)). ring_paths. Qed.

Lemma unit_ramp_one : unit_ramp 1 = 1.
Proof.
  unfold unit_ramp. apply ball_plateau_one; [linarith|]. rewrite unit_ramp_dot.
  assert (e : (1 - 1) * (1 - 1) = (0 : R)) by ring_paths. rewrite e. linarith.
Qed.

Lemma unit_ramp_zero : unit_ramp 0 = 0.
Proof.
  unfold unit_ramp. apply ball_plateau_zero. rewrite unit_ramp_dot.
  assert (e : (0 - 1) * (0 - 1) = (1 : R)) by ring_paths. rewrite e. linarith.
Qed.

Lemma unit_ramp_nonneg (t : R) : 0 ≤ unit_ramp t.
Proof. apply ball_plateau_nonneg. linarith. Qed.

Lemma unit_ramp_le_one (t : R) : unit_ramp t ≤ 1.
Proof. apply ball_plateau_le_one. linarith. Qed.

Lemma issmoothon_unit_ramp `{ExcludedMiddle} `{Funext} {n : nat} (W : fvec (R := R) n -> HProp)
  (oW : IsOpenVec W) (i : Fin n) : IsSmoothOn W (fun z => unit_ramp (z i)).
Proof.
  refine (issmoothon_compose W oW (fun _ => Build_HProp Unit) isopenvec_full (fun z _ => z i)
            (ball_plateau (fun _ => 1) 0 1) (fun _ _ => tt) _ (ball_plateau_smooth _ 0 1 _)).
  - intro q. exact (issmoothon_coord W oW i).
  - linarith.
Qed.

Section Star.

  Context `{ExcludedMiddle} `{Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (x0 : fvec (R := R) n) (sU : IsStarShaped U x0).

  Local Notation oC := (isopenvec_cyl_over U oU).

  (** * 3. The contraction *)

  Definition star_homotopy (z : fvec (R := R) n.+1) : fvec (R := R) n
    := radial_point x0 (fun q => z (inl q)) (unit_ramp (z (inr tt))).

  Example star_homotopy_at (x : fvec (R := R) n) (t : R) (l : Fin n)
    : star_homotopy (cyl_point x t) l = x0 l + unit_ramp t * (x l - x0 l)
    := idpath.

  Lemma star_homotopy_into : MapsInto (cyl_over U) U star_homotopy.
  Proof. intros z uz. exact (snd sU _ uz _ (unit_ramp_nonneg _) (unit_ramp_le_one _)). Qed.

  Lemma star_homotopy_smooth : IsSmoothMapOn (cyl_over U) star_homotopy.
  Proof.
    intro l.
    exact (issmoothon_plus _ oC _ _ (issmoothon_const _ oC _) (issmoothon_mult _ oC _ _
             (issmoothon_unit_ramp _ oC (inr tt))
             (issmoothon_sub _ oC _ _ (issmoothon_coord _ oC (inl l)) (issmoothon_const _ oC _)))).
  Qed.

  Lemma star_end_one (x : fvec (R := R) n) : star_homotopy (cyl_point x 1) = x.
  Proof.
    apply path_forall; intro l. change (x0 l + unit_ramp 1 * (x l - x0 l) = x l).
    rewrite unit_ramp_one. ring_paths.
  Qed.

  Lemma star_end_zero (x : fvec (R := R) n) : star_homotopy (cyl_point x 0) = x0.
  Proof.
    apply path_forall; intro l. change (x0 l + unit_ramp 0 * (x l - x0 l) = x0 l).
    rewrite unit_ramp_zero. ring_paths.
  Qed.

  Lemma star_jacobian_one (y : fvec (R := R) n) (l j : Fin n)
    : rpartial (fun z => star_homotopy (cyl_point z 1) l) y j (identity_matrix n l j).
  Proof.
    assert (e : (fun z => star_homotopy (cyl_point z 1) l) = fun z => z l).
    { apply path_forall; intro z. exact (ap10 (star_end_one z) l). }
    rewrite e. change (rpartial (fun z => z l) y j (kronecker n l j)).
    rewrite (kronecker_symm n l j). exact (rpartial_coord l y j).
  Qed.

  Lemma star_jacobian_zero (y : fvec (R := R) n) (l j : Fin n)
    : rpartial (fun z => star_homotopy (cyl_point z 0) l) y j 0.
  Proof.
    assert (e : (fun z => star_homotopy (cyl_point z 0) l) = fun _ => x0 l).
    { apply path_forall; intro z. exact (ap10 (star_end_zero z) l). }
    rewrite e. exact (derivable_pt_lim_const (x0 l) 0).
  Qed.

End Star.
