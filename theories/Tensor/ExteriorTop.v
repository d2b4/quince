(** The [n]-th exterior power, and the top exterior power of [Rⁿ]: it is
    free of rank one on [ι e₀ ⋯ ι eₙ₋₁], and a linear map [f] of [Rⁿ]
    acts on it by multiplication by [det f].

    [Λⁿ(M)] is the span in [Λ(M)] of the products of [n] letters
    ([Tensor/ExteriorPower]). For [M = Rⁿ] every such product is [det v] times the basis product
    ([Tensor/ExteriorWedge]), so the basis product spans; and the lift
    of [det] ([Tensor/ExteriorLift]) takes it to [1], so it is free. The
    algebra map [Λ(f)] of a linear map [f] takes the basis product to [det (f e)] times itself: the determinant is the map
    induced on the top power, and is multiplicative because [Λ] is a
    functor.

    Original, over [Tensor/ExteriorLift], [Tensor/ExteriorPower] and
    [Tensor/ExteriorWedge]; Mathlib [exteriorPower] read for the
    statement shape.

    Contents:
    1. The top power of Rⁿ, free of rank one
    2. The determinant as the induced map
    3. Examples

    Layer: Tensor.
    Dependencies: ExteriorLift, ExteriorPower, ExteriorWedge,
    ExteriorAlgebra, AlternatingDet, Alternating, Multilinear,
    FreeModuleOn, FreeModuleOnRec; LinearAlgebra Determinant; Algebra
    Matrix, FreeModule, Submodule, KernelImage, AlgebraOver, RingHom,
    Module, ModuleHom; Hierarchy Operations, Notations, Monoid, Ring;
    HoTT Basics, Types, Truncations, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import Module ModuleHom RingHom KernelImage Submodule FreeModule Matrix
  AlgebraOver.
From Quince.LinearAlgebra Require Import Determinant.
From Quince.Tensor Require Import FreeModuleOn FreeModuleOnRec Multilinear Alternating AlternatingDet
  ExteriorAlgebra ExteriorWedge ExteriorLift ExteriorPower.

Local Open Scope hierarchy_scope.

(** * 1. The top power of Rⁿ, free of rank one *)

Section Top.

  Context `{Funext} {R : Type} `{IsCommutativeRing R} (n : nat).

  Local Notation V := (fvec (R := R) n).
  Local Notation E := (ealg_carrier (R := R) V).

  #[local] Instance ismodulehom_scalar_at (m : E) : IsModuleHom (R := R) (fun r : R => scalar r m).
  Proof.
    constructor.
    - intros r s. exact (scalar_plus_l r s m).
    - intros s r. exact (scalar_mult s r m).
  Qed.

  (** [ι e₀ ⋯ ι eₙ₋₁]. *)
  Definition ealg_top_basis : E := ealg_wedge n (fun i => fbasis n i).

  (** The coordinate on [Λⁿ(Rⁿ)]: the lift of the determinant. *)
  Definition ealg_top_coord : E -> R := ealg_lift n det.

  Global Instance ismodulehom_ealg_top_coord : IsModuleHom (R := R) ealg_top_coord
    := ismodulehom_ealg_lift n det.

  Lemma det_fbasis : det (fun i => fbasis (R := R) n i) = 1.
  Proof. exact (det_transpose (identity_matrix n) @ det_identity n). Qed.

  Theorem ealg_top_coord_wedge (v : Fin n -> V) : ealg_top_coord (ealg_wedge n v) = det v.
  Proof. exact (ealg_lift_wedge n det v). Qed.

  Theorem ealg_top_coord_basis : ealg_top_coord ealg_top_basis = 1.
  Proof. exact (ealg_top_coord_wedge _ @ det_fbasis). Qed.

  Theorem ealg_top_coord_scalar (r : R) : ealg_top_coord (scalar r ealg_top_basis) = r.
  Proof.
    rewrite (modulehom_scalar ealg_top_coord), ealg_top_coord_basis. exact (monoid_unit_r r).
  Qed.

  (** The basis product spans [Λⁿ(Rⁿ)]. *)
  Theorem ealg_top_power_eq (x : E) (hx : ealg_power n x)
    : x = scalar (ealg_top_coord x) ealg_top_basis.
  Proof.
    unfold ealg_power, image in hx. strip_truncations. destruct hx as [c p]. destruct p.
    pose proof (ismodulehom_compose (ealg_power_map n) ealg_top_coord).
    pose proof (ismodulehom_compose (fun c => ealg_top_coord (ealg_power_map n c))
                  (fun r : R => scalar r ealg_top_basis)).
    refine (fm_hom_ext (Fin n -> V) (ealg_power_map n)
              (fun c => scalar (ealg_top_coord (ealg_power_map n c)) ealg_top_basis) _ c).
    intro v. unfold ealg_power_map. rewrite fm_rec_gen, ealg_top_coord_wedge.
    exact (ealg_wedge_det v).
  Qed.

  (** And it is free: its multiples determine their coefficients. *)
  Theorem ealg_top_basis_free (r s : R) (h : scalar r ealg_top_basis = scalar s ealg_top_basis)
    : r = s.
  Proof. exact ((ealg_top_coord_scalar r)^ @ ap ealg_top_coord h @ ealg_top_coord_scalar s). Qed.

  Definition ealg_top_of (r : R) : submodule_carrier (ealg_power (M := V) n)
    := (scalar r ealg_top_basis;
        submodule_scalar (ealg_power n) r _ (ealg_power_wedge n (fun i => fbasis n i))).

  (** [Λⁿ(Rⁿ) ≅ R]. *)
  Definition ealg_top_equiv : R <~> submodule_carrier (ealg_power (M := V) n).
  Proof.
    refine (equiv_adjointify ealg_top_of (fun x => ealg_top_coord x.1) _ _).
    - intro x. apply path_sigma_hprop. exact (ealg_top_power_eq x.1 x.2)^.
    - exact ealg_top_coord_scalar.
  Defined. (* data: its value is computed with *)

  Global Instance ismodulehom_ealg_top_equiv : IsModuleHom (R := R) ealg_top_equiv.
  Proof.
    constructor.
    - intros r s. apply path_sigma_hprop. exact (scalar_plus_l r s ealg_top_basis).
    - intros r s. apply path_sigma_hprop. exact (scalar_mult r s ealg_top_basis).
  Qed.

  (** * 2. The determinant as the induced map *)

  Theorem ealg_map_top (f : V -> V) `{!IsModuleHom (R := R) f}
    : ealg_map f ealg_top_basis = scalar (det (fun i => f (fbasis n i))) ealg_top_basis.
  Proof. unfold ealg_top_basis. rewrite ealg_map_wedge. exact (ealg_wedge_det _). Qed.

  Theorem ealg_top_coord_map (f : V -> V) `{!IsModuleHom (R := R) f} (x : E) (hx : ealg_power n x)
    : ealg_top_coord (ealg_map f x) = det (fun i => f (fbasis n i)) * ealg_top_coord x.
  Proof.
    refine (ap (fun y => ealg_top_coord (ealg_map f y)) (ealg_top_power_eq x hx) @ _).
    rewrite (modulehom_scalar (ealg_map f)), ealg_map_top, <- scalar_mult, ealg_top_coord_scalar.
    exact (cring_mult_comm _ _).
  Qed.

End Top.

(** * 3. Examples *)

Section Examples.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Example ealg_top_basis_one : ealg_top_basis (R := R) 1 = 1 * ealg_iota _ (fbasis 1 (inr tt))
    := idpath.

  Example ealg_top_of_coord (n : nat) (r : R) : ealg_top_coord n (ealg_top_of n r).1 = r
    := ealg_top_coord_scalar n r.

  (** The determinant is multiplicative, since [Λ] is a functor. *)
  Example det_compose_by_top {n : nat} (f g : fvec (R := R) n -> fvec (R := R) n)
    `{!IsModuleHom (R := R) f} `{!IsModuleHom (R := R) g}
    : det (fun i => f (g (fbasis (R := R) n i)))
      = det (fun i => f (fbasis n i)) * det (fun i => g (fbasis n i)).
  Proof.
    pose (w := ealg_top_basis (R := R) n).
    pose proof (ealg_top_coord_map n (fun u => f (g u)) w (ealg_power_wedge n _)) as p.
    rewrite ealg_map_compose,
      (ealg_top_coord_map n f _ (ealg_map_power g n w (ealg_power_wedge n _))),
      (ealg_top_coord_map n g _ (ealg_power_wedge n _)) in p.
    unfold w in p. rewrite !ealg_top_coord_basis in p.
    exact ((monoid_unit_r (op := mult) _)^ @ p^ @ ap (mult _) (monoid_unit_r (op := mult) _)).
  Qed.

End Examples.
