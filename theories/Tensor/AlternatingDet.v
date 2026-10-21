(** An alternating multilinear map of [n] vectors of [Rⁿ] is the
    determinant times its value at the standard basis:
    [f v = det v · f e]. Expanding [f v] in the basis, a term whose index
    map is not injective has two equal basis vectors and vanishes, and a
    permutation [s] contributes [Π_i v i (s i)] times
    [f (e ∘ s) = sign s · f e]; what is left is the Leibniz formula. So
    the determinant is the only alternating multilinear map with value
    [1] at the identity, and two alternating multilinear maps that agree
    at the basis agree.

    Original, over [Tensor/MultilinearExpand], [Tensor/Alternating] and
    [LinearAlgebra/FunSum]; Mathlib [AlternatingMap.eq_smul_basis_det]
    and [Basis.det_unique] read for the statement shapes.

    Contents:
    1. The determinant times the value at the basis
    2. Uniqueness
    3. Examples

    Layer: Tensor.
    Dependencies: MultilinearExpand, Alternating, Multilinear;
    LinearAlgebra Determinant, FunSum, PermSum; Algebra FreeModule,
    Module; Combinatorics FinInjective, FiniteSum; Hierarchy Operations,
    Notations, Monoid, Ring; HoTT Basics, Types, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import FiniteSum FinInjective.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import PermSum FunSum Determinant.
From Quince.Tensor Require Import Multilinear Alternating MultilinearExpand.

Local Open Scope hierarchy_scope.

Section AlternatingDet.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N} {n : nat}.

  #[local] Instance iscommutativemonoid_plus_altdet : IsCommutativeMonoid (A := N) plus zero
    := iscommutativemonoid_isabgroup.

  Local Notation V := (fvec (R := R) n).
  Local Notation e := (fun i : Fin n => fbasis n i).

  (** * 1. The determinant times the value at the basis *)

  Theorem alternating_det (f : (Fin n -> V) -> N) `{!IsMultilinear (R := R) (M := fun _ => V) f}
    `{!IsAlternating f} (v : Fin n -> V)
    : f v = scalar (det v) (f e).
  Proof.
    rewrite (multilinear_expand f v), fsum_injective.
    - unfold det. rewrite fsum_scalar. apply fsum_ext. intro s.
      rewrite (alternating_perm f s e), <- scalar_mult. unfold leibniz_term.
      rewrite cring_mult_comm. reflexivity.
    - intros g ni. destruct (fin_injective_dec g) as [inj | [x [y [p q]]]]; [elim (ni inj) |].
      rewrite (alternating_eq f (fun i => fbasis n (g i)) x y q (ap (fbasis n) p)).
      exact (scalar_zero_r _).
  Qed.

  (** * 2. Uniqueness *)

  Corollary alternating_ext (f g : (Fin n -> V) -> N)
    `{!IsMultilinear (R := R) (M := fun _ => V) f} `{!IsAlternating f}
    `{!IsMultilinear (R := R) (M := fun _ => V) g} `{!IsAlternating g}
    (h : f e = g e) (v : Fin n -> V)
    : f v = g v.
  Proof. rewrite (alternating_det f v), (alternating_det g v), h. reflexivity. Qed.

End AlternatingDet.

(** The determinant is the only alternating multilinear map of the rows
    with value [1] at the identity. *)
Corollary det_unique `{Funext} {R : Type} `{IsCommutativeRing R} {n : nat}
  (g : (Fin n -> fvec (R := R) n) -> R) `{!IsMultilinear (R := R) (M := fun _ => fvec n) g}
  `{!IsAlternating g} (h : g (fun i => fbasis n i) = 1) (v : Fin n -> fvec n)
  : g v = det v.
Proof. rewrite (alternating_det g v), h. exact (monoid_unit_r (op := mult) _). Qed.

(** * 3. Examples *)

Section Examples.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N} {n : nat}.

  (** An alternating map vanishing at the basis vanishes everywhere. *)
  Example alternating_zero_at_basis (f : (Fin n -> fvec (R := R) n) -> N)
    `{!IsMultilinear (R := R) (M := fun _ => fvec n) f} `{!IsAlternating f}
    (h : f (fun i => fbasis n i) = 0) (v : Fin n -> fvec n)
    : f v = 0.
  Proof. rewrite (alternating_det f v), h. exact (scalar_zero_r _). Qed.

End Examples.
