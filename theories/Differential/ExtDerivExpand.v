(** The exterior derivative on a family of vectors. For a [k]-form [w]
    on [R]ⁿ whose partials [D j] are [k]-forms on [U], and [x] in [U],
    [d w (x) (v₀, …, v_k) = Σᵢ (-1)^i Σⱼ (vᵢ)ⱼ D j x (v without i)]
    ([ext_deriv_expand]), by Tensor/WedgeOne's expansion of the wedge
    [dxⱼ ∧ D j] along the place [dxⱼ] reads. On the standard basis of
    [R^(k+1)], [d w (x) (e₀, …, e_k) = Σᵢ (-1)^i D i x (e without i)]
    ([ext_deriv_basis]): the [i]-th term is [∂ᵢ] of the coefficient of
    the form on the face [tᵢ = const], the integrand of the box case of
    Stokes's theorem.

    Original. Sjamaar, *Manifolds and Differential Forms*, revised
    edition (2017), proof of Theorem 5.11, p. 70 (read on the rendered
    page): for [c*(α) = Σᵢ gᵢ dt₁ ⋯ d̂tᵢ ⋯ dt_k],
    [d (gᵢ dt₁ ⋯ d̂tᵢ ⋯ dt_k) = (-1)^(i+1) ∂gᵢ/∂tᵢ dt₁ ⋯ dt_k], with
    places counted from [1]; here they count from [0].

    Contents:
    1. [d] on a family of vectors

    Layer: Differential.
    Dependencies: ExtDeriv, Forms; Tensor WedgeOne, Wedge, Alternating,
    Multilinear; Algebra FreeModule, Module; Combinatorics ListSum,
    FiniteTypes, FiniteSum, FiniteSumRing; Reals Axioms, Ring, Pow;
    Hierarchy FinSets, Operations, Notations, Monoid, Ring; HoTT Basics,
    Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring.
From Quince.Reals Require Import Axioms Ring Pow.
From Quince.Combinatorics Require Import ListSum FiniteTypes FiniteSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Tensor Require Import Multilinear Alternating Wedge WedgeOne.
From Quince.Differential Require Import Forms ExtDeriv.

Local Open Scope hierarchy_scope.

(** * 1. [d] on a family of vectors *)

Section Expand.

  Context `{Funext}.

  Theorem ext_deriv_expand {n k : nat} (U : fvec (R := R) n -> HProp) (D : Fin n -> form n k)
    (hD : forall j, IsFormOn U (D j)) (x : fvec (R := R) n) (ux : U x)
    (v : Fin k.+1 -> fvec (R := R) n)
    : ext_deriv D x v
      = sum_fin k.+1 (fun i => pow (- 1) (fin_to_nat i)
          * sum_fin n (fun j => v i j * D j x (fun l => v (fskip k i l)))).
  Proof.
    unfold ext_deriv, wedge.
    transitivity (sum_fin n (fun j => sum_fin k.+1 (fun i => pow (- 1) (fin_to_nat i)
                    * (v i j * D j x (fun l => v (fskip k i l)))))).
    { apply sum_fin_ext. intro j. destruct (hD j x ux) as [mj aj].
      exact (wedge_alt_one (D j x) (dx j x) v). }
    rewrite sum_fin_swap. apply sum_fin_ext. intro i. rewrite sum_fin_mult_l. reflexivity.
  Qed.

  (** On the standard basis only the partial along the skipped place
      survives. *)
  Corollary ext_deriv_basis {k : nat} (U : fvec (R := R) k.+1 -> HProp)
    (D : Fin k.+1 -> form k.+1 k) (hD : forall j, IsFormOn U (D j))
    (x : fvec (R := R) k.+1) (ux : U x)
    : ext_deriv D x (fun i => fbasis k.+1 i)
      = sum_fin k.+1 (fun i => pow (- 1) (fin_to_nat i)
          * D i x (fun l => fbasis k.+1 (fskip k i l))).
  Proof.
    rewrite (ext_deriv_expand U D hD x ux). apply sum_fin_ext. intro i. apply ap.
    unfold fbasis.
    refine (_ @ sum_kronecker k.+1
                  (fun j => D j x (fun (l : Fin k) (i0 : Fin k.+1) => kronecker k.+1 i0 (fskip k i l)))
                  i).
    apply sum_fin_ext. intro j. rewrite cring_mult_comm. apply ap.
    destruct (dec_paths i j) as [p | q].
    - destruct p. reflexivity.
    - rewrite (kronecker_neq _ j i (fun p => q p^)), (kronecker_neq _ i j q). reflexivity.
  Qed.

End Expand.
