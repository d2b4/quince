(** Derivatives along lines in [Rⁿ]. A map [f : Rⁿ → R] with gradient
    [g] at [x + t h] gives [s ↦ f (x + s h)] the derivative [g · h] at
    [t]: the directional derivative of section 1 of
    Analysis/DirectionalDerivative, moved from [0] to [t]. Derivatives
    of finite sums over [Fin n], or over any finite type, are the sums
    of the derivatives. If the
    partials [y ↦ D y j] have gradients [H y j] along the line, then
    [s ↦ D (x + s h) · h] has the derivative [hᵀ H h] there, the
    quadratic form of section 11's Semidefinite.

    Original; Spivak, *Calculus on Manifolds*, chapter 2, for the
    statements.

    Contents:
    1. The derivative along a line
    2. Finite sums
    3. The gradient along a line

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import ListSum FiniteTypes FiniteSum.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct Semidefinite.
From Quince.Analysis Require Import Derivatives FrechetDerivative DirectionalDerivative Gradient
  PartialIncrement.

Local Open Scope hierarchy_scope.

(** The point [x + t h] of the line through [x] along [h]. *)
Definition line_point {n : nat} (x h : fvec (R := R) n) (t : R) : fvec n := x + scalar t h.

Example line_point_at {n : nat} (x h : fvec (R := R) n) (t : R) (k : Fin n)
  : line_point x h t k = x k + t * h k
  := idpath.

Section LineDerivative.

  (** * 1. The derivative along a line *)

  Lemma line_point_shift `{ua : Univalence}
      `{fe : Funext} {n : nat} (x h : fvec (R := R) n) (t s : R)
    : line_point x h t + scalar s h = line_point x h (t + s).
  Proof.
    apply path_forall; intro k.
    change (x k + t * h k + s * h k = x k + (t + s) * h k). cring_paths.
  Qed.

  Theorem line_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{fe : Funext} {n : nat} (f : fvec (R := R) n -> R) (x h g : fvec n) (t : R)
    (hf : HasGradientAt f (line_point x h t) g)
    : derivable_pt_lim (fun s => f (line_point x h s)) t (dot g h).
  Proof.
    apply derivable_unshift.
    refine (derivable_pt_lim_ext _ _ 0 _ (fun s => ap f (line_point_shift x h t s))
              (deriv_directional _ _ _ hf h fin_last)).
  Qed.

  (** * 2. Finite sums *)

  Theorem derivable_pt_lim_sum_fin `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (phi : Fin n -> R -> R) (l : Fin n -> R) (t : R)
    (hp : forall j, derivable_pt_lim (phi j) t (l j))
    : derivable_pt_lim (fun s => sum_fin n (fun j => phi j s)) t (sum_fin n l).
  Proof.
    induction n as [| n IH].
    - exact (derivable_pt_lim_const 0 t).
    - exact (derivable_pt_lim_plus _ _ t _ _
               (IH (fun j => phi (inl j)) (fun j => l (inl j)) (fun j => hp (inl j)))
               (hp (inr tt))).
  Qed.

  (** Over any finite type, through an enumeration. *)
  Lemma derivable_pt_lim_fsum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{fe : Funext} {X : Type} `{Finite X} (F : X -> R -> R) (L : X -> R) (t : R)
    (h : forall x, derivable_pt_lim (F x) t (L x))
    : derivable_pt_lim (fun s => fsum (fun x => F x s)) t (fsum L).
  Proof.
    refine (Trunc_rec (fun e => _) (merely_equiv_fin X)).
    rewrite (fsum_enum _ e L).
    refine (derivable_pt_lim_ext _ _ _ _ (fun s => (fsum_enum _ e (fun x => F x s))^) _).
    exact (derivable_pt_lim_sum_fin _ _ _ t (fun j => h _)).
  Qed.


  (** * 3. The gradient along a line *)

  Theorem line_deriv_grad `{lem : ExcludedMiddle} `{ua : Univalence}
      `{fe : Funext} {n : nat} (D : fvec (R := R) n -> fvec n) (H : fvec n -> matrix n n)
    (x h : fvec n) (t : R)
    (hH : forall j, HasGradientAt (fun y => D y j) (line_point x h t) (H (line_point x h t) j))
    : derivable_pt_lim (fun s => dot (D (line_point x h s)) h) t
        (quad_form (H (line_point x h t)) h).
  Proof.
    pose proof (derivable_pt_lim_sum_fin n (fun j s => h j * D (line_point x h s) j)
                  (fun j => h j * dot (H (line_point x h t) j) h) t
                  (fun j => derivable_pt_lim_scal (h j) _ t _
                              (line_deriv (fun y => D y j) x h _ t (hH j)))) as d.
    refine (derivable_pt_lim_ext _ _ t _ (fun s => _) d).
    apply sum_fin_ext; intro j. exact (Rmult_comm _ _).
  Qed.

End LineDerivative.
