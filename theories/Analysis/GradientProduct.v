(** The gradient of a product and of a coordinate. A map pointwise
    equal to one with gradient [g] at [x] has gradient [g] there; the
    coordinate map [y ↦ yᵢ] has the basis vector [eᵢ] as gradient at
    every point; the gradient of [f g] is [f(x) ∇g(x) + g(x) ∇f(x)]
    (Leibniz's rule). The square [f f] has gradient [2 f(x) ∇f(x)] by
    the gradient of [φ ∘ f] for [φ(t) = t t], and the product follows
    from it by polarisation, [f g = ((f + g)² - f² - g²) / 2], with the
    sum and scalar rules of Analysis/Gradient. The gradient of a finite
    sum is the sum of the gradients.

    Original; Spivak, *Calculus on Manifolds*, chapter 2, for the
    statements.

    Contents:
    1. Pointwise equal maps and coordinates
    2. Squares and products
    3. Finite sums

    Layer: Analysis.
    Dependencies: Gradient, FrechetDerivative, Derivatives; Reals
    Axioms, Ring, Order, Inequalities; Combinatorics ListSum; Algebra
    Module, FreeModule; LinearAlgebra DotProduct;
    Hierarchy Operations, Notations, Monoid, Ring, Field, OrderedRing,
    OrderedField; HoTT Basics, Types, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field OrderedRing OrderedField.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives FrechetDerivative Gradient.

Local Open Scope hierarchy_scope.

Section GradientProduct.

  Context `{Funext}.

  (** * 1. Pointwise equal maps and coordinates *)

  Theorem grad_ext {n : nat} (f f' : fvec (R := R) n -> R) (x g : fvec n)
    (e : forall y, f y = f' y) (hf : HasGradientAt f x g)
    : HasGradientAt f' x g.
  Proof. exact (transport (fun h => HasGradientAt h x g) (path_forall _ _ e) hf). Qed.

  Theorem grad_gradient_ext {n : nat} (f : fvec (R := R) n -> R) (x g g' : fvec n)
    (e : forall i, g i = g' i) (hf : HasGradientAt f x g)
    : HasGradientAt f x g'.
  Proof. exact (transport (HasGradientAt f x) (path_forall _ _ e) hf). Qed.

  (** The coordinate map [y ↦ yᵢ] has gradient [eᵢ]. *)
  Theorem grad_coord {n : nat} (i : Fin n) (x : fvec (R := R) n)
    : HasGradientAt (fun y => y i) x (fbasis n i).
  Proof.
    refine (grad_ext (dot (fbasis n i)) _ x _ (fun y => _) (grad_dot (fbasis n i) x)).
    exact (dot_comm _ _ @ dot_fbasis_r y i).
  Qed.

  (** * 2. Squares and products *)

  Theorem grad_square {n : nat} (f : fvec (R := R) n -> R) (x g : fvec n)
    (hf : HasGradientAt f x g)
    : HasGradientAt (fun y => f y * f y) x (scalar (2 * f x) g).
  Proof.
    pose proof (derivable_pt_lim_mult (fun t => t) (fun t => t) (f x) 1 1
                  (derivable_pt_lim_id (f x)) (derivable_pt_lim_id (f x))) as hp.
    refine (grad_gradient_ext _ x _ _ (fun i => _) (grad_compose (fun t => t * t) f x g _ hf hp)).
    change ((1 * f x + f x * 1) * g i = (2 * f x) * g i). ring_paths.
  Qed.

  (** Leibniz's rule: [∇(f g)(x) = f(x) ∇g(x) + g(x) ∇f(x)]. *)
  Theorem grad_mult {n : nat} (f f' : fvec (R := R) n -> R) (x g g' : fvec n)
    (hf : HasGradientAt f x g) (hf' : HasGradientAt f' x g')
    : HasGradientAt (fun y => f y * f' y) x (scalar (f x) g' + scalar (f' x) g).
  Proof.
    pose proof (grad_square _ x _ (grad_plus f f' x g g' hf hf')) as hs.
    pose proof (grad_scal (neg 1) _ x _ (grad_square f x g hf)) as h1.
    pose proof (grad_scal (neg 1) _ x _ (grad_square f' x g' hf')) as h2.
    pose proof (grad_scal (/ 2) _ x _ (grad_plus _ _ x _ _ hs (grad_plus _ _ x _ _ h1 h2))) as h.
    refine (grad_ext _ _ x _ (fun y => _) (grad_gradient_ext _ x _ _ (fun i => _) h)).
    - field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
    - change (/ 2 * ((2 * (f x + f' x)) * (g i + g' i)
                     + (neg 1 * ((2 * f x) * g i) + neg 1 * ((2 * f' x) * g' i)))
              = f x * g' i + f' x * g i).
      field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
  Qed.

  (** * 3. Finite sums *)

  (** [∇(Σᵢ fᵢ)(x) = Σᵢ ∇fᵢ(x)], by induction on the number of terms. *)
  Theorem grad_sum_fin {n : nat} (k : nat) (f : Fin k -> fvec (R := R) n -> R) (x : fvec n)
    (g : Fin k -> fvec n) (hf : forall i, HasGradientAt (f i) x (g i))
    : HasGradientAt (fun y => sum_fin k (fun i => f i y)) x (fun j => sum_fin k (fun i => g i j)).
  Proof.
    induction k as [| k IH].
    - exact (grad_const 0 x).
    - exact (grad_plus _ _ x _ _ (IH _ _ (fun i => hf (inl i))) (hf (inr tt))).
  Qed.

End GradientProduct.
