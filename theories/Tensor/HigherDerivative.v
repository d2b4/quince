(** Higher derivatives as symmetric multilinear forms. For iterated
    partials [P] of a map [f : Rⁿ → R] (Tensor/IteratedPartials), the
    derivative of order [k] at [y] is the [k]-linear form of the array
    of partials of order [k] (Tensor/ArrayForm): on [v₁, ..., vₖ] it is
    [Σ ∂_{i₁} ⋯ ∂_{iₖ} f(y) vₖ(i₁) ⋯ v₁(iₖ)]. It is multilinear; at basis
    vectors it is the partial they name; with continuous partials of
    order at most [K] it is unchanged by exchanging two adjacent vectors
    when [k ≤ K], by the symmetry of the partials. Of order one, where
    [f] has a gradient, it is the directional derivative [g · v].

    Original; Spivak, *Calculus on Manifolds*, chapter 2, for the
    statements. Over all of [Rⁿ], as Tensor/IteratedPartials.

    Contents:
    1. The derivative form of order [k]
    2. Values at basis vectors and order one
    3. Symmetry

    Layer: Tensor.
    Dependencies: ArrayForm, IteratedPartials, Multilinear,
    MultilinearExpand, TensorArray, Shape; Analysis Gradient,
    DirectionalDerivative, PartialIncrement, FrechetDerivative,
    Derivatives; LinearAlgebra DotProduct; Algebra Module, FreeModule;
    Combinatorics ListSum; Reals Axioms, Ring; Hierarchy Operations,
    Notations, Orders, Monoid, Ring, Field, OrderedRing, OrderedField;
    HoTT Basics, Types, ExcludedMiddle, Spaces.Nat.Core,
    Spaces.List.Core, Spaces.List.Theory, Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core Spaces.List.Core
  Spaces.List.Theory Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField.
From Quince.Reals Require Import Axioms Ring.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives FrechetDerivative DirectionalDerivative
  PartialIncrement Gradient.
From Quince.Tensor Require Import Shape TensorArray Multilinear MultilinearExpand ArrayForm
  IteratedPartials.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The derivative form of order [k] *)

Definition derivative_form {n : nat} (P : list (Fin n) -> fvec (R := R) n -> R) (k : nat)
  (y : fvec n) : (Fin k -> fvec n) -> R
  := array_form k (partials_array P k y).

Example derivative_form_one {n : nat} (P : list (Fin n) -> fvec (R := R) n -> R) (y v : fvec n)
  : derivative_form P 1%nat y (fun _ => v) = sum_fin n (fun i => v i * P (i :: nil) y)
  := idpath.

Section DerivativeForm.

  Context `{Funext}.

  Global Instance ismultilinear_derivative_form {n : nat}
    (P : list (Fin n) -> fvec (R := R) n -> R) (k : nat) (y : fvec n)
    : IsMultilinear (R := R) (M := fun _ => fvec (R := R) n) (derivative_form P k y)
    := ismultilinear_array_form k (partials_array P k y).

  (** * 2. Values at basis vectors and order one *)

  Theorem derivative_form_basis {n : nat} (P : list (Fin n) -> fvec (R := R) n -> R) (k : nat)
    (y : fvec n) (a : idx (shape_repeat k n))
    : derivative_form P k y (idx_basis k a) = P (word_of_idx k a) y.
  Proof. exact (array_form_basis k (partials_array P k y) a). Qed.

  (** Of order one, the form is the directional derivative [g · v]. *)
  Theorem derivative_form_gradient {n : nat} (K : nat) (f : fvec (R := R) n -> R)
    (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartials K f P)
    (hK : (0 < K)%nat) (y g : fvec n) (hg : HasGradientAt f y g) (v : fvec n)
    : derivative_form P 1%nat y (fun _ => v) = dot g v.
  Proof.
    assert (e : P nil = f) by exact (path_forall _ _ (fst hP)).
    assert (eg : forall i, P (i :: nil) y = g i).
    { intro i. pose proof (snd hP nil hK y i) as p1. rewrite e in p1.
      exact (uniqueness_limite _ 0 _ _ p1 (grad_partial f y g hg i)). }
    refine (_ @ dot_comm v g). apply sum_fin_ext; intro i. exact (ap (mult (v i)) (eg i)).
  Qed.

End DerivativeForm.

(** * 3. Symmetry *)

Section Symmetry.

  Context `{em : ExcludedMiddle} `{fe : Funext}.

  (** With continuous partials of order at most [K], the derivative
      form of order [p + 2 + k ≤ K] is unchanged by exchanging the
      vectors paired with its indices [p] and [p + 1]. *)
  Theorem derivative_form_symmetric {n : nat} (K : nat) (f : fvec (R := R) n -> R)
    (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartials K f P)
    (hc : PartialsContinuous K P) (p k : nat) (hl : (p + S (S k) <= K)%nat) (y : fvec n)
    (v : Fin (p + S (S k)) -> fvec (R := R) n)
    : derivative_form P (p + S (S k)) y (swap_at p v) = derivative_form P (p + S (S k)) y v.
  Proof.
    refine (array_form_swap_at p k (fun w => P w y) _ v).
    intros u i j w hu hw. refine (partials_swap K f P hP hc u i j w _ y).
    refine (transport (fun l => (l <= K)%nat) (length_app _ _ @ _)^ hl).
    exact (ap011 (fun l l' => (l + S (S l'))%nat) hu hw).
  Qed.

End Symmetry.
