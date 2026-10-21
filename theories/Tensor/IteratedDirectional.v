(** The derivative form as the iterated directional derivative. For
    iterated partials [P] of [f : Rⁿ → R] to order [K] with continuous
    partials (Tensor/IteratedPartials), each partial [P w] of order
    below [K] has the vector of its next partials as its gradient
    (Analysis/ContinuousPartials), so its directional derivative along
    [v] is [Σ vᵢ ∂ᵢ P w]. The derivative form of order [k]
    (Tensor/HigherDerivative) is a combination of the partials of order
    [k] with coefficients fixed by the vectors, and the form is linear
    in its array (Tensor/ArrayForm), so for [k < K] the directional
    derivative of [y ↦ D^k f(y)(v₁, ..., vₖ)] along [v] is
    [D^{k+1} f(y)(v₁, ..., vₖ, v)]: the form of order [k] is [f]
    differentiated along [v₁], then [v₂], up to [vₖ]. Along a line,
    with every vector [v], the derivative of
    [t ↦ D^k f(y + t v)(v, ..., v)] is the form of order [k + 1], so
    the [k]-th derivative of [t ↦ f(y + t v)] is [D^k f(y + t v)(v, ..., v)].

    Original; Spivak, *Calculus on Manifolds*, chapter 2, for the
    statements. Over all of [Rⁿ], as Tensor/IteratedPartials.

    Contents:
    1. Combinations of arrays under a derivative
    2. Directional derivatives of the partials
    3. The form of order [k + 1] as a directional derivative
    4. Along a line

    Layer: Tensor.
    Dependencies: HigherDerivative, ArrayForm, IteratedPartials,
    TensorArray, Shape; Analysis ContinuousPartials, LineDerivative,
    DirectionalDerivative, Gradient, PartialIncrement,
    FrechetDerivative, Derivatives; LinearAlgebra DotProduct; Algebra
    Module, FreeModule; Combinatorics ListSum; Reals Axioms, Ring, Inequalities;
    Hierarchy Operations, Notations, Orders, Monoid, Ring, Field,
    OrderedRing, OrderedField; HoTT Basics, Types, ExcludedMiddle,
    Spaces.Nat.Core, Spaces.List.Core, Spaces.List.Theory,
    Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core Spaces.List.Core
  Spaces.List.Theory Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField.
From Quince.Reals Require Import Axioms Ring Inequalities.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives FrechetDerivative DirectionalDerivative
  PartialIncrement Gradient LineDerivative ContinuousPartials.
From Quince.Tensor Require Import Shape TensorArray ArrayForm IteratedPartials HigherDerivative.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** The vectors [v, ..., v], [k] times. *)
Definition repeat_vec {n : nat} (k : nat) (v : fvec (R := R) n) : Fin k -> fvec n := fun _ => v.

Example repeat_vec_at {n : nat} (k : nat) (v : fvec (R := R) n) (l : Fin k)
  : repeat_vec k v l = v
  := idpath.

Section IteratedDirectional.

  Context `{em : ExcludedMiddle} `{fe : Funext}.

  (** * 1. Combinations of arrays under a derivative *)

  (** When every entry of a family of arrays has a derivative, the
      form of the arrays has the form of the derivatives. *)
  Theorem derivable_array_form {n : nat} (k : nat)
    (A : R -> tensor_array (R := R) (shape_repeat k n)) (B : tensor_array (shape_repeat k n))
    (t : R) (hA : forall a, derivable_pt_lim (fun s => A s a) t (B a)) (v : Fin k -> fvec n)
    : derivable_pt_lim (fun s => array_form k (A s) v) t (array_form k B v).
  Proof.
    revert A B hA v; induction k as [| k IH]; intros A B hA v.
    - exact (hA tt).
    - refine (derivable_pt_lim_sum_fin n _ _ t (fun i => _)).
      refine (derivable_pt_lim_scal (v (inr tt) i) _ t _ _).
      exact (IH (fun s a => A s (i, a)) (fun a => B (i, a)) (fun a => hA (i, a)) _).
  Qed.

  (** * 2. Directional derivatives of the partials *)

  (** A partial of order below [K] has, along [v], the directional
      derivative [Σ vᵢ ∂ᵢ P w]. *)
  Theorem partials_directional {n : nat} (K : nat) (f : fvec (R := R) n -> R)
    (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartials K f P)
    (hc : PartialsContinuous K P) (w : list (Fin n)) (hw : (length w < K)%nat) (y v : fvec n)
    : derivable_pt_lim (fun t => P w (y + scalar t v)) 0 (dot (fun i => P (i :: w) y) v).
  Proof.
    pose proof (continuous_partials_gradient (P w) y (fun z i => P (i :: w) z) 1 Rlt_0_1
                  (fun h _ j => snd hP w hw (y + h) j) (hc w hw y)) as hg.
    exact (deriv_directional _ y _ hg v fin_last).
  Qed.

  (** * 3. The form of order [k + 1] as a directional derivative *)

  (** For [k < K], the derivative form of order [k] on [v₁, ..., vₖ]
      has, along [v], the derivative form of order [k + 1] on
      [v₁, ..., vₖ, v]. *)
  Theorem derivative_form_directional {n : nat} (K : nat) (f : fvec (R := R) n -> R)
    (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartials K f P)
    (hc : PartialsContinuous K P) (k : nat) (hk : (k < K)%nat) (y : fvec n)
    (v : Fin (S k) -> fvec n)
    : derivable_pt_lim (fun t => derivative_form P k (y + scalar t (v (inr tt))) (fun l => v (inl l)))
        0 (derivative_form P (S k) y v).
  Proof.
    refine (transport (derivable_pt_lim _ 0) _
              (derivable_array_form k (fun t => partials_array P k (y + scalar t (v (inr tt))))
                 _ 0 (fun a => partials_directional K f P hP hc (word_of_idx k a)
                                 (transport (fun l => (l < K)%nat) (length_word_of_idx k a)^ hk)
                                 y (v (inr tt)))
                 (fun l => v (inl l)))).
    refine (ap (fun A => array_form k A _) (path_forall _ _ (fun a => dot_comm _ _)) @ _).
    exact (array_form_combination k (v (inr tt)) (fun i a => P (i :: word_of_idx k a) y) _).
  Qed.

  (** Of order zero: [f] has, along [v], the derivative form of order
      one. *)
  Corollary derivative_form_one_directional {n : nat} (K : nat) (f : fvec (R := R) n -> R)
    (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartials K f P)
    (hc : PartialsContinuous K P) (hK : (0 < K)%nat) (y v : fvec n)
    : derivable_pt_lim (fun t => f (y + scalar t v)) 0 (derivative_form P 1%nat y (repeat_vec 1 v)).
  Proof.
    refine (derivable_pt_lim_ext _ _ 0 _ (fun t => fst hP _)
              (derivative_form_directional K f P hP hc 0 hK y (repeat_vec 1 v))).
  Qed.

  (** * 4. Along a line *)

  (** For [k < K], the derivative of [t ↦ D^k f(y + t v)(v, ..., v)] at
      [t] is [D^{k+1} f(y + t v)(v, ..., v)]. *)
  Theorem derivative_form_line {n : nat} (K : nat) (f : fvec (R := R) n -> R)
    (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartials K f P)
    (hc : PartialsContinuous K P) (k : nat) (hk : (k < K)%nat) (y v : fvec n) (t : R)
    : derivable_pt_lim (fun s => derivative_form P k (line_point y v s) (repeat_vec k v)) t
        (derivative_form P (S k) (line_point y v t) (repeat_vec (S k) v)).
  Proof.
    apply derivable_unshift.
    exact (derivable_pt_lim_ext _ _ 0 _
             (fun s => ap (fun z => derivative_form P k z (repeat_vec k v)) (line_point_shift y v t s))
             (derivative_form_directional K f P hP hc k hk (line_point y v t) (repeat_vec (S k) v))).
  Qed.

End IteratedDirectional.
