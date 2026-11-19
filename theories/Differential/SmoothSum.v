(** Finite sums and products of smooth functions, and the partials of a
    smooth function. On an open set of [fvec n], the smooth functions are
    closed under [sum_fin] ([issmoothon_sum_fin]), [prod_fin]
    ([issmoothon_prod_fin]) and [fsum] ([issmoothon_fsum]), and a family of
    partials of a smooth function is smooth ([issmoothon_partial]). These
    are the facts that show the coefficients of a form and of a Jacobian
    smooth.

    Original, over [Differential/SmoothOn] and [CkOn].

    Contents:
    1. Finite sums and products
    2. Partials

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import FreeModule.
From Quince.Combinatorics Require Import ListSum FiniteType FiniteSum.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Analysis Require Import OpenVec PartialIncrement.
From Quince.Differential Require Import CkOn SmoothOn.

Local Open Scope hierarchy_scope.

Section SmoothSum.

  (** * 1. Finite sums and products *)

  Lemma issmoothon_sum_fin `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      {k : nat} (f : Fin k -> fvec (R := R) n -> R)
    (hf : forall a, IsSmoothOn U (f a)) : IsSmoothOn U (fun y => sum_fin k (fun a => f a y)).
  Proof.
    induction k as [| k IH].
    - exact (issmoothon_const U oU 0).
    - exact (issmoothon_plus U oU _ _ (IH (fun a => f (inl a)) (fun a => hf (inl a))) (hf (inr tt))).
  Qed.

  Lemma issmoothon_prod_fin `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      {k : nat} (f : Fin k -> fvec (R := R) n -> R)
    (hf : forall a, IsSmoothOn U (f a)) : IsSmoothOn U (fun y => prod_fin k (fun a => f a y)).
  Proof.
    induction k as [| k IH].
    - exact (issmoothon_const U oU 1).
    - exact (issmoothon_mult U oU _ _ (IH (fun a => f (inl a)) (fun a => hf (inl a))) (hf (inr tt))).
  Qed.

  Lemma issmoothon_fsum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      {X : Type} `{Finite X} `{!IsCommutativeMonoid (A := R) plus zero}
    (f : X -> fvec (R := R) n -> R) (hf : forall a, IsSmoothOn U (f a))
    : IsSmoothOn U (fun y => fsum (fun a => f a y)).
  Proof.
    pose proof (merely_equiv_fin X) as en. strip_truncations.
    assert (e : (fun y => fsum (fun a => f a y)) = fun y => sum_fin (fcard X) (fun b => f (en^-1 b) y)).
    { apply path_forall; intro y. exact (fsum_enum _ en _). }
    rewrite e. exact (issmoothon_sum_fin U oU _ (fun b => hf (en^-1 b))).
  Qed.

  (** * 2. Partials *)

  (** Smooth functions are closed under [∂ⱼ]: [partials_isckon] at each [K]. *)
  Theorem issmoothon_partial `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (f : fvec (R := R) n -> R) (hf : IsSmoothOn U f)
    (D : Fin n -> fvec (R := R) n -> R)
    (hD : forall y, U y -> forall j, rpartial f y j (D j y)) (j : Fin n)
    : IsSmoothOn U (D j).
  Proof.
    exact (issmoothon_of_isckon U oU _ (fun K => partials_isckon U oU K f
             (issmoothon_isckon U f hf K.+1) D hD j)).
  Qed.

End SmoothSum.
