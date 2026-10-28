(** Products over a finite type, in a commutative ring. A product is
    [FiniteSum]'s [fsum] taken in the multiplicative monoid, so it is
    moved along equivalences, splits off one factor over [X + Unit], and
    is multiplicative. The distributive law: a sum over the choice
    functions [m : forall x, B x] of the products [Π_x f x (m x)] is the
    product of the sums [Π_x Σ_b f x b]. Over [Fin (S n)] a choice
    function is one over [Fin n] and one more choice, so the law follows
    by induction on [n]; for a finite type it is moved along an
    enumeration by precomposition.

    Original over FiniteSum and FiniteSumTypes; the statement shapes are
    Mathlib's [Finset.prod_mul_distrib] and [Finset.prod_univ_sum].

    Contents:
    1. The product over a finite type
    2. The distributive law
    3. Examples

    Layer: Combinatorics.
    Dependencies: FiniteSum, FiniteSumTypes, FiniteSumRing, FiniteTypes,
    FiniteClosure; Hierarchy Operations, Notations, Monoid, Ring,
    FinSets; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Group Ring.
From Quince.Combinatorics Require Import FiniteTypes FiniteClosure FiniteSum
  FiniteSumTypes FiniteSumRing.
Local Open Scope hierarchy_scope.

Section FiniteProduct.

  Context {A : Type} `{IsCommutativeRing A}.

  (** * 1. The product over a finite type *)

  Definition fprod {X : Type} `{Finite X} (f : X -> A) : A
    := @fsum A mult one iscommutativemonoid_mult_iscommutativering X _ f.

  Lemma fprod_ext {X : Type} `{Finite X} (f g : X -> A) (h : forall x, f x = g x)
    : fprod f = fprod g.
  Proof. exact (@fsum_ext A mult one _ X _ f g h). Qed.

  Lemma fprod_equiv {X Y : Type} {fX : Finite X} {fY : Finite Y} (e : Y <~> X) (f : X -> A)
    : fprod (fun y => f (e y)) = fprod f.
  Proof. exact (@fsum_equiv A mult one _ X Y fX fY e f). Qed.

  Lemma fprod_unit {X : Type} {fX : Finite X} {fXU : Finite (X + Unit)} (f : X + Unit -> A)
    : fprod f = fprod (fun x => f (inl x)) * f (inr tt).
  Proof. exact (@fsum_unit A mult one _ X fX fXU f). Qed.

  Lemma fprod_one {X : Type} `{Finite X} : fprod (fun _ : X => 1) = 1.
  Proof. exact (@fsum_zero A mult one _ X _). Qed.

  Lemma fprod_mult {X : Type} `{Finite X} (f g : X -> A)
    : fprod (fun x => f x * g x) = fprod f * fprod g.
  Proof. exact (@fsum_plus A mult one _ X _ f g). Qed.

  (** * 2. The distributive law *)

  Context `{Funext}.

  Lemma fsum_fprod_fin (n : nat) (B : Fin n -> Type) {fB : forall k, Finite (B k)}
    {fF : Finite (forall k, B k)} (f : forall k, B k -> A)
    : fsum (fun m : forall k, B k => fprod (fun k => f k (m k)))
      = fprod (fun k => fsum (f k)).
  Proof.
    revert B fB fF f; induction n as [| n IH]; intros B fB fF f.
    - pose (c := Build_Contr (forall k : Fin 0, B k) (fun k => Empty_ind (fun k => B k) k)
                   (fun m => path_forall _ _ (fun k => Empty_ind (fun k => _ = m k) k))).
      refine (fsum_contr _ @ _).
      exact (@fsum_fin_zero A mult one _ _ _ @ (@fsum_fin_zero A mult one _ _ _)^).
    - pose (eu := Build_Equiv _ _ (@Unit_ind (fun u => B (inr u))) (isequiv_unit_ind _)).
      pose (e := equiv_sum_ind B oE (equiv_idmap _ *E eu)).
      refine ((fsum_equiv e _)^ @ _).
      refine (fsum_prod _ @ _).
      refine (fsum_ext _ (fun m1 => fprod (fun a => f (inl a) (m1 a)) * fsum (f (inr tt))) _ @ _).
      { intro m1. refine (fsum_ext _ (fun b => fprod (fun a => f (inl a) (m1 a)) * f (inr tt) b) _ @ _).
        - intro b. exact (fprod_unit _).
        - exact (fsum_mult_l _ _)^. }
      refine ((fsum_mult_r _ _)^ @ _).
      refine (_ @ (fprod_unit _)^).
      exact (ap (fun w => w * _) (IH (fun a => B (inl a)) _ _ (fun a => f (inl a)))).
  Qed.

  Theorem fsum_fprod {X : Type} `{Finite X} (B : X -> Type) `{forall x, Finite (B x)}
    {fF : Finite (forall x, B x)} (f : forall x, B x -> A)
    : fsum (fun m : forall x, B x => fprod (fun x => f x (m x)))
      = fprod (fun x => fsum (f x)).
  Proof.
    pose proof (merely_equiv_fin X) as en. strip_truncations.
    pose (d := equiv_inverse en).
    pose (pb := equiv_functor_forall_pb (P := B) d).
    refine ((fsum_equiv pb^-1 _)^ @ _).
    refine (fsum_ext _ (fun m' => fprod (fun k => f (d k) (m' k))) _ @ _).
    { intro m'. refine ((fprod_equiv d _)^ @ fprod_ext _ _ _).
      intro k. exact (ap (f (d k)) (apD10 (eisretr pb m') k)). }
    refine (fsum_fprod_fin _ (fun k => B (d k)) (fun k => f (d k)) @ _).
    exact (fprod_equiv d (fun x => fsum (f x))).
  Qed.

End FiniteProduct.

(** * 3. Examples *)

Example fprod_fin_two {A : Type} `{IsCommutativeRing A} (f : Fin 2 -> A)
  : fprod f = 1 * f (inl (inr tt)) * f (inr tt) := idpath.
