(** A product of sums expanded, and sums over the maps of [Fin n].
    A product over [Fin n] of sums over [Y] is the sum, over the maps
    [f : Fin n -> Y], of the products [Π_i g_i (f i)]: peel the last
    factor and split a map on [Fin (S n)] into its restriction and its
    last value, then use Combinatorics' sums over products and along
    equivalences. A family on the maps [Fin n -> Fin n] that vanishes
    off the injective ones sums to its sum over the permutations, since
    an injective map of [Fin n] is a permutation.

    Original over section 4's FiniteSumTypes and FinInjective; the
    statement shape is Mathlib's [Finset.prod_univ_sum]. The sums over
    sums and products that were section 1 here moved to
    Combinatorics FiniteSumTypes on 2026-10-20.

    Contents:
    1. A product of sums
    2. Maps vanishing off the injective ones

    Layer: LinearAlgebra.
    Dependencies: PermSum; Algebra PairSums, Matrix; Combinatorics
    ListSum, FiniteSum, FiniteSumTypes, FiniteSumRing, FinInjective;
    Hierarchy Operations, Notations,
    Monoid, Ring; HoTT Basics, Types, Truncations, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumTypes FiniteSumRing FinInjective.
From Quince.Algebra Require Import PairSums Matrix.
From Quince.LinearAlgebra Require Import PermSum.

Local Open Scope hierarchy_scope.

Section FunSum.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  #[local] Instance iscommutativemonoid_plus_funsum : IsCommutativeMonoid (A := R) plus zero
    := iscommutativemonoid_isabgroup.

  (** * 1. A product of sums *)

  Definition equiv_fun_succ (n : nat) (Y : Type) : (Fin n -> Y) * Y <~> (Fin (S n) -> Y).
  Proof.
    snapply equiv_adjointify.
    - intros [g y] [i | _]; [exact (g i) | exact y].
    - intro f. exact (fun i => f (inl i), f (inr tt)).
    - intro f. apply path_forall. intros [i | []]; reflexivity.
    - intros [g y]. reflexivity.
  Defined. (* data: its value is computed with *)

  Theorem prod_fsum {n : nat} {Y : Type} {fY : Finite Y} {fF : Finite (Fin n -> Y)}
    (g : Fin n -> Y -> R)
    : prod_fin n (fun i => fsum (g i)) = fsum (fun f : Fin n -> Y => prod_fin n (fun i => g i (f i))).
  Proof.
    revert fF g; induction n as [| n IH]; intros fF g.
    - pose (c := Build_Contr (Fin 0 -> Y) (fun x : Fin 0 => match x with end)
                   (fun f => path_forall _ _ (fun x : Fin 0 => match x with end))).
      exact (fsum_contr (Contr0 := c) _)^.
    - refine (_ @ fsum_equiv (equiv_fun_succ n Y) _).
      refine (_ @ (fsum_prod _)^).
      change (prod_fin n (fun i => fsum (g (inl i))) * fsum (g (inr tt))
              = fsum (fun f => fsum (fun y => prod_fin n (fun i => g (inl i) (f i)) * g (inr tt) y))).
      refine (ap (fun w => w * _) (IH _ (fun i => g (inl i))) @ _).
      refine (fsum_mult_r _ _ @ _).
      apply fsum_ext. intro f. exact (fsum_mult_l _ _).
  Qed.

  (** * 2. Maps vanishing off the injective ones *)

  Definition NotInjective (n : nat) : Type := {f : Fin n -> Fin n & ~ IsFinInjective f}.

  Global Instance decidable_not_injective {n : nat} (f : Fin n -> Fin n)
    : Decidable (~ IsFinInjective f).
  Proof.
    destruct (fin_injective_dec f) as [inj | [x [y [p q]]]].
    - right. exact (fun ni => ni inj).
    - left. exact (fun inj => q (inj x y p)).
  Defined. (* data: an instance whose fields are computed with *)

  Definition equiv_perm_split (n : nat)
    : (Fin n <~> Fin n) + NotInjective n <~> (Fin n -> Fin n).
  Proof.
    snapply equiv_adjointify.
    - intros [s | [f _]]; [exact s | exact f].
    - intro f. destruct (fin_injective_dec f) as [inj | [x [y [p q]]]].
      + exact (inl (equiv_fin_injective f inj)).
      + exact (inr (f; fun inj => q (inj x y p))).
    - intro f. destruct (fin_injective_dec f) as [inj | [x [y [p q]]]]; reflexivity.
    - intros [s | [f ni]].
      + destruct (fin_injective_dec s) as [inj | [x [y [p q]]]].
        * apply ap. apply path_equiv. reflexivity.
        * elim (q (equiv_inj s p)).
      + destruct (fin_injective_dec f) as [inj | [x [y [p q]]]].
        * elim (ni inj).
        * apply ap. apply path_sigma_hprop. reflexivity.
  Defined. (* data: its value is computed with *)

  (** Over any commutative monoid, not only [R]. *)
  Theorem fsum_injective {A : Type} `{Plus A, Zero A} `{!IsCommutativeMonoid (A := A) plus zero}
    {n : nat} {fF : Finite (Fin n -> Fin n)} (h : (Fin n -> Fin n) -> A)
    (z : forall f, ~ IsFinInjective f -> h f = 0)
    : fsum h = fsum (fun s : Fin n <~> Fin n => h s).
  Proof.
    refine ((fsum_equiv (equiv_perm_split n) h)^ @ fsum_sum _ @ _).
    refine (ap (plus _) (fsum_ext _ (fun _ => 0) (fun f => z f.1 f.2) @ fsum_zero)
              @ monoid_unit_r (op := plus) _).
  Qed.

End FunSum.
