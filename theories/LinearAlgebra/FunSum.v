(** Sums over sums, products and function types, and a product of sums
    expanded. The library's [fsum] over a finite type is moved along an
    equivalence of types; over [X + Y] it is the sum of the two parts,
    over [X * Y] an iterated sum, and two iterated sums may be swapped.
    A product over [Fin n] of sums over [Y] is the sum, over the maps
    [f : Fin n -> Y], of the products [Π_i g_i (f i)]: peel the last
    factor and split a map on [Fin (S n)] into its restriction and its
    last value. A family on the maps [Fin n -> Fin n] that vanishes off
    the injective ones sums to its sum over the permutations, since an
    injective map of [Fin n] is a permutation.

    Original over section 4's FiniteSum and FinInjective; the statement
    shapes are Mathlib's [Fintype.sum_sum_type], [Fintype.sum_prod_type],
    [Finset.sum_comm] and [Finset.prod_univ_sum].

    Contents:
    1. Sums along equivalences, over sums and over products
    2. A product of sums
    3. Maps vanishing off the injective ones

    Layer: LinearAlgebra.
    Dependencies: PermSum; Algebra PairSums, Matrix; Combinatorics
    ListSum, FiniteSum, FinInjective; Hierarchy Operations, Notations,
    Monoid, Ring; HoTT Basics, Types, Truncations, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum FiniteSum FinInjective.
From Quince.Algebra Require Import PairSums Matrix.
From Quince.LinearAlgebra Require Import PermSum.

Local Open Scope hierarchy_scope.

Section FunSum.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  #[local] Instance iscommutativemonoid_plus_funsum : IsCommutativeMonoid (A := R) plus zero
    := iscommutativemonoid_isabgroup.

  (** * 1. Sums along equivalences, over sums and over products *)

  Lemma fsum_equiv' {X Y : Type} {fX : Finite X} {fY : Finite Y} (e : Y <~> X) (f : X -> R)
    : fsum (fun y => f (e y)) = fsum f.
  Proof.
    pose proof (merely_equiv_fin X) as en. strip_truncations.
    refine (fsum_enum _ (en oE e) _ @ _ @ (fsum_enum _ en f)^).
    unfold sum_along. apply sum_fin_ext. intro k. exact (ap f (eisretr e _)).
  Qed.

  Lemma fsum_unit {X : Type} {fX : Finite X} {fXU : Finite (X + Unit)} (f : X + Unit -> R)
    : fsum f = fsum (fun x => f (inl x)) + f (inr tt).
  Proof.
    pose proof (merely_equiv_fin X) as en. strip_truncations.
    refine (fsum_enum (S (fcard X)) (en +E 1) f @ _).
    exact (ap (fun w => w + _) (fsum_enum _ en _)^).
  Qed.

  Lemma fsum_fin_zero {fE : Finite (Fin 0)} (f : Fin 0 -> R) : fsum f = 0.
  Proof. exact (fsum_enum 0 (equiv_idmap _) f). Qed.

  Lemma fsum_sum_fin {X : Type} {fX : Finite X} (k : nat) {fXk : Finite (X + Fin k)}
    (f : X + Fin k -> R) : fsum f = fsum (fun x => f (inl x)) + fsum (fun y => f (inr y)).
  Proof.
    revert fXk f; induction k as [| k IH]; intros fXk f.
    - refine ((fsum_equiv' (sum_empty_r X)^-1 f)^ @ _).
      refine ((monoid_unit_r (op := plus) _)^ @ ap (plus _) (fsum_fin_zero _)^).
    - refine ((fsum_equiv' (equiv_sum_assoc X (Fin k) Unit) f)^ @ _).
      refine (fsum_unit _ @ _).
      refine (ap (fun w => w + _) (IH _ _) @ _).
      refine ((sg_assoc (op := plus) _ _ _)^ @ ap (plus _) _).
      exact (fsum_unit (fun y => f (inr y)))^.
  Qed.

  Lemma fsum_sum {X Y : Type} {fX : Finite X} {fY : Finite Y} {fXY : Finite (X + Y)}
    (f : X + Y -> R) : fsum f = fsum (fun x => f (inl x)) + fsum (fun y => f (inr y)).
  Proof.
    pose proof (merely_equiv_fin Y) as en. strip_truncations.
    refine ((fsum_equiv' (1 +E en^-1) f)^ @ fsum_sum_fin _ _ @ _).
    exact (ap (plus _) (fsum_equiv' en^-1 (fun y => f (inr y)))).
  Qed.

  Lemma fsum_prod_fin {Y : Type} {fY : Finite Y} (k : nat) {fkY : Finite (Fin k * Y)}
    (f : Fin k * Y -> R) : fsum f = fsum (fun x => fsum (fun y => f (x, y))).
  Proof.
    revert fkY f; induction k as [| k IH]; intros fkY f.
    - exact ((fsum_equiv' (prod_empty_l Y)^-1 f)^ @ fsum_fin_zero _ @ (fsum_fin_zero _)^).
    - refine ((fsum_equiv' (sum_distrib_r Y (Fin k) Unit)^-1 f)^ @ fsum_sum _ @ _).
      refine (_ @ (fsum_unit _)^).
      refine (ap011 plus (IH _ _) _).
      exact (fsum_equiv' (prod_unit_l Y)^-1 _)^.
  Qed.

  Lemma fsum_prod {X Y : Type} {fX : Finite X} {fY : Finite Y} {fXY : Finite (X * Y)}
    (f : X * Y -> R) : fsum f = fsum (fun x => fsum (fun y => f (x, y))).
  Proof.
    pose proof (merely_equiv_fin X) as en. strip_truncations.
    refine ((fsum_equiv' (en^-1 *E 1) f)^ @ fsum_prod_fin _ _ @ _).
    exact (fsum_equiv' en^-1 (fun x => fsum (fun y => f (x, y)))).
  Qed.

  Lemma fsum_swap {X Y : Type} {fX : Finite X} {fY : Finite Y} (f : X -> Y -> R)
    : fsum (fun x => fsum (fun y => f x y)) = fsum (fun y => fsum (fun x => f x y)).
  Proof.
    pose proof (merely_equiv_fin X) as ex. pose proof (merely_equiv_fin Y) as ey.
    strip_truncations.
    refine (fsum_ext _ _ (fun x => fsum_enum _ ey _) @ fsum_enum _ ex _ @ _).
    refine (_ @ (fsum_ext _ _ (fun y => fsum_enum _ ex _) @ fsum_enum _ ey _)^).
    exact (sum_fin_swap _ _ _).
  Qed.

  (** * 2. A product of sums *)

  Lemma fsum_scale_r {X : Type} `{Finite X} (c : R) (f : X -> R)
    : fsum (fun x => f x * c) = fsum f * c.
  Proof.
    refine (fsum_ext _ _ (fun x => cring_mult_comm _ _) @ fsum_scale c f @ cring_mult_comm _ _).
  Qed.

  Definition equiv_fun_succ (n : nat) (Y : Type) : (Fin n -> Y) * Y <~> (Fin (S n) -> Y).
  Proof.
    snapply equiv_adjointify.
    - intros [g y] [i | _]; [exact (g i) | exact y].
    - intro f. exact (fun i => f (inl i), f (inr tt)).
    - intro f. apply path_forall. intros [i | []]; reflexivity.
    - intros [g y]. reflexivity.
  Defined.

  Lemma fsum_contr {X : Type} `{Contr X} {fX : Finite X} (f : X -> R) : fsum f = f (center X).
  Proof.
    pose (e := equiv_adjointify (fun _ : X => inr tt : Fin 1) (fun _ => center X)
                 (fun y => match y with inl e => match e with end | inr tt => idpath end)
                 (fun x => path_contr _ x)).
    exact (fsum_enum 1 e f @ monoid_unit_l (op := plus) _).
  Qed.

  Theorem prod_fsum {n : nat} {Y : Type} {fY : Finite Y} {fF : Finite (Fin n -> Y)}
    (g : Fin n -> Y -> R)
    : prod_fin n (fun i => fsum (g i)) = fsum (fun f : Fin n -> Y => prod_fin n (fun i => g i (f i))).
  Proof.
    revert fF g; induction n as [| n IH]; intros fF g.
    - pose (c := Build_Contr (Fin 0 -> Y) (fun x : Fin 0 => match x with end)
                   (fun f => path_forall _ _ (fun x : Fin 0 => match x with end))).
      exact (fsum_contr (Contr0 := c) _)^.
    - refine (_ @ fsum_equiv' (equiv_fun_succ n Y) _).
      refine (_ @ (fsum_prod _)^).
      change (prod_fin n (fun i => fsum (g (inl i))) * fsum (g (inr tt))
              = fsum (fun f => fsum (fun y => prod_fin n (fun i => g (inl i) (f i)) * g (inr tt) y))).
      refine (ap (fun w => w * _) (IH _ (fun i => g (inl i))) @ _).
      refine ((fsum_scale_r _ _)^ @ _).
      apply fsum_ext. intro f. exact (fsum_scale _ _)^.
  Qed.

  (** * 3. Maps vanishing off the injective ones *)

  Definition NotInjective (n : nat) : Type := {f : Fin n -> Fin n & ~ IsFinInjective f}.

  Global Instance decidable_not_injective {n : nat} (f : Fin n -> Fin n)
    : Decidable (~ IsFinInjective f).
  Proof.
    destruct (fin_injective_dec f) as [inj | [x [y [p q]]]].
    - right. exact (fun ni => ni inj).
    - left. exact (fun inj => q (inj x y p)).
  Defined.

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
  Defined.

  Theorem fsum_injective {n : nat} {fF : Finite (Fin n -> Fin n)} (h : (Fin n -> Fin n) -> R)
    (z : forall f, ~ IsFinInjective f -> h f = 0)
    : fsum h = fsum (fun s : Fin n <~> Fin n => h s).
  Proof.
    refine ((fsum_equiv' (equiv_perm_split n) h)^ @ fsum_sum _ @ _).
    refine (ap (plus _) (fsum_ext _ (fun _ => 0) (fun f => z f.1 f.2) @ fsum_zero)
              @ monoid_unit_r (op := plus) _).
  Qed.

End FunSum.
