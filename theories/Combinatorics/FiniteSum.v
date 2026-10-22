(** The sum of a family over a finite type, in a commutative monoid.
    The kernel's [Finite X] gives the cardinality [fcard X] and merely an
    enumeration [X ≃ Fin (fcard X)]. Summing along an enumeration gives
    the same value for any two, by FinSumPermute, so the kernel's
    [merely_rec_hset] turns the merely given enumeration into one sum
    [fsum f], with no choice. At any enumeration [X ≃ Fin n] the sum is
    the [sum_fin] along it; hence the sum of zeros is zero, a sum of
    [n] copies of [x] is [Hierarchy/Power]'s [npow x n] taken in the
    monoid's operation, sums add
    termwise, [fsum] is extensional, a family vanishing away from one
    point sums to its value there, a double sum may be taken in
    either order, and a map preserving zero and addition commutes with
    the sum.

    Original; the statement shapes are Mathlib's [Finset.sum_equiv],
    [Finset.sum_const], [Finset.sum_add_distrib], [Finset.sum_comm] and
    [map_sum].

    Contents:
    1. The sum over a finite type
    2. Its value at an enumeration
    3. Laws
    4. Maps preserving the sum

    Layer: Combinatorics.
    Dependencies: FinSumPermute, ListSum; Hierarchy Operations,
    Notations, Monoid, Power, RangeSum; HoTT Basics, Types, Truncations,
    Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Truncations.Constant Spaces.Nat.Core
  Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Monoid Power RangeSum.
From Quince.Combinatorics Require Import ListSum FinSumPermute.
Local Open Scope hierarchy_scope.

Section FiniteSum.

  Context {A : Type} `{Plus A, Zero A} `{!IsCommutativeMonoid (A := A) plus zero}.

  (** * 1. The sum over a finite type *)

  Definition sum_along {X : Type} (n : nat) (f : X -> A) (e : X <~> Fin n) : A
    := sum_fin n (fun k => f (e^-1 k)).

  Lemma sum_along_equiv {X : Type} (n m : nat) (f : X -> A) (e1 : X <~> Fin n) (e2 : X <~> Fin m)
    : sum_along n f e1 = sum_along m f e2.
  Proof.
    unfold sum_along.
    refine (sum_fin_ext _ _ _ (fun k => ap f (eissect e2 (e1^-1 k))^) @ _).
    exact (sum_fin_equiv' n m (e2 oE e1^-1) (fun j => f (e2^-1 j))).
  Qed.

  Global Instance weaklyconstant_sum_along {X : Type} (n : nat) (f : X -> A)
    : WeaklyConstant (sum_along n f)
    := fun e1 e2 => sum_along_equiv n n f e1 e2.

  Definition fsum {X : Type} `{Finite X} (f : X -> A) : A
    := merely_rec_hset (sum_along (fcard X) f) (merely_equiv_fin X).

  (** * 2. Its value at an enumeration *)

  Theorem fsum_enum {X : Type} `{fX : Finite X} (n : nat) (e : X <~> Fin n) (f : X -> A)
    : fsum f = sum_along n f e.
  Proof.
    destruct fX as [m em]. strip_truncations. exact (sum_along_equiv m n f em e).
  Qed.

  Corollary fsum_fin (n : nat) (f : Fin n -> A) : fsum f = sum_fin n f.
  Proof. exact (fsum_enum n (equiv_idmap _) f). Qed.

  (** * 3. Laws *)

  Lemma fsum_ext {X : Type} `{Finite X} (f g : X -> A) (h : forall x, f x = g x)
    : fsum f = fsum g.
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    refine (fsum_enum _ e f @ _ @ (fsum_enum _ e g)^).
    exact (sum_fin_ext _ _ _ (fun k => h _)).
  Qed.

  Lemma sum_fin_zero (n : nat) : sum_fin n (fun _ : Fin n => 0) = 0.
  Proof.
    induction n as [| n IH].
    - reflexivity.
    - exact (ap (fun w => w + 0) IH @ monoid_unit_l 0).
  Qed.

  Lemma sum_fin_const_npow (n : nat) (x : A) : sum_fin n (fun _ => x) = @npow A plus zero x n.
  Proof.
    induction n as [| n IH].
    - reflexivity.
    - exact (ap (fun w => w + x) IH @ commonoid_comm _ _).
  Qed.

  Lemma sum_fin_plus (n : nat) (f g : Fin n -> A)
    : sum_fin n (fun k => f k + g k) = sum_fin n f + sum_fin n g.
  Proof.
    induction n as [| n IH].
    - exact (monoid_unit_l 0)^.
    - exact (ap (fun w => w + _) (IH _ _) @ commonoid_interchange (op := plus) _ _ _ _).
  Qed.

  Lemma fsum_zero {X : Type} `{Finite X} : fsum (fun _ : X => 0) = 0.
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    exact (fsum_enum _ e _ @ sum_fin_zero _).
  Qed.

  Lemma fsum_plus {X : Type} `{Finite X} (f g : X -> A)
    : fsum (fun x => f x + g x) = fsum f + fsum g.
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    refine (fsum_enum _ e _ @ sum_fin_plus _ _ _ @ _).
    exact (ap011 plus (fsum_enum _ e f)^ (fsum_enum _ e g)^).
  Qed.

  (** A family that vanishes away from one point sums to its value
      there. *)
  Lemma sum_fin_single (n : nat) (f : Fin n -> A) (j : Fin n)
    (h : forall k, k <> j -> f k = 0)
    : sum_fin n f = f j.
  Proof.
    induction n as [| n IH].
    - destruct j.
    - destruct j as [j | []].
      + refine (ap011 plus (IH (fun k => f (inl k)) j _) (h (inr tt) (inr_ne_inl tt j))
                @ monoid_unit_r _).
        intros k nk. exact (h (inl k) (fun p => nk (path_sum_inl _ p))).
      + refine (ap (fun w => w + _) (sum_fin_ext _ _ _ (fun k => h (inl k) (inl_ne_inr k tt))
                                     @ sum_fin_zero n) @ monoid_unit_l _).
  Qed.

  Lemma fsum_single {X : Type} `{Finite X} (f : X -> A) (j : X)
    (h : forall x, x <> j -> f x = 0)
    : fsum f = f j.
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    refine (fsum_enum _ e f @ sum_fin_single _ _ (e j) _ @ ap f (eissect e j)).
    intros k nk. apply h. intros p. apply nk. exact (ap e p^ @ eisretr e k)^.
  Qed.

  (** A double sum may be summed in either order. *)
  Lemma sum_fin_swap (n m : nat) (F : Fin n -> Fin m -> A)
    : sum_fin n (fun i => sum_fin m (fun j => F i j)) = sum_fin m (fun j => sum_fin n (fun i => F i j)).
  Proof.
    induction n as [| n IH].
    - exact (sum_fin_zero m)^.
    - change (sum_fin n (fun i => sum_fin m (fun j => F (inl i) j)) + sum_fin m (fun j => F (inr tt) j)
              = sum_fin m (fun j => sum_fin n (fun i => F (inl i) j) + F (inr tt) j)).
      rewrite (IH (fun i => F (inl i))). exact (sum_fin_plus m _ _)^.
  Qed.

  Lemma fsum_swap {X Y : Type} {fX : Finite X} {fY : Finite Y} (f : X -> Y -> A)
    : fsum (fun x => fsum (fun y => f x y)) = fsum (fun y => fsum (fun x => f x y)).
  Proof.
    pose proof (merely_equiv_fin X) as ex. pose proof (merely_equiv_fin Y) as ey.
    strip_truncations.
    refine (fsum_ext _ _ (fun x => fsum_enum _ ey _) @ fsum_enum _ ex _ @ _).
    refine (_ @ (fsum_ext _ _ (fun y => fsum_enum _ ex _) @ fsum_enum _ ey _)^).
    exact (sum_fin_swap _ _ _).
  Qed.

End FiniteSum.

(** * 4. Maps preserving the sum

    A map preserving zero and addition commutes with [fsum], as with
    [sum_fin] by [ListSum]'s [sum_fin_hom]. The pointwise form, for a map
    on functions applied to a pointwise sum, asks that the map respect
    pointwise equality, since the sum at an enumeration agrees with
    [fsum] only up to a path. *)
Section FiniteSumHom.

  Context {A : Type} `{Plus A, Zero A} `{!IsCommutativeMonoid (A := A) plus zero}
    {B : Type} `{Plus B, Zero B} `{!IsCommutativeMonoid (A := B) plus zero}.

  Lemma fsum_hom (f : A -> B) (h0 : f 0 = 0) (hplus : forall x y, f (x + y) = f x + f y)
    {X : Type} `{Finite X} (u : X -> A)
    : f (fsum u) = fsum (fun x => f (u x)).
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    refine (ap f (fsum_enum _ e u) @ sum_fin_hom f h0 hplus _ _ @ (fsum_enum _ e _)^).
  Qed.

  Lemma fsum_hom_pointwise {X : Type} (E : (X -> A) -> B)
    (hext : forall f g, (forall x, f x = g x) -> E f = E g) (h0 : E (fun _ => 0) = 0)
    (hplus : forall f g, E (fun x => f x + g x) = E f + E g)
    {Y : Type} `{Finite Y} (F : Y -> X -> A)
    : E (fun x => fsum (fun y => F y x)) = fsum (fun y => E (F y)).
  Proof.
    pose proof (merely_equiv_fin Y) as e. strip_truncations.
    refine (hext _ _ (fun x => fsum_enum _ e (fun y => F y x)) @ _ @ (fsum_enum _ e _)^).
    exact (sum_fin_hom_pointwise E h0 hplus _ (fun k => F (e^-1 k))).
  Qed.

End FiniteSumHom.

Section Examples.

  #[local] Instance plus_bool_example : Plus Bool := andb.
  #[local] Instance zero_bool_example : Zero Bool := true.
  #[local] Instance commonoid_bool_example : IsCommutativeMonoid (A := Bool) plus zero
    := iscommutativemonoid_andb.

  Example sum_along_bool_example : sum_along 2 (fun _ : Fin 2 => true) (equiv_idmap _) = true
    := idpath.

  Example fsum_bool_example : fsum (fun k : Fin 2 => true) = true := idpath.

  Example fsum_bool_false_example : fsum (fun k : Fin 2 => match k with inr _ => false | _ => true end)
    = false := idpath.

End Examples.
