(** Linear inequalities over an ordered field, and the cone of their
    non-negative combinations. A row [(a, c)] of [Row n] stands for the
    inequality [a · x ≤ c] in [n] unknowns; rows add and scale
    componentwise. The cone of a family [S] of rows is the inductive
    family [in_cone S] of rows obtained from [(0, 0)] by adding
    non-negative multiples of rows of [S]. It is closed under sums and
    non-negative multiples, and a map of rows that keeps zero and these
    combinations takes the cone of [S] into the cone of [S'] as soon as
    it takes each row of [S] there. Every row of the cone holds wherever
    the rows of [S] hold, which is the easy half of Farkas's lemma; and
    a non-negative vector keeps a componentwise inequality under the
    dot product.

    Original, for Fourier-Motzkin elimination over an ordered field
    (Optimization/FourierMotzkinStep, Farkas); Numbers/FourierMotzkin
    is the same procedure over rational coefficients, a refutation
    procedure only.

    Contents:
    1. Rows
    2. The cone of a family of rows
    3. Closure under combinations, and maps of cones
    4. Rows of the cone hold where the family holds

    Layer: Optimization.
    Dependencies: Numbers Linarith; LinearAlgebra DotProduct; Algebra
    Module, FreeModule, CRingTactic; Hierarchy Operations, Notations,
    Orders, Monoid, Ring, Field, DecField, OrderedRing, OrderedField;
    HoTT Basics, Types, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field DecField OrderedRing
  OrderedField.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule CRingTactic.
From Quince.LinearAlgebra Require Import DotProduct.
Local Open Scope hierarchy_scope.

Section Rows.

  Context {F : Type} `{IsOrderedField F}.

  (** * 1. Rows *)

  (** [(a, c)] stands for [a · x ≤ c]. *)
  Definition Row (n : nat) : Type := fvec (R := F) n * F.

  Definition row_holds {n : nat} (x : fvec n) (r : Row n) : Type := dot (fst r) x ≤ snd r.

  Definition row_trivial (n : nat) : Row n := (fun _ => 0, 0).

  Definition row_plus {n : nat} (r s : Row n) : Row n
    := (fun i => fst r i + fst s i, snd r + snd s).

  Definition row_scale {n : nat} (t : F) (r : Row n) : Row n
    := (fun i => t * fst r i, t * snd r).

  Example row_plus_scale_bound {n : nat} (t : F) (r s : Row n)
    : snd (row_plus (row_scale t r) s) = t * snd r + snd s := idpath.

  Example row_zero_coefficient (n : nat) (i : Fin n) : fst (row_trivial n) i = 0 := idpath.

  (** * 2. The cone of a family of rows *)

  Inductive in_cone {n : nat} (S : Row n -> Type) : Row n -> Type :=
  | cone_zero : in_cone S (row_trivial n)
  | cone_add (r : Row n) (s : S r) (t : F) (p : 0 ≤ t) (v : Row n) (h : in_cone S v)
      : in_cone S (row_plus (row_scale t r) v).

  Example in_cone_zero {n : nat} (S : Row n -> Type) : in_cone S (row_trivial n)
    := cone_zero S.

  Context `{Funext}.

  Definition path_row {n : nat} (r s : Row n) (p : forall i, fst r i = fst s i)
    (q : snd r = snd s) : r = s
    := path_prod r s (path_forall _ _ p) q.

  (** * 3. Closure under combinations, and maps of cones *)

  Lemma cone_of_mem {n : nat} (S : Row n -> Type) (r : Row n) (s : S r) : in_cone S r.
  Proof.
    refine (transport (in_cone S) _ (cone_add S r s 1 ordered_ring_zero_le_one _ (cone_zero S))).
    apply path_row; intros; cbn; cring_paths.
  Qed.

  Lemma cone_plus {n : nat} (S : Row n -> Type) (u v : Row n)
    (hu : in_cone S u) (hv : in_cone S v) : in_cone S (row_plus u v).
  Proof.
    induction hu as [| r s t p w hw IH].
    - refine (transport (in_cone S) _ hv). apply path_row; intros; cbn; cring_paths.
    - refine (transport (in_cone S) _ (cone_add S r s t p _ IH)).
      apply path_row; intros; cbn; cring_paths.
  Qed.

  Lemma cone_scale {n : nat} (S : Row n -> Type) (t : F) (p : 0 ≤ t) (u : Row n)
    (hu : in_cone S u) : in_cone S (row_scale t u).
  Proof.
    induction hu as [| r s t' p' w hw IH].
    - refine (transport (in_cone S) _ (cone_zero S)). apply path_row; intros; cbn; cring_paths.
    - refine (transport (in_cone S) _
                (cone_add S r s (t * t') (ordered_ring_mult_nonneg t t' p p') _ IH)).
      apply path_row; intros; cbn; cring_paths.
  Qed.

  (** A map of rows keeping [(0, 0)] and the combinations [t r + v]. *)
  Lemma cone_map {n k : nat} (g : Row n -> Row k) (gz : g (row_trivial n) = row_trivial k)
    (gp : forall t r v, g (row_plus (row_scale t r) v) = row_plus (row_scale t (g r)) (g v))
    (S : Row n -> Type) (S' : Row k -> Type) (f : forall r, S r -> in_cone S' (g r))
    (v : Row n) (h : in_cone S v) : in_cone S' (g v).
  Proof.
    induction h as [| r s t p w hw IH].
    - exact (transport (in_cone S') gz^ (cone_zero S')).
    - exact (transport (in_cone S') (gp t r w)^
               (cone_plus S' _ _ (cone_scale S' t p _ (f r s)) IH)).
  Qed.

  Definition cone_mono {n : nat} (S S' : Row n -> Type) (f : forall r, S r -> in_cone S' r)
    (v : Row n) (h : in_cone S v) : in_cone S' v
    := cone_map idmap idpath (fun _ _ _ => idpath) S S' f v h.

  (** * 4. Rows of the cone hold where the family holds *)

  Lemma dot_row_plus_scale {n : nat} (t : F) (a b x : fvec n)
    : dot (fun i => t * a i + b i) x = t * dot a x + dot b x.
  Proof.
    exact (dot_plus_l (scalar t a) b x @ ap (fun w => w + dot b x) (dot_scalar_l t a x)).
  Qed.

  Lemma dot_row_zero {n : nat} (x : fvec n) : dot (fun _ => 0) x = 0.
  Proof. exact (dot_zero_l x). Qed.

  Theorem cone_holds {n : nat} (S : Row n -> Type) (x : fvec n)
    (hS : forall r, S r -> row_holds x r) (v : Row n) (h : in_cone S v) : row_holds x v.
  Proof.
    induction h as [| r s t p w hw IH]; unfold row_holds in *; cbn.
    - pose proof (dot_row_zero x). linarith.
    - pose proof (dot_row_plus_scale t (fst r) (fst w) x) as e.
      pose proof (hS r s) as hr. unfold row_holds in hr.
      assert (q : 0 ≤ t * (snd r - dot (fst r) x)).
      { apply ordered_ring_mult_nonneg; [exact p | linarith]. }
      linarith.
  Qed.

  Lemma dot_le_of_le {m : nat} (y u v : fvec m) (hy : forall i, 0 ≤ y i)
    (h : forall i, u i ≤ v i) : dot y u ≤ dot y v.
  Proof.
    induction m as [| m IH].
    - cbn. linarith.
    - change (dot (fun k => y (inl k)) (fun k => u (inl k)) + y (inr tt) * u (inr tt)
              ≤ dot (fun k => y (inl k)) (fun k => v (inl k)) + y (inr tt) * v (inr tt)).
      pose proof (IH (fun k => y (inl k)) (fun k => u (inl k)) (fun k => v (inl k))
                    (fun k => hy (inl k)) (fun k => h (inl k))) as e.
      assert (q : 0 ≤ y (inr tt) * (v (inr tt) - u (inr tt))).
      { apply ordered_ring_mult_nonneg; [exact (hy (inr tt)) | pose proof (h (inr tt)); linarith]. }
      linarith.
  Qed.

End Rows.
