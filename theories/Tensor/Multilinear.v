(** Multilinear maps. For a family of left modules [M i] over a ring
    [R], indexed by [Fin n], a map [f] from the dependent functions
    [forall i, M i] to a module [P] is multilinear ([IsMultilinear f])
    when it is additive and commutes with the scalar action in each
    coordinate, the others held fixed: writing [update v i x] for [v]
    with its [i]-th coordinate replaced by [x], each
    [fun x => f (update v i x)] is a homomorphism. Updating at [i] reads
    back [x] at [i] and leaves the other coordinates; updating by the
    coordinate already there changes nothing. So a multilinear map
    vanishes when a coordinate is zero, and stays multilinear after a
    homomorphism. On [Fin 1] a multilinear map is a homomorphism of the
    single coordinate.

    Original; Mathlib [LinearAlgebra.Multilinear.Basic] ([MultilinearMap],
    [Function.update]) read for the statement shapes.

    Contents:
    1. Updating one coordinate
    2. Multilinear maps
    3. Examples

    Layer: Tensor.
    Dependencies: Algebra ModuleHom, Module; Hierarchy Operations,
    Notations, Monoid, Ring; HoTT Basics, Types, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import Module ModuleHom.

Local Open Scope hierarchy_scope.

(** * 1. Updating one coordinate *)

Section Update.

  Context {n : nat} (M : Fin n -> Type).

  Definition fupdate (v : forall i, M i) (i : Fin n) (x : M i) : forall j, M j
    := fun j => match dec_paths i j with inl p => transport M p x | inr _ => v j end.

  Lemma fupdate_same (v : forall i, M i) (i : Fin n) (x : M i) : fupdate v i x i = x.
  Proof.
    unfold fupdate. destruct (dec_paths i i) as [p | q].
    - exact (ap (fun p => transport M p x) (path_ishprop p idpath)).
    - exact (Empty_rec (q idpath)).
  Qed.

  Lemma fupdate_other (v : forall i, M i) (i j : Fin n) (x : M i) (q : i <> j) : fupdate v i x j = v j.
  Proof.
    unfold fupdate. destruct (dec_paths i j) as [p | q'].
    - exact (Empty_rec (q p)).
    - reflexivity.
  Qed.

  Lemma fupdate_eta `{Funext} (v : forall i, M i) (i : Fin n) : fupdate v i (v i) = v.
  Proof.
    apply path_forall. intros j. unfold fupdate. destruct (dec_paths i j) as [p | q].
    - destruct p. reflexivity.
    - reflexivity.
  Qed.
End Update.

Arguments fupdate {n M} v i x j.

(** * 2. Multilinear maps *)

Class IsMultilinear {R : Type} {n : nat} {M : Fin n -> Type} `{forall i, Plus (M i)}
  `{forall i, Scalar R (M i)} {P : Type} `{Plus P, Scalar R P} (f : (forall i, M i) -> P) := {
  multilinear_plus : forall (v : forall i, M i) (i : Fin n) (x y : M i),
      f (fupdate v i (x + y)) = f (fupdate v i x) + f (fupdate v i y) ;
  multilinear_scalar : forall (v : forall i, M i) (i : Fin n) (r : R) (x : M i),
      f (fupdate v i (scalar r x)) = scalar r (f (fupdate v i x)) }.

Section Multilinear.

  Context {R : Type} `{IsRing R} {n : nat} {M : Fin n -> Type}
    `{forall i, Plus (M i)} `{forall i, Zero (M i)} `{forall i, Neg (M i)} `{forall i, Scalar R (M i)}
    `{forall i, IsLeftModule R (M i)}
    {P : Type} `{Plus P, Zero P, Neg P, Scalar R P} `{!IsLeftModule R P}
    (f : (forall i, M i) -> P) `{!IsMultilinear (R := R) f}.

  (** In each coordinate, the others fixed, a multilinear map is a homomorphism. *)
  Global Instance ismodulehom_multilinear (v : forall i, M i) (i : Fin n)
    : IsModuleHom (R := R) (fun x : M i => f (fupdate v i x)).
  Proof.
    constructor; [exact (multilinear_plus v i) | exact (fun r x => multilinear_scalar v i r x)].
  Defined.

  Theorem multilinear_zero `{Funext} (v : forall i, M i) (i : Fin n) (h : v i = 0) : f v = 0.
  Proof.
    refine (ap f (fupdate_eta M v i)^ @ _). rewrite h.
    exact (modulehom_zero (R := R) (fun x : M i => f (fupdate v i x))).
  Qed.

  Global Instance ismultilinear_compose {L : Type} `{Plus L, Scalar R L} (g : P -> L)
    `{!IsModuleHom (R := R) g} : IsMultilinear (R := R) (fun v => g (f v)).
  Proof.
    constructor; intros.
    - rewrite multilinear_plus. exact (modulehom_plus g _ _).
    - rewrite multilinear_scalar. exact (modulehom_scalar g _ _).
  Defined.
End Multilinear.

(** * 3. Examples *)

Section Examples.

  Context {R : Type} `{IsRing R} {M : Fin 1 -> Type}
    `{forall i, Plus (M i)} `{forall i, Scalar R (M i)}
    {P : Type} `{Plus P, Scalar R P}.

  (** A homomorphism of the single coordinate of [Fin 1] is multilinear. *)
  Global Instance ismultilinear_fin_one (g : M (inr tt) -> P) `{!IsModuleHom (R := R) g}
    : IsMultilinear (R := R) (fun v => g (v (inr tt))).
  Proof.
    constructor; intros v [[] | []]; intros; rewrite !fupdate_same.
    - exact (modulehom_plus g _ _).
    - exact (modulehom_scalar g _ _).
  Defined.

  Example fupdate_at (v : forall i, M i) (i j : Fin 1) (x : M i)
    : fupdate v i x j = match dec_paths i j with inl p => transport M p x | inr _ => v j end
    := idpath.

  Example fupdate_fin_one (v : forall i, M i) (x : M (inr tt)) : fupdate v (inr tt) x (inr tt) = x
    := fupdate_same M v (inr tt) x.
End Examples.
