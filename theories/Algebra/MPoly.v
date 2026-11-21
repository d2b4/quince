(** Polynomials in [n] variables over a commutative ring [k], as
    iterated polynomials in one variable: [mpoly k 0] is [k], and
    [mpoly k (n + 1)] is the polynomial ring over [mpoly k n], by
    computation ([mpoly_succ]). The variable of the outermost step is the
    last element of [Fin (n + 1)]. The constants form a ring homomorphism
    [mpoly_const : k -> mpoly k n] and the variables are
    [mpoly_var : Fin n -> mpoly k n]. For a ring homomorphism
    [f : k -> B] into a commutative ring and a point [b : Fin n -> B],
    evaluation [mpoly_eval] is a ring homomorphism with value [f a] at the
    constant [a] ([mpoly_eval_const]) and [b i] at the variable [i]
    ([mpoly_eval_var]), and it is the only one
    ([mpoly_eval_unique]): the universal property of the polynomial ring
    in [n] variables, the iterate of PolyEval's [peval_unique]. So two
    ring homomorphisms out of [mpoly k n] that agree on constants and on
    variables agree ([mpoly_hom_ext]).

    Original. Mathlib at 56a00585, Mathlib/Algebra/MvPolynomial/Eval.lean,
    [eval₂Hom] (line 158), [eval₂Hom_C] (line 181), [eval₂Hom_X']
    (line 185), and Basic.lean, [ringHom_ext] (line 390), for the
    statement shapes, there for any type of variables and coefficients in
    a semiring, here for [Fin n] and a commutative ring; Cherubini,
    Coquand and Hutzler, arXiv 2307.00073v2, Definition 1.3.9, p. 6,
    which uses the universal property for [𝔸ⁿ]. The iterated
    representation follows docs/hints/09-algebra.md, "Polynomials over a
    commutative ring (c)".

    Contents:
    1. The ring
    2. Constants and variables
    3. Evaluation
    4. Uniqueness

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring AlgebraStructures Fin.
From Quince.Algebra Require Import RingHom Polynomial PolyRing PolyEval.

Local Open Scope hierarchy_scope.

(** * 1. The ring *)

(** The polynomial ring over a bundled commutative ring, bundled. *)
Definition poly_cring (A : CommutativeRing) : CommutativeRing
  := Build_CommutativeRing (poly (R := A)) _ _ _ _ _ _.

(** [mpoly k n], by recursion on [n]. *)
Fixpoint mpoly_cring (k : CommutativeRing) (n : nat) : CommutativeRing
  := match n with
     | O => k
     | S n => poly_cring (mpoly_cring k n)
     end.

Notation mpoly k n := (cring_carrier (mpoly_cring k n)).

Example mpoly_cring_iscring (k : CommutativeRing) (n : nat)
  : IsCommutativeRing (mpoly k n) := _.

Example mpoly_succ (k : CommutativeRing) (n : nat)
  : mpoly k (S n) = poly (R := mpoly k n) := idpath.

Example mpoly_one (k : CommutativeRing) : mpoly k 1 = poly (R := k) := idpath.

(** * 2. Constants and variables *)

Fixpoint mpoly_const (k : CommutativeRing) (n : nat) : k -> mpoly k n
  := match n with
     | O => idmap
     | S n => fun a => const (mpoly_const k n a)
     end.

Example mpoly_const_two (k : CommutativeRing) (a : k)
  : mpoly_const k 2 a = const (const a) := idpath.

Global Instance isringhom_mpoly_const (k : CommutativeRing) (n : nat)
  : IsRingHom (mpoly_const k n).
Proof.
  induction n as [|n IH].
  - exact isringhom_id.
  - exact (isringhom_compose (mpoly_const k n) const).
Qed.

(** The variable of index [inr tt] is the outermost one. *)
Fixpoint mpoly_var (k : CommutativeRing) (n : nat) : Fin n -> mpoly k n
  := match n with
     | O => fun i => Empty_rec i
     | S n => fun i => match i with
                       | inl j => const (mpoly_var k n j)
                       | inr _ => var
                       end
     end.

Example mpoly_one_var (k : CommutativeRing) : mpoly_var k 1 (inr tt) = var := idpath.

(** * 3. Evaluation *)

Section Eval.

  Context (k : CommutativeRing) {B : Type} `{IsCommutativeRing B}
    (f : k -> B) `{hf : !IsRingHom f}.

  (** Evaluation with its homomorphism proof, by recursion: at [n + 1]
      it is [peval] of the evaluation at [n]. *)
  Fixpoint mpoly_eval_hom (n : nat) : (Fin n -> B) -> {g : mpoly k n -> B & IsRingHom g}
    := match n with
       | O => fun _ => (f; hf)
       | S n => fun b =>
           let g := mpoly_eval_hom n (fun i => b (inl i)) in
           (peval g.1 (IsRingHom0 := g.2) (b (inr tt));
            isringhom_peval g.1 (IsRingHom0 := g.2) (b (inr tt)))
       end.

  Definition mpoly_eval {n : nat} (b : Fin n -> B) : mpoly k n -> B
    := (mpoly_eval_hom n b).1.

  Global Instance isringhom_mpoly_eval {n : nat} (b : Fin n -> B)
    : IsRingHom (mpoly_eval b) := (mpoly_eval_hom n b).2.

  Example mpoly_eval_zero (b : Fin 0 -> B) (a : k) : mpoly_eval b a = f a := idpath.

  Example mpoly_eval_succ {n : nat} (b : Fin (S n) -> B) (P : mpoly k (S n))
    : mpoly_eval b P = peval (mpoly_eval (fun i => b (inl i))) (b (inr tt)) P := idpath.

  Theorem mpoly_eval_const {n : nat} (b : Fin n -> B) (a : k)
    : mpoly_eval b (mpoly_const k n a) = f a.
  Proof.
    induction n as [|n IH]; [reflexivity|].
    refine (peval_const _ _ _ @ _). exact (IH (fun i => b (inl i))).
  Qed.

  Theorem mpoly_eval_var {n : nat} (b : Fin n -> B) (i : Fin n)
    : mpoly_eval b (mpoly_var k n i) = b i.
  Proof.
    induction n as [|n IH]; [destruct i|].
    destruct i as [j | []].
    - refine (peval_const _ _ _ @ _). exact (IH (fun i => b (inl i)) j).
    - exact (peval_var _ _).
  Qed.

  (** * 4. Uniqueness *)

  Theorem mpoly_eval_unique {n : nat} (b : Fin n -> B) (g : mpoly k n -> B)
    `{!IsRingHom g} (hc : forall a, g (mpoly_const k n a) = f a)
    (hv : forall i, g (mpoly_var k n i) = b i) (P : mpoly k n)
    : g P = mpoly_eval b P.
  Proof.
    induction n as [|n IH] in b, g, IsRingHom0, hc, hv, P |- *; [exact (hc P)|].
    refine (peval_unique _ _ g _ (hv (inr tt)) P).
    intros a.
    exact (IH (fun i => b (inl i)) (g o const) _ hc (fun i => hv (inl i)) a).
  Qed.

End Eval.

(** Two ring homomorphisms out of [mpoly k n] that agree on constants
    and on variables agree. *)
Corollary mpoly_hom_ext (k : CommutativeRing) {B : Type} `{IsCommutativeRing B} {n : nat}
  (g g' : mpoly k n -> B) `{!IsRingHom g} `{!IsRingHom g'}
  (hc : forall a, g (mpoly_const k n a) = g' (mpoly_const k n a))
  (hv : forall i, g (mpoly_var k n i) = g' (mpoly_var k n i)) (P : mpoly k n)
  : g P = g' P.
Proof.
  exact (mpoly_eval_unique k (g' o mpoly_const k n) (fun i => g' (mpoly_var k n i)) g hc hv P
         @ (mpoly_eval_unique k (g' o mpoly_const k n) (fun i => g' (mpoly_var k n i)) g'
              (fun _ => idpath) (fun _ => idpath) P)^).
Qed.
