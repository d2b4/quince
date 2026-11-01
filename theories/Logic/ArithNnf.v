(** Arithmetic formulas in negation normal form, the language of the
    infinitary calculus [PA_ω] ([Logic/PAOmega]). A literal is an
    equation [s = t] or an inequation [s ≠ t] between terms of
    [pa_sig]; the connectives are [∧], [∨], [∀] and [∃], scoped by the
    number of free variables as [Logic/Syntax]'s [form]. Negation
    [nneg] is a function, pushed to the literals, and an involution
    ([nneg_nneg]); it keeps the rank ([nrank_nneg]), the number of
    connectives above the literals, and commutes with substitution
    ([nsubst_nneg]). A quantifier is instantiated by a numeral
    ([ninst]). A closed literal is true when the values of its sides
    in ℕ are equal, or unequal ([nlit_true]), which is decidable.

    Original, after Bryce and Goré, "A formally verified constructive
    proof of the consistency of Peano arithmetic using ordinal
    assignments", arXiv 2603.00487v1 (2026), section 2.3, Definition
    11, p. 10, whose language has atoms, [¬], [∨] and [∀]; here
    negation is pushed to the literals, as Tait's calculus needs.

    Contents:
    1. Formulas, negation and rank
    2. Substitution and instantiation by numerals
    3. Truth of closed literals

    Layer: Logic.
    Dependencies: Syntax, Robinson, RobinsonLeibniz; TypeTheory
    Binding, Substitution; Hierarchy Fin; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax Robinson RobinsonLeibniz.

Local Open Scope nat_scope.

(** * 1. Formulas, negation and rank *)

(** [nlit true s t] is [s = t], [nlit false s t] is [s ≠ t]. *)
Inductive nform : nat -> Type :=
| nlit {n : nat} (b : Bool) (s t : term pa_sig n) : nform n
| nand {n : nat} : nform n -> nform n -> nform n
| nor {n : nat} : nform n -> nform n -> nform n
| nall {n : nat} : nform (S n) -> nform n
| nex {n : nat} : nform (S n) -> nform n.

Fixpoint nneg {n : nat} (A : nform n) : nform n
  := match A with
     | @nlit _ b s t => nlit (negb b) s t
     | @nand _ A B => nor (nneg A) (nneg B)
     | @nor _ A B => nand (nneg A) (nneg B)
     | @nall _ A => nex (nneg A)
     | @nex _ A => nall (nneg A)
     end.

(** The number of connectives above the literals, along the longest
    branch. *)
Fixpoint nrank {n : nat} (A : nform n) : nat
  := match A with
     | @nlit _ _ _ _ => 0
     | @nand _ A B => S (nat_max (nrank A) (nrank B))
     | @nor _ A B => S (nat_max (nrank A) (nrank B))
     | @nall _ A => S (nrank A)
     | @nex _ A => S (nrank A)
     end.

(** [¬∀x. x = 0 ∨ 0 ≠ x] is [∃x. x ≠ 0 ∧ 0 = x], of rank 2. *)
Example nneg_example
  : nneg (nall (nor (nlit true v0 tzero) (nlit false tzero v0)) : nform 0)
    = nex (nand (nlit false v0 tzero) (nlit true tzero v0))
  := idpath.
Example nrank_example
  : nrank (nall (nor (nlit true v0 tzero) (nlit false tzero v0)) : nform 0) = 2
  := idpath.

Lemma nneg_nneg {n : nat} (A : nform n) : nneg (nneg A) = A.
Proof.
  induction A as [m b s t|m A IHA B IHB|m A IHA B IHB|m A IHA|m A IHA];
    cbn; try rewrite IHA; try rewrite IHB; [destruct b|..]; reflexivity.
Qed.

Lemma nrank_nneg {n : nat} (A : nform n) : nrank (nneg A) = nrank A.
Proof.
  induction A as [m b s t|m A IHA B IHB|m A IHA B IHB|m A IHA|m A IHA];
    cbn; try rewrite IHA; try rewrite IHB; reflexivity.
Qed.

(** * 2. Substitution and instantiation by numerals *)

Fixpoint nsubst {m : nat} (A : nform m) : forall {n : nat}, (Fin m -> term pa_sig n) -> nform n
  := match A with
     | @nlit _ b s t => fun n σ => nlit b (subst s σ) (subst t σ)
     | @nand _ A B => fun n σ => nand (nsubst A σ) (nsubst B σ)
     | @nor _ A B => fun n σ => nor (nsubst A σ) (nsubst B σ)
     | @nall _ A => fun n σ => nall (nsubst A (lift_sub 1 σ))
     | @nex _ A => fun n σ => nex (nsubst A (lift_sub 1 σ))
     end.

Arguments nsubst {m} A {n} σ.

(** The bound variable of a quantifier instantiated by the numeral of
    [k]. *)
Definition ninst {n : nat} (A : nform (S n)) (k : nat) : nform n
  := nsubst A (inst_sub (num k)).

Example ninst_example
  : ninst (nlit false v0 v0 : nform 1) 2 = nlit false (num 2) (num 2)
  := idpath.

Lemma nsubst_nneg {m : nat} (A : nform m) {n : nat} (σ : Fin m -> term pa_sig n)
  : nsubst (nneg A) σ = nneg (nsubst A σ).
Proof.
  revert n σ; induction A as [m b s t|m A IHA B IHB|m A IHA B IHB|m A IHA|m A IHA];
    intros n σ; cbn; try rewrite IHA; try rewrite IHB; reflexivity.
Qed.

Lemma nrank_nsubst {m : nat} (A : nform m) {n : nat} (σ : Fin m -> term pa_sig n)
  : nrank (nsubst A σ) = nrank A.
Proof.
  revert n σ; induction A as [m b s t|m A IHA B IHB|m A IHA B IHB|m A IHA|m A IHA];
    intros n σ; cbn; try rewrite IHA; try rewrite IHB; reflexivity.
Qed.

Lemma ninst_nneg {n : nat} (A : nform (S n)) (k : nat)
  : ninst (nneg A) k = nneg (ninst A k).
Proof.
  exact (nsubst_nneg A _).
Qed.

Lemma nrank_ninst {n : nat} (A : nform (S n)) (k : nat) : nrank (ninst A k) = nrank A.
Proof.
  exact (nrank_nsubst A _).
Qed.

(** * 3. Truth of closed literals *)

(** A closed literal is true when its sides have equal values, for an
    equation, or unequal values, for an inequation. *)
Definition nlit_true (b : Bool) (s t : term pa_sig 0) : Type
  := if b then tval s = tval t else tval s <> tval t.

Global Instance decidable_nlit_true (b : Bool) (s t : term pa_sig 0)
  : Decidable (nlit_true b s t).
Proof.
  destruct b; unfold nlit_true; exact _.
Defined. (* computes: the instance decides literals by evaluation *)

Example nlit_true_example : nlit_true false (tplus (num 1) (num 1)) (num 3)
  := fun p => match p^ with idpath => tt end.

(** Of a literal and its negation exactly one is true. *)
Lemma nlit_true_negb (b : Bool) (s t : term pa_sig 0)
  : nlit_true b s t -> nlit_true (negb b) s t -> Empty.
Proof.
  destruct b; cbn; intros h h'; [exact (h' h)|exact (h h')].
Qed.
