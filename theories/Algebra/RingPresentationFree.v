(** Two presentations of commutative rings. With no relations the
    presentation [rpres_free k n] presents the polynomial ring: the
    quotient map [mpoly k n -> rpres_cring (rpres_free k n)] is an
    equivalence ([rpres_free_equiv]), the presented ring of Kock's
    example (i), [k[X]]. With one generator and the one relation
    [X^(m+1)] the presentation [rpres_trunc k m] presents
    [k[X]/(X^(m+1))], at [m = 1] Kock's example (ii), [k[ε]]; its
    solutions in a ring [C] under [k] are the [c] with [c^(m+1) = 0]
    ([rpres_trunc_sol_iff]), Kock's (ii').

    Original. Kock, Synthetic Differential Geometry, 2nd ed. (2006),
    I.12, p. 43, examples (i) and (ii) of (12.1) and the subsets (i') and
    (ii') they carve out. The route follows docs/hints/09-algebra.md,
    "Presented commutative rings".

    Contents:
    1. No relations: the polynomial ring
    2. One generator and one relation [X^(m+1)]

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring AlgebraStructures Fin Power.
From Quince.Algebra Require Import RingHom Polynomial PolyRing PolyEval MPoly MPolyMap
  RingPresentation.

Local Open Scope hierarchy_scope.

(** * 1. No relations: the polynomial ring *)

Definition rpres_free (k : CommutativeRing) (n : nat) : RingPresentation k
  := {| rpres_gens := n ; rpres_rels := 0 ; rpres_rel := fun j : Empty => Empty_rec j |}.

Example rpres_free_gens (k : CommutativeRing) (n : nat) : rpres_gens (rpres_free k n) = n
  := idpath.

(** The variables solve the empty system. *)
Definition rpres_free_sol (k : CommutativeRing) (n : nat)
  : rpres_sol (rpres_free k n) (B := mpoly k n) (mpoly_const k n)
  := (mpoly_var k n; fun j : Empty => Empty_rec j).

Example rpres_free_sol_var (k : CommutativeRing) (n : nat) (i : Fin n)
  : (rpres_free_sol k n).1 i = mpoly_var k n i := idpath.

(** The presentation with no relations presents [mpoly k n]. *)
Theorem rpres_free_equiv (k : CommutativeRing) (n : nat)
  : IsEquiv (rpres_class (rpres_free k n)).
Proof.
  srapply isequiv_adjointify.
  - exact (rpres_rec (rpres_free k n) (mpoly_const k n) (rpres_free_sol k n)).
  - intros x.
    refine (rpres_hom_ext (rpres_free k n)
              (rpres_class (rpres_free k n)
                 o rpres_rec (rpres_free k n) (mpoly_const k n) (rpres_free_sol k n))
              idmap _ _ x).
    + intros a. exact (ap (rpres_class (rpres_free k n)) (mpoly_eval_const k _ _ a)).
    + intros i. exact (ap (rpres_class (rpres_free k n)) (mpoly_eval_var k _ _ i)).
  - intros p. exact (mpoly_eval_eta k p).
Defined. (* computes: the inverse is rpres_rec at the variables *)

(** * 2. One generator and one relation [X^(m+1)] *)

Definition rpres_trunc (k : CommutativeRing) (m : nat) : RingPresentation k
  := {| rpres_gens := 1 ; rpres_rels := 1 ;
        rpres_rel := fun _ => npow (mpoly_var k 1 (inr tt)) (S m) |}.

Example rpres_trunc_rel (k : CommutativeRing) (m : nat) (j : Fin 1)
  : rpres_rel (rpres_trunc k m) j = npow (mpoly_var k 1 (inr tt)) (S m) := idpath.

(** The solutions of [X^(m+1)] in [C] are the [c] with [c^(m+1) = 0]. *)
Lemma rpres_trunc_sol_iff (k : CommutativeRing) (m : nat) {C : Type} `{IsCommutativeRing C}
  (g : k -> C) `{!IsRingHom g} (c : Fin 1 -> C)
  : (forall j, mpoly_eval k g c (rpres_rel (rpres_trunc k m) j) = 0)
    <-> npow (c (inr tt)) (S m) = 0.
Proof.
  assert (e : mpoly_eval k g c (npow (mpoly_var k 1 (inr tt)) (S m)) = npow (c (inr tt)) (S m)).
  { exact (ringhom_npow _ _ _ @ ap (fun y => npow y (S m)) (mpoly_eval_var k g c (inr tt))). }
  split.
  - intros h. exact (e^ @ h (inr tt)).
  - intros h j. exact (e @ h).
Qed.

(** The relation is zero in the presented ring: there [X^(m+1) = 0]. *)
Example rpres_trunc_gen_npow (k : CommutativeRing) (m : nat)
  : npow (rpres_gen (rpres_trunc k m) (inr tt)) (S m) = 0.
Proof.
  exact ((ringhom_npow (rpres_class (rpres_trunc k m)) _ _)^
         @ rpres_rel_zero (rpres_trunc k m) (inr tt)).
Qed.
