(** Consequences of the universal property of [mpoly k n] (Algebra/MPoly),
    each one application of [mpoly_eval_unique]. Evaluation is the
    identity at the constants and the variables ([mpoly_eval_eta]), is
    unchanged by pointwise equal data ([mpoly_eval_ext]), and a ring
    homomorphism after an evaluation is an evaluation
    ([mpoly_eval_natural]). Change of coefficients along a ring
    homomorphism [phi : k -> k'] ([mpoly_map]) and renaming of variables
    along [s : Fin n -> Fin n'] ([mpoly_rename]) are evaluations, and
    evaluation after either is an evaluation ([mpoly_eval_map],
    [mpoly_eval_rename]). Over the integers ([int_cring]) a ring
    homomorphism out of [mpoly int_cring n] is determined by its values
    on the variables ([mpoly_int_hom_ext]), since IntInitial makes it
    agree on the constants.

    Original. Mathlib at 56a00585, Mathlib/Algebra/MvPolynomial/Eval.lean,
    [eval₂_comp_left] (line 214), [eval₂_eta] (line 222), [map]
    (line 330) and [eval₂_map] (line 441), and Rename.lean, [rename]
    (line 54) and [eval₂_rename] (line 239), for the statement shapes,
    there for any type of variables, here for [Fin n]. Following
    docs/hints/09-algebra.md, "Polynomials over a commutative ring (c)".

    Contents:
    1. Evaluation at its own data, and after a homomorphism
    2. Change of coefficients and renaming
    3. Over the integers

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring AlgebraStructures Fin.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import RingHom Polynomial PolyRing PolyEval IntInitial MPoly.

Local Open Scope hierarchy_scope.

(** * 1. Evaluation at its own data, and after a homomorphism *)

Lemma mpoly_eval_ext (k : CommutativeRing) {B : Type} `{IsCommutativeRing B}
  (f f' : k -> B) `{!IsRingHom f} `{!IsRingHom f'} {n : nat} (b b' : Fin n -> B)
  (hf : forall a, f a = f' a) (hb : forall i, b i = b' i) (P : mpoly k n)
  : mpoly_eval k f b P = mpoly_eval k f' b' P.
Proof.
  refine (mpoly_eval_unique k f' b' (mpoly_eval k f b) _ _ P).
  - intros a. exact (mpoly_eval_const k f b a @ hf a).
  - intros i. exact (mpoly_eval_var k f b i @ hb i).
Qed.

(** A ring homomorphism [h] after an evaluation is the evaluation along
    [h ∘ f] at [h ∘ b]. *)
Lemma mpoly_eval_natural (k : CommutativeRing) {B C : Type} `{IsCommutativeRing B}
  `{IsCommutativeRing C} (f : k -> B) `{!IsRingHom f} (h : B -> C) `{!IsRingHom h}
  {n : nat} (b : Fin n -> B) (P : mpoly k n)
  : h (mpoly_eval k f b P) = mpoly_eval k (h o f) (fun i => h (b i)) P.
Proof.
  refine (mpoly_eval_unique k (h o f) (fun i => h (b i)) (h o mpoly_eval k f b) _ _ P).
  - intros a. exact (ap h (mpoly_eval_const k f b a)).
  - intros i. exact (ap h (mpoly_eval_var k f b i)).
Qed.

(** Evaluating at the constants and the variables is the identity. *)
Lemma mpoly_eval_eta (k : CommutativeRing) {n : nat} (P : mpoly k n)
  : mpoly_eval k (mpoly_const k n) (mpoly_var k n) P = P.
Proof.
  exact (mpoly_eval_unique k (mpoly_const k n) (mpoly_var k n) idmap
           (fun _ => idpath) (fun _ => idpath) P)^.
Qed.

(** * 2. Change of coefficients and renaming *)

(** Change of coefficients along [phi : k -> k']. *)
Definition mpoly_map {k k' : CommutativeRing} (phi : k -> k') `{!IsRingHom phi} (n : nat)
  : mpoly k n -> mpoly k' n
  := mpoly_eval k (mpoly_const k' n o phi) (mpoly_var k' n).

Global Instance isringhom_mpoly_map {k k' : CommutativeRing} (phi : k -> k')
  `{!IsRingHom phi} (n : nat) : IsRingHom (mpoly_map phi n) := _.

Example mpoly_map_zero {k k' : CommutativeRing} (phi : k -> k') `{!IsRingHom phi}
  (a : k) : mpoly_map phi 0 a = phi a := idpath.

Lemma mpoly_map_const {k k' : CommutativeRing} (phi : k -> k') `{!IsRingHom phi}
  (n : nat) (a : k) : mpoly_map phi n (mpoly_const k n a) = mpoly_const k' n (phi a).
Proof. exact (mpoly_eval_const k _ _ a). Qed.

Lemma mpoly_eval_map {k k' : CommutativeRing} (phi : k -> k') `{!IsRingHom phi}
  {B : Type} `{IsCommutativeRing B} (f : k' -> B) `{!IsRingHom f} {n : nat}
  (b : Fin n -> B) (P : mpoly k n)
  : mpoly_eval k' f b (mpoly_map phi n P) = mpoly_eval k (f o phi) b P.
Proof.
  refine (mpoly_eval_unique k (f o phi) b (mpoly_eval k' f b o mpoly_map phi n) _ _ P).
  - intros a. cbn. rewrite mpoly_map_const. exact (mpoly_eval_const k' f b (phi a)).
  - intros i. unfold mpoly_map. cbn. rewrite (mpoly_eval_var k _ _ i).
    exact (mpoly_eval_var k' f b i).
Qed.

(** Renaming of variables along [s : Fin n -> Fin n']. *)
Definition mpoly_rename (k : CommutativeRing) {n n' : nat} (s : Fin n -> Fin n')
  : mpoly k n -> mpoly k n'
  := mpoly_eval k (mpoly_const k n') (fun i => mpoly_var k n' (s i)).

Global Instance isringhom_mpoly_rename (k : CommutativeRing) {n n' : nat} (s : Fin n -> Fin n')
  : IsRingHom (mpoly_rename k s) := _.

Example mpoly_rename_zero (k : CommutativeRing) {n' : nat} (s : Fin 0 -> Fin n') (a : k)
  : mpoly_rename k s a = mpoly_const k n' a := idpath.

Lemma mpoly_eval_rename (k : CommutativeRing) {B : Type} `{IsCommutativeRing B}
  (f : k -> B) `{!IsRingHom f} {n n' : nat} (s : Fin n -> Fin n') (b : Fin n' -> B)
  (P : mpoly k n)
  : mpoly_eval k f b (mpoly_rename k s P) = mpoly_eval k f (fun i => b (s i)) P.
Proof.
  refine (mpoly_eval_unique k f (fun i => b (s i)) (mpoly_eval k f b o mpoly_rename k s)
            _ _ P).
  - intros a. unfold mpoly_rename. cbn. rewrite (mpoly_eval_const k _ _ a).
    exact (mpoly_eval_const k f b a).
  - intros i. unfold mpoly_rename. cbn. rewrite (mpoly_eval_var k _ _ i).
    exact (mpoly_eval_var k f b (s i)).
Qed.

(** * 3. Over the integers *)

(** The integers, as a bundled commutative ring. *)
Definition int_cring : CommutativeRing := Build_CommutativeRing Int _ _ _ _ _ _.

Example int_cring_carrier : cring_carrier int_cring = Int := idpath.

Example mpoly_int_set (n : nat) : Set := mpoly int_cring n.

(** Out of [mpoly int_cring n], a ring homomorphism is determined by its
    values on the variables. *)
Lemma mpoly_int_hom_ext {B : Type} `{IsCommutativeRing B} {n : nat}
  (g g' : mpoly int_cring n -> B) `{!IsRingHom g} `{!IsRingHom g'}
  (hv : forall i, g (mpoly_var int_cring n i) = g' (mpoly_var int_cring n i))
  (P : mpoly int_cring n) : g P = g' P.
Proof.
  refine (mpoly_hom_ext int_cring g g' _ hv P).
  intros a. exact (ringhom_int_agree (g o mpoly_const int_cring n)
                     (g' o mpoly_const int_cring n) a).
Qed.
