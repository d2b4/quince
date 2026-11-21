(** The free group on one generator is the integers: [Z1], the free
    group on [Unit], with generator [Z1_gen] and recursion [Z1_rec];
    the homomorphism [Z1_to_Z] sending the generator to [1] is an
    equivalence, with inverse [z ↦ Z1_gen ^ z]; hence [Z1] is abelian.

    Re-proved from Coq-HoTT Spaces.FreeInt ([Z1], [Z1_gen], [Z1_rec],
    [Z1_rec_beta], [Z1_commutative], [ab_Z1], [Z1_to_Z]) onto the
    Quince tower, over Algebra/FreeGroup's free group and IntPower's
    powers. Differences: upstream proves [Z1] commutative through its
    cyclic subgroup and the free group's universal property, with
    [Funext], and leaves as a TODO that [Z1_to_Z] is an isomorphism;
    here the isomorphism is proved first, by the uniqueness of maps out
    of [Z1] ([fg_rec_unique]) and out of [Int] ([pow_unique]), and
    commutativity is carried across it, without [Funext]. Upstream's
    [equiv_Z1_hom], [Z1_mul_nat] and [ab_Z1_projective] are
    Algebra/AbIntHom's, over the kernel's [Int].

    Contents:
    1. The free group on one generator
    2. The isomorphism with the integers
    3. The free group on one generator is abelian

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Spaces.FreeInt (`Z1`, `Z1_gen`,
    `Z1_rec`, `Z1_rec_beta`, `Z1_commutative`, `ab_Z1`, `Z1_to_Z`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 57 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import GroupHom FreeGroupWords FreeGroup IntPower.

Local Open Scope hierarchy_scope.

(** * 1. The free group on one generator *)

Definition Z1 : Group := free_group Unit.

Definition Z1_gen : fg_carrier Unit := fg_gen tt.

Definition Z1_rec {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B}
  `{!IsGroup opB eB invB} (g : B) : fg_carrier Unit -> B
  := fg_rec (opB := opB) (eB := eB) (invB := invB) (fun _ => g).

Global Instance isgrouphom_Z1_rec {B : Type} {opB : B -> B -> B} {eB : B}
  {invB : B -> B} `{!IsGroup opB eB invB} (g : B)
  : IsGroupHom fg_mul opB (Z1_rec (eB := eB) (invB := invB) g)
  := isgrouphom_fg_rec _.

Definition Z1_rec_beta {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B}
  `{!IsGroup opB eB invB} (g : B)
  : Z1_rec (eB := eB) (invB := invB) g Z1_gen = g
  := fg_rec_gen _ tt.

Example Z1_rec_gen_inv
  : Z1_rec (opB := plus) (eB := 0) (invB := neg) (3%int : Int)
      (fg_inv Z1_gen) = (-3)%int
  := idpath.

(** * 2. The isomorphism with the integers *)

(** The homomorphism sending the generator to [1]. *)
Definition Z1_to_Z : fg_carrier Unit -> Int
  := Z1_rec (opB := plus) (eB := 0) (invB := neg) 1%int.

Example Z1_to_Z_gen_gen : Z1_to_Z (fg_mul Z1_gen Z1_gen) = 2%int := idpath.

(** Its inverse, the powers of the generator. *)
Definition Z_to_Z1 : Int -> fg_carrier Unit := pow Z1_gen.

Example Z_to_Z1_neg_one : Z1_to_Z (Z_to_Z1 (-1)%int) = (-1)%int := idpath.

Lemma Z1_to_Z_to_Z1 (z : Int) : Z1_to_Z (Z_to_Z1 z) = z.
Proof.
  refine (pow_unique 1%int (Z1_to_Z o Z_to_Z1) _ z @ _).
  - exact (ap Z1_to_Z (pow_one Z1_gen) @ Z1_rec_beta _).
  - exact (pow_unique 1%int idmap idpath z)^.
Qed.

Lemma Z_to_Z1_to_Z (x : fg_carrier Unit) : Z_to_Z1 (Z1_to_Z x) = x.
Proof.
  refine (fg_rec_unique (eB := fg_unit) (invB := fg_inv) (fun _ => Z1_gen)
            (Z_to_Z1 o Z1_to_Z) _ x @ _).
  - intros []. exact (ap Z_to_Z1 (Z1_rec_beta _) @ pow_one Z1_gen).
  - exact (fg_rec_unique (eB := fg_unit) (invB := fg_inv) (fun _ => Z1_gen)
             idmap (fun 'tt => idpath) x)^.
Qed.

Global Instance isequiv_Z1_to_Z : IsEquiv Z1_to_Z
  := isequiv_adjointify Z1_to_Z Z_to_Z1 Z1_to_Z_to_Z1 Z_to_Z1_to_Z.

Definition equiv_Z1_Z : fg_carrier Unit <~> Int
  := Build_Equiv _ _ Z1_to_Z _.

(** * 3. The free group on one generator is abelian *)

Lemma Z1_commutative (x y : fg_carrier Unit) : fg_mul x y = fg_mul y x.
Proof.
  refine (ap011 fg_mul (Z_to_Z1_to_Z x)^ (Z_to_Z1_to_Z y)^ @ _
            @ ap011 fg_mul (Z_to_Z1_to_Z y) (Z_to_Z1_to_Z x)).
  exact ((pow_add Z1_gen _ _)^ @ ap Z_to_Z1 (abgroup_comm (A := Int) _ _)
           @ pow_add Z1_gen _ _).
Qed.

Global Instance isabgroup_Z1 : IsAbGroup (@fg_mul Unit) fg_unit fg_inv
  := Build_IsAbGroup _ _ _ _ _ Z1_commutative.

Definition ab_Z1 : AbGroup := Build_AbGroup _ _ _ _ isabgroup_Z1.
