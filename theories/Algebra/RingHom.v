(** Ring homomorphisms. A ring homomorphism preserves addition,
    multiplication and one. It is a homomorphism of the additive
    groups, so it preserves zero and negation, and it preserves
    powers by Hierarchy/Power's npow_map, and finite sums. Identities and
    composites are ring homomorphisms, and so is the inverse of a
    bijective one. Being a ring homomorphism into a set is a
    proposition under Funext.

    Re-proved from Coq-HoTT Algebra.Rings.Ring ([RingHomomorphism],
    [rng_homo_id], [rng_homo_compose], [grp_homo_rng_homo],
    [rng_iso_inverse]; the module names no author) onto the Quince
    tower: a class over the operation classes rather than a record of
    bundled rings. [ringhom_sum_range] is original.

    Contents:
    1. Ring homomorphisms
    2. Zero, negation, finite sums and powers
    3. Identities, composites and inverses

    Layer: Algebra.
    Dependencies: GroupHom; Numbers Int; Hierarchy Operations,
    Notations, Monoid, Ring, Power, RangeSum; HoTT Basics, Types, Spaces.Int.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Power RangeSum.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import GroupHom.

Local Open Scope hierarchy_scope.

(** * 1. Ring homomorphisms *)

Class IsRingHom {A B : Type} `{Plus A, Mult A, One A} `{Plus B, Mult B, One B} (f : A -> B) := {
  ringhom_plus : forall x y : A, f (x + y) = f x + f y ;
  ringhom_mult : forall x y : A, f (x * y) = f x * f y ;
  ringhom_one : f 1 = 1 }.

Arguments ringhom_plus {A B _ _ _ _ _ _} f {_} x y.
Arguments ringhom_mult {A B _ _ _ _ _ _} f {_} x y.
Arguments ringhom_one {A B _ _ _ _ _ _} f {_}.

Global Instance ishprop_isringhom `{Funext} {A B : Type} `{Plus A, Mult A, One A}
  `{Plus B, Mult B, One B} `{IsHSet B} (f : A -> B) : IsHProp (IsRingHom f).
Proof.
  apply hprop_allpath. intros [p m u] [p' m' u'].
  destruct (path_ishprop p p'), (path_ishprop m m'), (path_ishprop u u'). reflexivity.
Qed.

Global Instance isgrouphom_ringhom {A B : Type} `{Plus A, Mult A, One A} `{Plus B, Mult B, One B}
  (f : A -> B) `{!IsRingHom f} : IsGroupHom (A := A) (B := B) plus plus f
  := Build_IsGroupHom _ _ plus plus f (ringhom_plus f).

(** * 2. Zero, negation, finite sums and powers *)

Section ZeroNeg.

  Context {A B : Type} `{IsRing A} `{IsRing B} (f : A -> B) `{!IsRingHom f}.

  Lemma ringhom_zero : f 0 = 0.
  Proof. exact (grouphom_unit (opA := plus) (eA := zero) (invA := neg) (invB := neg) f). Qed.

  Lemma ringhom_neg (x : A) : f (- x) = - f x.
  Proof. exact (grouphom_inv (opA := plus) (eA := zero) (eB := zero) f x). Qed.

  Lemma ringhom_sum_range (u : nat -> A) (n : nat)
    : f (sum_range u n) = sum_range (fun i => f (u i)) n.
  Proof.
    induction n as [| n IH].
    - exact ringhom_zero.
    - exact (ringhom_plus f _ _ @ ap (fun w => w + f (u n)) IH).
  Qed.

End ZeroNeg.

Lemma ringhom_npow {A B : Type} `{Plus A, Mult A, One A} `{Plus B, Mult B, One B}
  (f : A -> B) `{!IsRingHom f} (x : A) (n : nat) : f (npow x n) = npow (f x) n.
Proof. exact (npow_map f (ringhom_mult f) (ringhom_one f) x n). Qed.

(** * 3. Identities, composites and inverses *)

Global Instance isringhom_id {A : Type} `{Plus A, Mult A, One A} : IsRingHom (A := A) idmap
  := Build_IsRingHom A A _ _ _ _ _ _ idmap (fun _ _ => idpath) (fun _ _ => idpath) idpath.

Global Instance isringhom_compose {A B C : Type} `{Plus A, Mult A, One A}
  `{Plus B, Mult B, One B} `{Plus C, Mult C, One C} (f : A -> B) (g : B -> C)
  `{!IsRingHom f} `{!IsRingHom g} : IsRingHom (g o f).
Proof.
  constructor.
  - intros x y. exact (ap g (ringhom_plus f x y) @ ringhom_plus g _ _).
  - intros x y. exact (ap g (ringhom_mult f x y) @ ringhom_mult g _ _).
  - exact (ap g (ringhom_one f) @ ringhom_one g).
Qed.

Definition isringhom_inverse {A B : Type} `{Plus A, Mult A, One A} `{Plus B, Mult B, One B}
  (f : A -> B) `{!IsRingHom f} `{!IsEquiv f} : IsRingHom f^-1.
Proof.
  constructor.
  - intros x y. apply (equiv_inj f).
    refine (eisretr f _ @ _ @ (ringhom_plus f _ _)^). exact (ap011 plus (eisretr f x)^ (eisretr f y)^).
  - intros x y. apply (equiv_inj f).
    refine (eisretr f _ @ _ @ (ringhom_mult f _ _)^). exact (ap011 mult (eisretr f x)^ (eisretr f y)^).
  - apply (equiv_inj f). exact (eisretr f _ @ (ringhom_one f)^).
Qed.

Example isringhom_id_int : IsRingHom (A := Int) idmap := _.

Example ringhom_one_int : ringhom_one (A := Int) idmap = idpath := idpath.

Example ringhom_npow_id_int (x : Int) : idmap (npow x 2) = npow x 2 := ringhom_npow idmap x 2.
