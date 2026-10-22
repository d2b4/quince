(** The integers as the initial ring. [of_int] of Numbers/OfInt is a
    ring homomorphism from [Int] into every ring, and the only one:
    a ring homomorphism is a homomorphism of the additive groups
    sending [1] to [1], and IntPower's [pow_unique] says there is one
    such. A ring homomorphism fixes [of_nat n] and [of_int z]. The
    integer multiples of an element [r], its powers in the additive
    group, are [of_int z * r] and [r * of_int z].

    Re-proved from Coq-HoTT Algebra.Rings.Z ([rng_int_mult],
    [rng_int_mult_dist_r], [rng_int_mult_dist_l], [rng_homo_int],
    [isinitial_cring_Z]; the module names no author; [ringhom_int_unique]
    and [ringhom_of_int] moved here from RationalsLocalization.v,
    where Mathlib's [eq_intCast] gave the statement) onto the Quince
    tower: initiality is uniqueness among the maps with [IsRingHom],
    not a statement in a wild category of bundled rings, and the
    integers' map is [of_int], which Numbers/OfInt defines by the sign.

    Contents:
    1. [of_int] is a ring homomorphism
    2. Integer multiples
    3. Initiality

    Layer: Algebra.
    Dependencies: RingHom, GroupHom, IntPower; Numbers Int, OfInt;
    Hierarchy Operations, Notations, Monoid, Group, Ring, OrderedRing; HoTT Basics,
    Types, Spaces.Int.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring OrderedRing.
From Quince.Numbers Require Import Int OfInt.
From Quince.Algebra Require Import GroupHom RingHom IntPower.

Local Open Scope hierarchy_scope.

(** * 1. [of_int] is a ring homomorphism *)

Global Instance isringhom_of_int {A : Type} `{IsRing A} : IsRingHom (A := Int) (of_int (A := A))
  := {| ringhom_plus := of_int_add ; ringhom_mult := of_int_mul ; ringhom_one := of_int_one |}.

(** A ring homomorphism fixes the natural numbers. *)
Lemma ringhom_of_nat {A B : Type} `{IsRing A} `{IsRing B} (f : A -> B) `{!IsRingHom f}
  (n : nat) : f (of_nat n) = of_nat n.
Proof.
  induction n as [|n IH].
  - exact (ringhom_zero f).
  - cbn. exact (ringhom_plus f _ _ @ ap011 plus (ringhom_one f) IH).
Qed.

Example of_int_three_int : of_int (A := Int) 3%int = 3%int := idpath.

(** * 2. Integer multiples *)

Section Multiples.

  Context {A : Type} `{IsRing A}.

  (** The [z]-th multiple of [r]: its power in the additive group. *)
  Definition int_mult (r : A) (z : Int) : A := pow (op := plus) (e := zero) (inv := neg) r z.

  Global Instance isgrouphom_int_mult (r : A) : IsGroupHom (A := Int) plus plus (int_mult r)
    := isgrouphom_pow r.

  Lemma int_mult_dist_r (r : A) (z : Int) : int_mult r z = of_int z * r.
  Proof.
    symmetry. srapply (pow_unique (op := plus) (inv := neg) r (fun z => of_int z * r)).
    - apply Build_IsGroupHom. intros x y.
      rewrite of_int_add. apply ring_distr_r.
    - cbn beta. rewrite of_int_one. apply monoid_unit_l.
  Qed.

  Lemma int_mult_dist_l (r : A) (z : Int) : int_mult r z = r * of_int z.
  Proof.
    symmetry. srapply (pow_unique (op := plus) (inv := neg) r (fun z => r * of_int z)).
    - apply Build_IsGroupHom. intros x y.
      rewrite of_int_add. apply ring_distr_l.
    - cbn beta. rewrite of_int_one. apply monoid_unit_r.
  Qed.

  Lemma int_mult_one (z : Int) : int_mult 1 z = of_int z.
  Proof. rewrite int_mult_dist_l. apply monoid_unit_l. Qed.

End Multiples.

Example int_mult_int_two : int_mult (A := Int) 5%int 2%int = 10%int := idpath.

(** * 3. Initiality *)

(** Every ring homomorphism out of the integers is [of_int]. *)
Theorem ringhom_int_unique {A : Type} `{IsRing A} (h : Int -> A) `{!IsRingHom h} (z : Int)
  : h z = of_int z.
Proof.
  rewrite <- int_mult_one.
  exact (pow_unique (op := plus) (inv := neg) 1 h (ringhom_one h) z).
Qed.

Corollary ringhom_int_agree {A : Type} `{IsRing A} (h k : Int -> A)
  `{!IsRingHom h} `{!IsRingHom k} (z : Int)
  : h z = k z.
Proof. exact (ringhom_int_unique h z @ (ringhom_int_unique k z)^). Qed.

(** The only ring endomorphism of the integers is the identity. *)
Corollary ringhom_int_self (h : Int -> Int) `{!IsRingHom h} (z : Int) : h z = z.
Proof. exact (ringhom_int_unique h z @ of_int_id z). Qed.

(** So a ring homomorphism fixes [of_int z]. *)
Lemma ringhom_of_int {A B : Type} `{IsRing A} `{IsRing B} (g : A -> B) `{!IsRingHom g}
  (z : Int) : g (of_int z) = of_int z.
Proof. exact (ringhom_int_unique (g o of_int) z). Qed.
