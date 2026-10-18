(** Cyclic groups. Multiplication by [n] is a homomorphism of the
    additive group of the integers, so its image, the multiples of [n],
    is a subgroup, normal since the integers are abelian. The cyclic
    group [ℤ / n] is the quotient; the class of [n] is the unit, and
    every element is a power of the class of [1]. A group element [g]
    with [g ^ n = e] gives a homomorphism [ℤ / n -> G] sending the class
    of [1] to [g], through [g ^ (n k) = (g ^ n) ^ k].

    Re-proved from Coq-HoTT Algebra.AbGroups.Cyclic ([cyclic],
    [cyclic_in]) and Algebra.AbGroups.Z ([abgroup_Z]) onto the Quince
    tower: the integers of Numbers/Int, the cyclic group as the quotient
    by the image of multiplication rather than as a cokernel.

    Contents:
    1. The multiples of [n]
    2. The cyclic group
    3. Maps out of the cyclic group

    Layer: Algebra.
    Dependencies: GroupHom, Subgroup, KernelImage, NormalSubgroup,
    QuotientGroup, IntPower; Numbers Int; Hierarchy Operations,
    Notations, Monoid, AlgebraStructures; HoTT Basics, Types,
    Truncations, Spaces.Int.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import GroupHom Subgroup KernelImage NormalSubgroup QuotientGroup
  IntPower.

(** * 1. The multiples of [n] *)

Definition int_mul_by (n : Int) (k : Int) : Int := int_mul n k.

Example int_mul_by_2_3 : int_mul_by 2%int 3%int = 6%int := idpath.

Global Instance isgrouphom_int_mul_by (n : Int) : IsGroupHom (A := Int) plus plus (int_mul_by n)
  := Build_IsGroupHom _ _ plus plus (int_mul_by n) (int_dist_l n).

Definition multiples (n : Int) : Int -> Type := image (int_mul_by n).

Example multiples_self (n : Int) : multiples n n := tr (1%int; int_mul_1_r n).

Global Instance issubgroup_multiples (n : Int) : IsSubgroup (A := Int) plus zero neg (multiples n)
  := issubgroup_image (int_mul_by n).

Global Instance isnormal_multiples (n : Int) : IsNormalSubgroup (A := Int) plus zero neg (multiples n)
  := isnormal_abelian (multiples n).

(** * 2. The cyclic group *)

Section Cyclic.

  Context (n : nat).

  Local Notation C := (quotient (op := plus) (inv := neg) (multiples n)).

  Definition cyclic : Group := quotient_group (op := plus) (e := zero) (inv := neg) (multiples n).

  Example cyclic_unit : group_unit cyclic = qclass (multiples n) zero := idpath.

  Definition cyclic_in : Int -> C := qclass (multiples n).

  Example cyclic_in_class (z : Int) : cyclic_in z = qclass (multiples n) z := idpath.

  Lemma cyclic_in_n : cyclic_in n = qone (op := plus) (e := zero) (inv := neg) (multiples n).
  Proof. exact (qclass_normal (multiples n) n (multiples_self n)). Qed.

  Local Notation mulC := (qmul (op := plus) (e := zero) (inv := neg) (multiples n)).
  Local Notation oneC := (qone (op := plus) (e := zero) (inv := neg) (multiples n)).
  Local Notation invC := (qinv (op := plus) (e := zero) (inv := neg) (multiples n)).

  Lemma cyclic_in_pow (z : Int) : cyclic_in z = pow (op := mulC) (e := oneC) (cyclic_in 1%int) z.
  Proof. exact (pow_unique (inv := invC) (cyclic_in 1%int) cyclic_in idpath z). Qed.

  Theorem cyclic_generated (q : C)
    : merely {z : Int & q = pow (op := mulC) (e := oneC) (cyclic_in 1%int) z}.
  Proof.
    pose proof (@center _ (issurj_qclass (op := plus) (inv := neg) (multiples n) q)) as h.
    strip_truncations. destruct h as [z p]. exact (tr (z; p^ @ cyclic_in_pow z)).
  Qed.

End Cyclic.

(** * 3. Maps out of the cyclic group *)

Section CyclicRec.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  Lemma pow_mul (g : A) (m k : Int) : pow g (int_mul m k) = pow (pow g m) k.
  Proof.
    refine (pow_unique (inv := inv) (pow g m) (fun j => pow g (int_mul_by m j)) _ k).
    exact (ap (pow g) (int_mul_1_r m)).
  Qed.

  Lemma pow_unit (k : Int) : pow e k = e.
  Proof.
    symmetry. refine (pow_unique (inv := inv) e (fun _ => e) idpath k).
    exact (Build_IsGroupHom _ _ _ _ _ (fun _ _ => (monoid_unit_l e)^)).
  Qed.

  Context (n : nat) (g : A) (gn : pow g n = e).

  Definition cyclic_rec : quotient (op := plus) (inv := neg) (multiples n) -> A
    := quotient_rec (e := zero) (multiples n) (pow g)
         (fun z m => ltac:(strip_truncations; destruct m as [k p]; destruct p;
                           exact (pow_mul g n k @ ap (fun w => pow w k) gn @ pow_unit k))).

  Example cyclic_rec_class (z : Int) : cyclic_rec (cyclic_in n z) = pow g z := idpath.

  Lemma cyclic_rec_one : cyclic_rec (cyclic_in n 1%int) = g.
  Proof. exact (pow_one g). Qed.

End CyclicRec.
