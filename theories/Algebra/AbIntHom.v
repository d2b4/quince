(** The integers as an abelian group, free on one generator. A
    homomorphism [Z -> A] is determined by its value at [1], so
    evaluation at [1] is an isomorphism [Hom(Z, A) ≅ A], with inverse
    [a ↦ (z ↦ a ^ z)]. Hence [Z] is projective: a value at [1] lifts
    along any surjection, and so every extension of [Z] splits and
    [Ext(Z, A)] is trivial. Multiplication by an integer [n],
    [a ↦ a ^ n], is a natural endomorphism of every abelian group; on
    [Z] it is multiplication [k ↦ n k], injective when [n ≠ 0].

    Re-proved from Coq-HoTT Spaces.FreeInt ([equiv_Z1_hom],
    [Z1_mul_nat], [Z1_mul_nat_beta], [ab_Z1_projective]) and
    Algebra.AbGroups.AbelianGroup ([ab_mul], [ab_mul_natural]) onto
    the Quince tower. Differences: the integers are the kernel's [Int]
    with the group of Numbers/Int, not the free group on [Unit], and
    their universal property is IntPower's [pow_unique]; the map
    [Z -> Z] is multiplication by an integer [n], where Coq-HoTT takes
    [n : nat] and assumes the map is an embedding, so here its
    injectivity for [n ≠ 0] is proved, through [intdom_mult_cancel_l].

    Contents:
    1. The integers as an abelian group
    2. Homomorphisms out of the integers
    3. The integers are projective
    4. Multiplication by an integer

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Spaces.FreeInt (`equiv_Z1_hom`,
    `Z1_mul_nat`, `ab_Z1_projective`), with HoTT.Algebra.AbGroups.AbelianGroup
    (`ab_mul`, `ab_mul_natural`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 71 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Monoid Ring AlgebraStructures.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import GroupHom AbHom AbGroupPath IntPower Cyclic AbProjective AbExt.

(** * 1. The integers as an abelian group *)

(** In every universe, so that [Ext(Z, A)] is defined for every [A]. *)
Definition ab_int@{u} : AbGroup@{u} := Build_AbGroup@{u} Int plus zero neg isabgroup_plus_int.

Example ab_int_op (x y : Int) : abgroup_op ab_int x y = int_add x y := idpath.

(** * 2. Homomorphisms out of the integers *)

Section Hom.

  Context `{Funext} (A : AbGroup).

  Local Notation hom_int := (hom_carrier (opA := abgroup_op ab_int) (opB := abgroup_op A)).
  Local Notation powA := (pow (op := abgroup_op A) (e := abgroup_unit A) (inv := abgroup_inv A)).

  (** [a ↦ (z ↦ a ^ z)]. *)
  Definition int_hom_pow (a : A) : hom_int := (powA a; isgrouphom_pow a).

  (** A homomorphism out of the integers is the power of its value at
      [1]. *)
  Lemma int_hom_pow_eval (f : hom_int) : int_hom_pow (f.1 1%int) = f.
  Proof.
    apply path_hom. intro z.
    exact (pow_unique (f.1 1%int) f.1 (IsGroupHom0 := f.2) idpath z)^.
  Qed.

  (** Evaluation at [1] is an isomorphism [Hom(Z, A) ≅ A]. *)
  Definition ab_int_hom_iso
    : AbGroupIso (ab_hom (opA := abgroup_op ab_int) (opB := abgroup_op A) (eB := abgroup_unit A)
                    (invB := abgroup_inv A)) A.
  Proof.
    snrefine (Build_Equiv _ _ (fun f : hom_int => f.1 1%int) _; _).
    - snapply (isequiv_adjointify _ int_hom_pow).
      + exact (pow_one (inv := abgroup_inv A)).
      + exact int_hom_pow_eval.
    - constructor; intros f g. reflexivity.
  Defined. (* data: an isomorphism, computed with *)

  Lemma ab_int_hom_iso_inverse (a : A) (z : Int)
    : (abgroup_iso_inverse ab_int_hom_iso a).1 z = powA a z.
  Proof. reflexivity. Qed.

End Hom.

Example ab_int_hom_iso_apply `{Funext} (A : AbGroup)
  (f : hom_carrier (opA := abgroup_op ab_int) (opB := abgroup_op A))
  : ab_int_hom_iso A f = f.1 1%int
  := idpath.

(** * 3. The integers are projective *)

Global Instance isabprojective_int : IsAbProjective (abgroup_op ab_int).
Proof.
  intros A B opA eA invA opB eB invB ? ? e ? f ? se.
  pose proof (@center _ (se (f 1%int))) as m; strip_truncations; destruct m as [a r].
  refine (tr ((pow (op := opA) (e := eA) (inv := invA) a; isgrouphom_pow a); _)).
  intro z; cbn beta.
  refine (pow_unique (inv := invB) (f 1%int)
            (fun z => e (pow (op := opA) (e := eA) (inv := invA) a z))
            (IsGroupHom0 := isgrouphom_compose _ e) _ z @ _).
  - exact (ap e (pow_one a) @ r).
  - exact (pow_unique (f 1%int) f idpath z)^.
Qed.

(** Every extension of the integers splits. *)
Definition contr_abext_int `{Univalence} (A : AbGroup) : Contr (abext ab_int A)
  := contr_abext_projective ab_int.

(** * 4. Multiplication by an integer *)

Section Mul.

  Context {A : AbGroup}.

  (** [a ↦ a ^ n]. *)
  Definition ab_mul (n : Int) (a : A) : A
    := pow (op := abgroup_op A) (e := abgroup_unit A) (inv := abgroup_inv A) a n.

  Global Instance isgrouphom_ab_mul (n : Int)
    : IsGroupHom (abgroup_op A) (abgroup_op A) (ab_mul n).
  Proof. constructor; intros a b. exact (pow_op a b n). Qed.

End Mul.

(** Homomorphisms commute with [ab_mul]. *)
Lemma ab_mul_natural {A A' : AbGroup} (f : A -> A') `{!IsGroupHom (abgroup_op A) (abgroup_op A') f}
  (n : Int) (a : A)
  : f (ab_mul n a) = ab_mul n (f a).
Proof.
  refine (pow_unique (inv := abgroup_inv A') (f a) (fun z => f (ab_mul z a))
            (IsGroupHom0 := isgrouphom_compose _ f (IsGroupHom0 := isgrouphom_pow a)) _ n).
  exact (ap f (pow_one a)).
Qed.

Example ab_mul_int (n k : Int) : ab_mul (A := ab_int) n k = pow (op := plus) k n := idpath.

(** Multiplication by a non-zero integer is injective. *)
Lemma isinj_int_mul_by (n : Int) (nz : n <> zero) (k k' : Int)
  : int_mul_by n k = int_mul_by n k' -> k = k'.
Proof. exact (intdom_mult_cancel_l n k k' nz). Qed.
