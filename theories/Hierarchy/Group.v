(** Cancellation and inverse lemmas for groups given by an explicit
    operation, unit and inverse, the classes of Monoid.v.

    Re-proved from Coq-HoTT Classes.theory.groups onto the Quince tower.
    Differences: the operation, unit and inverse are explicit arguments,
    as in Monoid.v; the lemmas are the ones Ring.v and Field.v use, with
    [group_eq_of_op_inv], which in an abelian group under [plus] reads
    "[x - y = 0] gives [x = y]". The trivial group of section 3 is
    original; it moved here from Categories/Preadditive on 2026-10-22,
    so that Algebra/, which may not import Categories/, shares it.

    Contents:
    1. Cancellation [group_cancel_l], [group_cancel_r]; uniqueness and
       involutivity of inverses; the inverse of the unit and of a
       product; [group_eq_of_op_inv]; an element and its inverse
       cancelling beside a third; in an abelian group,
       [abgroup_op_inv_cancel], the inverse of a product
       [abgroup_inv_op] and the interchange laws [abgroup_interchange]
       and [abgroup_minus_interchange]
    2. Examples on [Bool] under exclusive or
    3. The trivial group on [Unit], [isabgroup_unit], and its group
       instance [isgroup_unit]

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Classes.theory.groups; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 233 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Monoid.
Local Open Scope hierarchy_scope.

(** * 1. Group lemmas *)

Section GroupLemmas.

  Context {A : Type} {op : A -> A -> A} {unit : A} {inv : A -> A}
    `{!IsGroup op unit inv}.

  Lemma group_cancel_l (x y z : A) (p : op x y = op x z) : y = z.
  Proof.
    refine ((monoid_unit_l y)^ @ _ @ monoid_unit_l z).
    refine (ap (fun w => op w y) (group_inv_l x)^ @ _
            @ ap (fun w => op w z) (group_inv_l x)).
    refine ((sg_assoc _ _ _)^ @ _ @ sg_assoc _ _ _).
    exact (ap (op (inv x)) p).
  Qed.

  Lemma group_cancel_r (x y z : A) (p : op y x = op z x) : y = z.
  Proof.
    refine ((monoid_unit_r y)^ @ _ @ monoid_unit_r z).
    refine (ap (op y) (group_inv_r x)^ @ _ @ ap (op z) (group_inv_r x)).
    refine (sg_assoc _ _ _ @ _ @ (sg_assoc _ _ _)^).
    exact (ap (fun w => op w (inv x)) p).
  Qed.

  (** A right inverse is the inverse. *)
  Lemma group_inv_unique (x y : A) (p : op x y = unit) : y = inv x.
  Proof.
    apply (group_cancel_l x). exact (p @ (group_inv_r x)^).
  Qed.

  Lemma group_inv_inv (x : A) : inv (inv x) = x.
  Proof.
    symmetry. apply group_inv_unique. exact (group_inv_l x).
  Qed.

  Lemma group_inv_unit : inv unit = unit.
  Proof.
    symmetry. apply group_inv_unique. exact (monoid_unit_l unit).
  Qed.

  Lemma group_inv_op (x y : A) : inv (op x y) = op (inv y) (inv x).
  Proof.
    symmetry. apply group_inv_unique.
    refine ((sg_assoc _ _ _)^ @ _).
    refine (ap (op x) (sg_assoc _ _ _) @ _).
    refine (ap (fun w => op x (op w (inv x))) (group_inv_r y) @ _).
    refine (ap (op x) (monoid_unit_l _) @ _).
    exact (group_inv_r x).
  Qed.

  (** [op x (inv y) = unit] gives [x = y]; in an abelian group under
      [plus], [x - y = 0] gives [x = y]. *)
  Lemma group_eq_of_op_inv (x y : A) (p : op x (inv y) = unit) : x = y.
  Proof.
    refine ((group_inv_inv x)^ @ ap inv _ @ group_inv_inv y).
    exact (group_inv_unique x (inv y) p)^.
  Qed.

  (** An element and its inverse cancel beside a third: under [plus],
      [(x + y) - y = x], [(x - y) + y = x] and [- x + (x + y) = y]. *)
  Lemma group_op_inv_cancel_r (x y : A) : op (op x y) (inv y) = x.
  Proof.
    exact ((sg_assoc _ _ _)^ @ ap (op x) (group_inv_r y) @ monoid_unit_r x).
  Qed.

  Lemma group_inv_op_cancel_r (x y : A) : op (op x (inv y)) y = x.
  Proof.
    exact ((sg_assoc _ _ _)^ @ ap (op x) (group_inv_l y) @ monoid_unit_r x).
  Qed.

  Lemma group_inv_op_cancel_l (x y : A) : op (inv x) (op x y) = y.
  Proof.
    exact (sg_assoc _ _ _ @ ap (fun w => op w y) (group_inv_l x) @ monoid_unit_l y).
  Qed.

End GroupLemmas.

Section AbGroupLemmas.

  Context {A : Type} {op : A -> A -> A} {unit : A} {inv : A -> A}
    `{!IsAbGroup op unit inv}.

  (** Under [plus], [x + (y - x) = y]. *)
  Lemma abgroup_op_inv_cancel (x y : A) : op x (op y (inv x)) = y.
  Proof.
    refine (ap (op x) (abgroup_comm y (inv x)) @ sg_assoc _ _ _ @ _).
    exact (ap (fun w => op w y) (group_inv_r x) @ monoid_unit_l y).
  Qed.

  Lemma abgroup_inv_op (x y : A) : inv (op x y) = op (inv x) (inv y).
  Proof. exact (group_inv_op x y @ abgroup_comm _ _). Qed.

  Lemma abgroup_interchange (a b c d : A) : op (op a b) (op c d) = op (op a c) (op b d).
  Proof.
    exact (commonoid_interchange (IsCommutativeMonoid0 := iscommutativemonoid_isabgroup) a b c d).
  Qed.

  Lemma abgroup_minus_interchange (a b c d : A)
    : op (op a b) (inv (op c d)) = op (op a (inv c)) (op b (inv d)).
  Proof. exact (ap (op (op a b)) (abgroup_inv_op c d) @ abgroup_interchange a b (inv c) (inv d)). Qed.

End AbGroupLemmas.

(** * 2. Examples on [Bool] under exclusive or *)

(** In the two-element group, [xorb b c = false] gives [b = c]. *)
Example group_eq_of_op_inv_xorb (b c : Bool) (p : xorb b c = false) : b = c
  := group_eq_of_op_inv (IsGroup0 := abgroup_group (IsAbGroup := isabgroup_xorb)) b c p.

(** * 3. The trivial group *)

(** [Unit] under the constant operations is an abelian group, the
    trivial group. *)
Definition isabgroup_unit : IsAbGroup (fun _ _ : Unit => tt) tt (fun _ => tt).
Proof.
  repeat constructor; try exact _; intros; repeat match goal with x : Unit |- _ => destruct x end;
    reflexivity.
Defined. (* data: its value is computed with *)

Global Instance isgroup_unit : IsGroup (fun _ _ : Unit => tt) tt (fun _ => tt)
  := abgroup_group (IsAbGroup := isabgroup_unit).

Example isabgroup_unit_comm (x y : Unit)
  : abgroup_comm (IsAbGroup := isabgroup_unit) x y = idpath := idpath.
