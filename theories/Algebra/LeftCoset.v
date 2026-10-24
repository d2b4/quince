(** Left cosets. For any subgroup [H], not necessarily normal, the left
    coset space [G / H] is the kernel's set quotient of the coset
    relation [x ~ y := H (x⁻¹ · y)]; the class of [x] is the coset
    [x H]. The members of the class of [x] correspond to the elements of
    [H] by [y ↦ x⁻¹ · y], with inverse [h ↦ x · h]. When the group and
    the subgroup are finite, membership in [H] is decidable, so the
    coset relation is, and under Univalence the coset space is finite;
    its cardinality is the index of [H].

    Re-proved from Coq-HoTT Algebra.Groups.QuotientGroup ([LeftCoset],
    [finite_leftcoset], [subgroup_index]) and Algebra.Groups.Subgroup
    ([equiv_sigma_in_cosetL_subgroup]) onto the Quince tower: the coset
    relation of a subgroup predicate over explicit operations.

    Contents:
    1. The coset space
    2. Each class is equivalent to the subgroup
    3. Finiteness and the index

    Layer: Algebra.
    Dependencies: Subgroup, NormalSubgroup; Hierarchy Operations,
    Notations, Monoid, AlgebraStructures; Combinatorics FiniteTypes;
    HoTT Basics, Types, Truncations, Colimits.Quotient.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Algebra Require Import Subgroup NormalSubgroup.

Section LeftCoset.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    (H : A -> Type) `{!IsSubgroup op e inv H}.

  Local Notation R := (coset (op := op) (inv := inv) H).

  (** * 1. The coset space *)

  Definition left_cosets : Type := Quotient R.

  Definition lcoset (x : A) : left_cosets := class_of R x.

  Lemma lcoset_path (x y : A) : H (op (inv x) y) -> lcoset x = lcoset y.
  Proof. exact (qglue (R := R)). Qed.

  Lemma lcoset_op (x h : A) : H h -> lcoset (op x h) = lcoset x.
  Proof.
    intro ph. apply lcoset_path. apply (subgroup_inv H) in ph.
    refine (transport H _ ph). group_paths op e inv.
  Qed.

  (** * 2. Each class is equivalent to the subgroup *)

  Definition coset_to_subgroup (x : A) (u : {y : A & R x y}) : subgroup_carrier H
    := (op (inv x) u.1; u.2).

  Definition subgroup_to_coset (x : A) (h : subgroup_carrier H) : {y : A & R x y}.
  Proof.
    refine (op x h.1; transport H _ h.2). unfold coset. group_paths op e inv.
  Defined. (* data: its value is computed with *)

  Definition equiv_coset_subgroup (x : A) : {y : A & R x y} <~> subgroup_carrier H.
  Proof.
    srapply (equiv_adjointify (coset_to_subgroup x) (subgroup_to_coset x)).
    - intro h. apply path_sigma_hprop. cbn. group_paths op e inv.
    - intro u. apply path_sigma_hprop. cbn. group_paths op e inv.
  Defined. (* data: its value is computed with *)

  Example equiv_coset_subgroup_unit
    : (equiv_coset_subgroup e (e; coset_refl (op := op) H e)).1 = op (inv e) e := idpath.

  (** * 3. Finiteness and the index *)

  Context `{Univalence} `{!Finite A} `{!Finite (subgroup_carrier H)}.

  Global Instance decidable_subgroup (x : A) : Decidable (H x)
    := detachable_finite_subset H x.

  Global Instance finite_left_cosets : Finite left_cosets.
  Proof. rapply finite_quotient. Defined. (* data: an instance whose fields are computed with *)

  Definition index : nat := fcard left_cosets.

  Example index_unfold : index = fcard left_cosets := idpath.

  Lemma fcard_class (x : A) : fcard {y : A & in_class R (lcoset x) y} = fcard (subgroup_carrier H).
  Proof. exact (fcard_equiv' (equiv_coset_subgroup x)). Qed.

End LeftCoset.

Example lcoset_whole_xorb (x y : Bool)
  : lcoset (op := xorb) (inv := idmap) (fun _ => Unit) x
    = lcoset (op := xorb) (inv := idmap) (fun _ => Unit) y
  := lcoset_path (op := xorb) (inv := idmap) (fun _ => Unit) x y tt.
