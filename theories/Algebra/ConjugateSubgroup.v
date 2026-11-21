(** Conjugate subgroups. For a subgroup [P] and an element [g], the
    conjugate [gPg⁻¹] holds at [x] when [g⁻¹ x g] is in [P]. It is a
    subgroup, and [x ↦ g⁻¹ x g] matches its elements with those of [P],
    so for a finite group it has as many elements as [P]. Hence a
    conjugate of a Sylow [p]-subgroup is Sylow. Any two Sylow
    [p]-subgroups have the same order: a power [pⁿ] that is the order of
    a subgroup divides [|G|] by Lagrange's theorem, so it is no larger
    than the largest such power.

    Original. The statement shapes are Mathlib's
    [Subgroup.pointwiseMulAction], [Subgroup.map] along [MulAut.conj],
    and [Subgroup.equivSMul] as a bijection of carriers, not an
    isomorphism (Algebra.Group.Subgroup.Pointwise),
    [Sylow.pointwiseMulAction] (GroupTheory.Sylow), a conjugate of a
    Sylow subgroup Sylow, and of [Sylow.card_eq_multiplicity] only its
    consequence that two Sylow subgroups have one order; nothing is
    copied. A Sylow subgroup is one by its order, Sylow.v's [IsSylow],
    where Mathlib's is a maximal [p]-subgroup, and sections 2 and 3
    are under Univalence.

    Contents:
    1. The conjugate of a subgroup
    2. Conjugates of Sylow subgroups
    3. Sylow subgroups have one order

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import FiniteTypes NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Algebra Require Import Subgroup NormalSubgroup LeftCoset Lagrange Sylow.

Local Open Scope nat_scope.

(** * 1. The conjugate of a subgroup *)

Section Conjugate.
  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    (g : A) (P : A -> Type) `{!IsSubgroup op e inv P}.

  (** [gPg⁻¹]. *)
  Definition conj_subgroup (x : A) : Type := P (op (inv g) (op x g)).

  Global Instance issubgroup_conj : IsSubgroup op e inv conj_subgroup.
  Proof.
    srefine (Build_IsSubgroup A op e inv conj_subgroup _ _ _ _); unfold conj_subgroup.
    - refine (transport P _ (subgroup_unit P)). group_paths op e inv.
    - intros x y px py. refine (transport P _ (subgroup_op P _ _ px py)). group_paths op e inv.
    - intros x px. refine (transport P _ (subgroup_inv P _ px)). group_paths op e inv.
  Qed.

  Example conj_subgroup_apply (x : A) : conj_subgroup x = P (op (inv g) (op x g)) := idpath.

  Definition conj_by_inv_equiv : A <~> A.
  Proof.
    srapply (equiv_adjointify (fun x => op (inv g) (op x g)) (fun y => op g (op y (inv g)))).
    - intro y. group_paths op e inv.
    - intro x. group_paths op e inv.
  Defined. (* data: its value is computed with *)

  Definition equiv_conj_subgroup : subgroup_carrier conj_subgroup <~> subgroup_carrier P
    := equiv_functor_sigma_pb (Q := P) conj_by_inv_equiv.

  Example equiv_conj_subgroup_unit
    : (equiv_conj_subgroup (e; transport P (ap (op (inv g)) (monoid_unit_l g) @ group_inv_l g)^
                                 (subgroup_unit P))).1
      = op (inv g) (op e g)
    := idpath.

  (** Not an instance: the search for a [Finite] carrier would try it on every subgroup. *)
  Definition finite_conj_subgroup `{fP : Finite (subgroup_carrier P)}
    : Finite (subgroup_carrier conj_subgroup)
    := finite_equiv' _ equiv_conj_subgroup^-1 fP.

  Lemma fcard_conj_subgroup `{fP : Finite (subgroup_carrier P)}
    : @fcard _ finite_conj_subgroup = fcard (subgroup_carrier P).
  Proof. exact (fcard_equiv' equiv_conj_subgroup). Qed.
End Conjugate.

Section SylowConj.
  Context {ua : Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} `{!Finite A} (p : Prime).

  (** * 2. Conjugates of Sylow subgroups *)

  Lemma issylow_conj (g : A) (P : A -> Type) `{!IsSubgroup op e inv P}
    `{!Finite (subgroup_carrier P)} (s : IsSylow p P)
    : @IsSylow A _ p (conj_subgroup (op := op) (inv := inv) g P) (finite_conj_subgroup g P).
  Proof. exact (s.1; (fcard_conj_subgroup g P @ fst s.2, snd s.2)). Qed.

  (** * 3. Sylow subgroups have one order *)

  Lemma nat_pow_divides_le (q a b : nat) (l : a <= b) : (nat_pow q a | nat_pow q b).
  Proof.
    induction l as [|b l IH].
    - exact (nat_divides_refl _).
    - exact (nat_divides_trans IH (nat_divides_mul_r' _ _)).
  Qed.

  Lemma sylow_exponent_le (P Q : A -> Type) `{!IsSubgroup op e inv P}
    `{!Finite (subgroup_carrier P)} `{!IsSubgroup op e inv Q} `{!Finite (subgroup_carrier Q)}
    (sP : IsSylow p P) (sQ : IsSylow p Q) : sQ.1 <= sP.1.
  Proof.
    apply leq_iff_not_gt. intro l. apply (snd sP.2).
    refine (nat_divides_trans (nat_pow_divides_le p _ _ l) _).
    rewrite <- (fst sQ.2). exact (divides_fcard_subgroup (op := op) (e := e) (inv := inv) Q).
  Qed.

  Theorem sylow_fcard_eq (P Q : A -> Type) `{!IsSubgroup op e inv P}
    `{!Finite (subgroup_carrier P)} `{!IsSubgroup op e inv Q} `{!Finite (subgroup_carrier Q)}
    (sP : IsSylow p P) (sQ : IsSylow p Q)
    : fcard (subgroup_carrier P) = fcard (subgroup_carrier Q).
  Proof.
    refine (fst sP.2 @ ap (nat_pow p) _ @ (fst sQ.2)^).
    exact (leq_antisym (sylow_exponent_le Q P sQ sP) (sylow_exponent_le P Q sP sQ)).
  Qed.
End SylowConj.
