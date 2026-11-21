(** Sylow's second theorem. Let [P] be a Sylow [p]-subgroup of a finite
    group [G] and [Q] a [p]-subgroup. Acting on the cosets [G/P] by left
    multiplication, [Q] fixes as many cosets as [G/P] has, modulo [p];
    the index of [P] is prime to [p], so some coset [gP] is fixed, and
    then [g⁻¹ q g ∈ P] for every [q ∈ Q]: [Q] lies in the conjugate
    [gPg⁻¹]. So every [p]-subgroup lies in a Sylow [p]-subgroup, and when
    [Q] is Sylow too, [Q] and [gPg⁻¹] have one order and are equal: any
    two Sylow [p]-subgroups are conjugate.

    Original. The statement shapes are Mathlib's
    [IsPGroup.exists_le_sylow] and [Sylow.isPretransitive_of_finite]
    (GroupTheory.Sylow), proved here by the fixed coset rather than
    Mathlib's fixed Sylow subgroup; nothing is copied. Mathlib's hold
    for any group (the second when it has finitely many Sylow
    subgroups); here the group is finite, a Sylow subgroup is one by
    its order (Sylow.v's [IsSylow]) rather than a maximal [p]-subgroup,
    [pgroup_le_sylow] is given one Sylow subgroup [P] (Sylow.v's
    [sylow_exists] supplies one), and all is under Univalence.

    Contents:
    1. A [p]-subgroup fixes a coset
    2. [p]-subgroups lie in conjugates of [P]
    3. Sylow subgroups are conjugate

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient
  Spaces.Nat.Core.
From Quince.Combinatorics Require Import FiniteTypes NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Combinatorics Require Import ClassCount.
From Quince.Algebra Require Import Subgroup NormalSubgroup LeftCoset GroupAction
  OrbitCount PGroup SylowExtend Sylow ConjugateSubgroup.

Local Open Scope nat_scope.

Section SylowConjugate.
  Context {ua : Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} `{!Finite A} (p : Prime)
    (P : A -> Type) `{!IsSubgroup op e inv P} `{!Finite (subgroup_carrier P)} (sP : IsSylow p P).

  Local Notation C := (left_cosets (op := op) (inv := inv) P).

  Local Instance decidable_P (x : A) : Decidable (P x)
    := decidable_subgroup (op := op) (e := e) (inv := inv) P x.

  Section PSubgroup.
    Context (Q : A -> Type) `{!IsSubgroup op e inv Q} `{!Finite (subgroup_carrier Q)}
      (hQ : IsPGroup p (subgroup_carrier Q)).

    Local Notation qact := (subgroup_act Q (coset_act (e := e) P)).

    Local Instance isaction_qact : IsAction (subgroup_mul Q) (subgroup_one Q) qact
      := isaction_subgroup_act Q (coset_act (e := e) P).

    (** * 1. A [p]-subgroup fixes a coset *)

    Lemma pgroup_fixed_coset : merely {c : C & fixed qact c}.
    Proof.
      apply merely_fcard_pos.
      pose proof (fun d => sylow_index p P sP (snd (pgroup_fixed_divides qact p hQ) d)) as nd.
      revert nd. destruct (fcard {c : C & fixed qact c}) as [|k]; intro nd.
      - exact (Empty_rec (nd (nat_divides_zero_r p))).
      - exact _.
    Qed.

    (** * 2. [p]-subgroups lie in conjugates of [P] *)

    Theorem pgroup_le_conj_sylow
      : merely {g : A & forall x, Q x -> conj_subgroup (op := op) (inv := inv) g P x}.
    Proof.
      pose proof pgroup_fixed_coset as fc. strip_truncations. destruct fc as [c f]. revert c f.
      srapply Quotient_ind_hprop. intros g f. apply tr. exists g. intros x qx.
      pose proof (related_quotient_paths (coset (op := op) (inv := inv) P) _ _
                    (f (inv x; subgroup_inv Q x qx))) as r.
      unfold conj_subgroup. refine (transport P _ r). unfold coset. group_paths op e inv.
    Qed.

    (** Every [p]-subgroup lies in a Sylow [p]-subgroup. *)
    Corollary pgroup_le_sylow
      : merely {S : Sylow (op := op) (e := e) (inv := inv) p & forall x, Q x -> S.1 x}.
    Proof.
      pose proof pgroup_le_conj_sylow as c. strip_truncations. destruct c as [g sub].
      exact (tr ((conj_subgroup g P; (_; (finite_conj_subgroup g P; issylow_conj p g P sP))); sub)).
    Qed.
  End PSubgroup.

  (** * 3. Sylow subgroups are conjugate *)

  (** Sylow's second theorem. *)
  Theorem sylow_conjugate (Q : A -> Type) `{!IsSubgroup op e inv Q}
    `{!Finite (subgroup_carrier Q)} (sQ : IsSylow p Q)
    : merely {g : A & forall x, Q x <-> conj_subgroup (op := op) (inv := inv) g P x}.
  Proof.
    pose proof (pgroup_le_conj_sylow Q (sQ.1; fst sQ.2)) as c. strip_truncations.
    destruct c as [g sub]. apply tr. exists g. intro x. split. 1: exact (sub x).
    pose proof (fun y => decidable_subgroup (op := op) (e := e) (inv := inv) Q y) as dQ.
    refine (subset_fcard_eq (conj_subgroup g P) Q sub _ x).
    refine (_ @ fcard_conj_subgroup g P @ sylow_fcard_eq p P Q sP sQ @ _);
      exact (ap (fun fY => @fcard _ fY) (path_ishprop _ _)).
  Qed.
End SylowConjugate.
