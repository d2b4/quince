(** A [p]-subgroup that normalises a Sylow [p]-subgroup lies in it. Let
    [Q] be a Sylow [p]-subgroup of a finite group [G] and [P] a
    [p]-subgroup inside the normaliser [N(Q)]. On the cosets [G/Q], [Q]
    fixes as many cosets as there are, modulo [p], and their number,
    the index of [Q], is prime to [p]; so the cosets [Q] fixes are prime
    to [p] in number. [P] acts on them, as [P] normalises [Q], and so
    fixes one, [gQ]. That [Q] fixes [gQ] puts [g] in [N(Q)]; that [P]
    fixes it gives [g⁻¹ x g ∈ Q] for [x ∈ P], so [x ∈ Q].

    Original. The statement is the content of Mathlib's
    [IsPGroup.inf_normalizer_sylow] and [IsPGroup.sylow_mem_fixedPoints_iff]
    (GroupTheory.Sylow), proved here by the fixed coset rather than
    Mathlib's product of [P] and [Q]; nothing is copied. Of
    [inf_normalizer_sylow], [P ⊓ N(Q) = P ⊓ Q], it is the case [P]
    inside [N(Q)]; of [sylow_mem_fixedPoints_iff], [P] fixes [Q]
    exactly when [P ≤ Q], it is the forward direction, with fixing
    [Q] read as lying in [N(Q)]. The group is finite, [Q] Sylow by its
    order (Sylow.v's [IsSylow]) rather than a maximal [p]-subgroup, and
    all is under Univalence.

    Contents:
    1. [P] acts on the cosets [Q] fixes
    2. [P] lies in [Q]

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient
  Spaces.Nat.Core.
From Quince.Combinatorics Require Import FiniteTypes NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Combinatorics Require Import ClassCount.
From Quince.Algebra Require Import Subgroup NormalSubgroup LeftCoset GroupAction
  NormalClosure OrbitCount PGroup SylowExtend Sylow Normaliser.

Local Open Scope nat_scope.

Section Normalising.
  Context {ua : Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} `{!Finite A} (p : Prime)
    (Q : A -> Type) `{!IsSubgroup op e inv Q} `{!Finite (subgroup_carrier Q)} (sQ : IsSylow p Q)
    (P : A -> Type) `{!IsSubgroup op e inv P} `{!Finite (subgroup_carrier P)}
    (hP : IsPGroup p (subgroup_carrier P))
    (nP : forall x, P x -> normaliser (op := op) (inv := inv) Q x).

  Local Notation C := (left_cosets (op := op) (inv := inv) Q).
  Local Notation act := (coset_act (e := e) Q).
  Local Notation qact := (subgroup_act Q act).
  Local Notation F := {c : C & fixed qact c}.

  Local Instance isaction_qact : IsAction (subgroup_mul Q) (subgroup_one Q) qact
    := isaction_subgroup_act Q act.

  Local Instance decidable_Q (x : A) : Decidable (Q x)
    := decidable_subgroup (op := op) (e := e) (inv := inv) Q x.

  (** * 1. [P] acts on the cosets [Q] fixes *)

  (** For [x ∈ N(Q)] and [y ∈ Q], [x⁻¹ y x ∈ Q]. *)
  Lemma normaliser_conj_inv (x : A) (nx : normaliser (op := op) (inv := inv) Q x) (y : A)
    (qy : Q y) : Q (op (inv x) (op y x)).
  Proof.
    refine (fst (nx _) (transport Q _ qy)). unfold conj_by. group_paths op e inv.
  Qed.

  Lemma pact_fixed (u : subgroup_carrier P) (c : C) (f : fixed qact c)
    : fixed qact (act u.1 c).
  Proof.
    intros [y qy]. cbn. unfold subgroup_act. cbn.
    refine ((action_op act _ _ c)^ @ _).
    refine (ap (fun g => act g c) (_ : op y u.1 = op u.1 (op (op (inv u.1) (op y u.1)) e)) @ _).
    1: group_paths op e inv.
    refine (action_op act _ _ c @ ap (act u.1) _).
    refine (action_op act _ _ c @ ap _ (action_unit act c) @ _).
    exact (f (_; normaliser_conj_inv u.1 (nP u.1 u.2) y qy)).
  Qed.

  Definition fact (u : subgroup_carrier P) (c : F) : F := (act u.1 c.1; pact_fixed u c.1 c.2).

  Example fact_apply (u : subgroup_carrier P) (c : F) : (fact u c).1 = act u.1 c.1 := idpath.

  Local Instance isaction_fact : IsAction (subgroup_mul P) (subgroup_one P) fact.
  Proof.
    constructor.
    - exact _.
    - intro c. apply path_sigma_hprop. exact (action_unit act c.1).
    - intros u v c. apply path_sigma_hprop. exact (action_op act u.1 v.1 c.1).
  Qed.

  (** * 2. [P] lies in [Q] *)

  Lemma fixed_fixed_coset : merely {c : F & fixed fact c}.
  Proof.
    apply merely_fcard_pos.
    assert (nd : ~ (p | fcard {c : F & fixed fact c})).
    { intro d. apply (sylow_index p Q sQ).
      pose proof (pgroup_fixed_divides (op := subgroup_mul Q) (e := subgroup_one Q)
                    (inv := subgroup_neg Q) qact p (sQ.1; fst sQ.2)) as hQ.
      pose proof (pgroup_fixed_divides (op := subgroup_mul P) (e := subgroup_one P)
                    (inv := subgroup_neg P) fact p hP) as hF.
      exact (snd hQ (snd hF d)). }
    revert nd. destruct (fcard {c : F & fixed fact c}) as [|k]; intro nd.
    - exact (Empty_rec (nd (nat_divides_zero_r p))).
    - exact _.
  Qed.

  Theorem pgroup_normalising_le_sylow (x : A) (px : P x) : Q x.
  Proof.
    pose proof fixed_fixed_coset as fc. revert fc. apply Trunc_rec. intros [[c fq] fp].
    revert c fq fp. srapply Quotient_ind_hprop. intros g fq fp.
    assert (sub : forall y, Q y -> Q (op (inv g) (op y g))).
    { intros y qy.
      pose proof (related_quotient_paths (coset (op := op) (inv := inv) Q) _ _
                    (fq (inv y; subgroup_inv Q y qy))) as r.
      refine (transport Q _ r). unfold coset. group_paths op e inv. }
    pose proof (normaliser_of_sub (op := op) (inv := inv) Q g sub) as ng.
    pose proof (related_quotient_paths (coset (op := op) (inv := inv) Q) _ _
                  (ap pr1 (fp (inv x; subgroup_inv P x px)))) as r.
    refine (transport Q _ (snd (ng (op (inv g) (op x g))) (transport Q _ r))).
    - unfold conj_by. group_paths op e inv.
    - cbn. group_paths op e inv.
  Qed.
End Normalising.
