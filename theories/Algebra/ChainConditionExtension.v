(** Chain conditions pass up a simple quotient. Let the whole of a left
    module [M] cover a submodule [N], so that [M / N] is simple
    ([SimpleModule]). Under Univalence and [ExcludedMiddle], a strict
    inclusion [P < Q] of submodules of [M] either restricts to a strict
    inclusion of submodules of the module [N] ([SubmoduleRestrict]), or
    restricts to an equality with [P ≤ N] and not [Q ≤ N]
    ([lt_submodules_split]): when both lie below [N] they are pushed
    back from their restrictions, and when [P] does not, [P + N] is the
    whole module, and [P ≤ Q] with equal restrictions and equal sums
    with [N] gives [P = Q]. A relation that splits so, into a
    well-founded one and two levels, is well-founded
    ([iswellfounded_two_level]), so a Noetherian, or Artinian, module
    [N] makes [M] Noetherian, or Artinian
    ([isnoetherian_of_covers], [isartinian_of_covers]).

    Original; the statements are the extension case of Mathlib's
    [isNoetherian_iff_submodule_quotient]
    (RingTheory/Noetherian/Basic.lean, line 213) and
    [isArtinian_iff_submodule_quotient] (RingTheory/Artinian/Module.lean,
    line 231), at commit [56a00585], for a simple quotient; Mathlib
    proves them through exact sequences of submodule lattices. The two
    levels here are a different proof; nothing is copied.

    Contents:
    1. Two-level well-foundedness
    2. Splitting a strict inclusion
    3. Chain conditions

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring Orders Lattice
  LatticeOfOrder.
From Quince.OrderTheory Require Import WellFounded.
From Quince.Algebra Require Import Subgroup Module Submodule SubmoduleLattice
  ModuleCompositionExists SubmoduleRestrict.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.

#[local] Instance issubmodule_sm_pr1 {R : Type} `{IsRing R} {M : Type}
  `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M} (P : Submodules (R := R) (M := M))
  : IsSubmodule (R := R) P.1 := P.2.

(** * 1. Two-level well-foundedness *)

Section TwoLevel.
  Context {A B : Type} (RA : Relation A) (RB : Relation B) (f : A -> B) (L : A -> Type)
    (split : forall a a', RA a a' -> RB (f a) (f a') + ((f a = f a') * L a * ~ L a')).

  (** Every [a] over an accessible [b] is accessible. *)
  Lemma accessible_two_level (b : B) (hb : Accessible RB b)
    : forall a, f a = b -> Accessible RA a.
  Proof.
    induction hb as [b _ IH].
    assert (lower : forall a, f a = b -> L a -> Accessible RA a).
    { intros a p la. apply acc. intros a0 r.
      destruct (split a0 a r) as [rb | [[_ _] nla]].
      - destruct p. exact (IH (f a0) rb a0 idpath).
      - elim (nla la). }
    intros a p. apply acc. intros a0 r.
    destruct (split a0 a r) as [rb | [[e la0] _]].
    - destruct p. exact (IH (f a0) rb a0 idpath).
    - exact (lower a0 (e @ p) la0).
  Qed.

  Theorem iswellfounded_two_level `{!IsWellFounded RB} : IsWellFounded RA.
  Proof. intro a. exact (accessible_two_level (f a) (well_founded _) a idpath). Qed.

End TwoLevel.

Section ChainConditionExtension.
  Context `{Univalence} `{ExcludedMiddle} {R : Type} `{IsRing R} {M : Type}
    `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}.

  Local Notation SM := (Submodules (R := R) (M := M)).

  Context (N : SM) (hc : SubmoduleCovers N submodules_whole).

  Local Notation C := (submodule_carrier N.1).
  Local Notation res := (submodule_restrict N).

  (** * 2. Splitting a strict inclusion *)

  (** A submodule not below [N] has [P + N] the whole module. *)
  Lemma join_whole_of_not_below (P : SM) (n : ~ (P ≤ N)) (m : M) : (P ⊔ N).1 m.
  Proof.
    destruct (snd hc (P ⊔ N) (join_ub_r P N) (submodules_whole_greatest _)) as [p | p].
    - elim n. intros x px. exact (transport (fun Z : SM => Z.1 x) p (join_ub_l P N x px)).
    - exact (transport (fun Z : SM => Z.1 m) p^ tt).
  Qed.

  (** [P ≤ Q], the same elements in [N], and [P + N] whole: [Q ≤ P]. *)
  Lemma le_of_restrict_join (P Q : SM) (hle : P ≤ Q) (e : res P = res Q)
    (hj : forall m, (P ⊔ N).1 m) : Q ≤ P.
  Proof.
    intros q hq. pose proof (hj q) as w. revert w. apply Trunc_rec.
    intros [p [n [[pp nn] s]]].
    assert (qn : Q.1 n).
    { refine (transport Q.1 _ (subgroup_op Q.1 _ _ (subgroup_inv Q.1 _ (hle p pp)) hq)).
      rewrite <- s, (sg_assoc (op := plus)), (group_inv_l (op := plus)).
      exact (monoid_unit_l n). }
    assert (pn : P.1 n).
    { exact (transport (fun S : Submodules (R := R) (M := C) => S.1 (n; nn)) e^ qn). }
    destruct s. exact (subgroup_op P.1 _ _ pp pn).
  Qed.

  (** A strict inclusion splits: strict on [N], or across the two levels. *)
  Theorem lt_submodules_split (P Q : SM) (h : lt_submodules P Q)
    : lt_submodules (res P) (res Q) + ((res P = res Q) * (P ≤ N) * ~ (Q ≤ N)).
  Proof.
    destruct h as [hle hne].
    destruct (LEM (res P = res Q) _) as [e | ne].
    - right. destruct (LEM (P ≤ N) _) as [pn | npn].
      + refine (e, pn, _). intro qn. apply hne.
        exact ((push_restrict N P pn)^ @ ap (submodule_push N) e @ push_restrict N Q qn).
      + elim hne. apply (antisymmetry le); [exact hle |].
        exact (le_of_restrict_join P Q hle e (join_whole_of_not_below P npn)).
    - left. exact (restrict_le N P Q hle, ne).
  Qed.

  (** * 3. Chain conditions *)

  (** An Artinian module [N] under a simple quotient: [M] Artinian. *)
  Theorem isartinian_of_covers (hA : IsArtinianModule (R := R) (M := C))
    : IsArtinianModule (R := R) (M := M).
  Proof.
    exact (iswellfounded_two_level _ _ res (fun P => P ≤ N) lt_submodules_split
             (IsWellFounded0 := hA)).
  Qed.

  (** A Noetherian module [N] under a simple quotient: [M] Noetherian. *)
  Theorem isnoetherian_of_covers (hN : IsNoetherianModule (R := R) (M := C))
    : IsNoetherianModule (R := R) (M := M).
  Proof.
    refine (iswellfounded_two_level _ (fun S T => lt_submodules T S) res
              (fun P => ~ (P ≤ N)) _ (IsWellFounded0 := hN)).
    intros P Q h. destruct (lt_submodules_split Q P h) as [l | [[e qn] npn]].
    - left. exact l.
    - right. exact (e^, npn, fun nq => nq qn).
  Qed.

End ChainConditionExtension.
