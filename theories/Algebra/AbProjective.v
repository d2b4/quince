(** Projective abelian groups. An abelian group [P] is projective when
    every homomorphism from [P] into [B] merely lifts along every
    surjective homomorphism [A -> B]. Equivalently every surjective
    homomorphism onto [P] merely has a homomorphic section: given that,
    a map [f : P -> B] and a surjection [e : A -> B] have a pullback
    whose projection onto [P] is surjective, and the section followed by
    the other projection lifts [f]. The trivial group is projective.

    Re-proved from Coq-HoTT Algebra.AbGroups.AbProjective
    ([IsAbProjective], [iff_isabprojective_surjections_split]) onto the
    Quince tower. Differences: the class quantifies over carriers with
    explicit operations, as AbelianizationUnique's [IsAbelianization]
    does, rather than over bundled abelian groups in one universe; the
    pullback is GroupPullback's, its projection surjective by
    AbPullback's [issurj_grp_pullback_pr1]; [isabprojective_unit] is
    new.

    Contents:
    1. Projective abelian groups
    2. Split surjections
    3. The trivial group

    Layer: Algebra.
    Dependencies: GroupHom, AbHom, Subgroup, Biproduct, GroupPullback,
    AbPullback; Hierarchy Operations, Notations, Monoid, Group,
    AlgebraStructures; HoTT Basics, Types, Truncations.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom AbHom Subgroup Biproduct GroupPullback AbPullback.

(** * 1. Projective abelian groups *)

Class IsAbProjective {P : Type} (opP : P -> P -> P) :=
  isabprojective : forall (A B : Type) (opA : A -> A -> A) (eA : A) (invA : A -> A)
    (opB : B -> B -> B) (eB : B) (invB : B -> B)
    `{!IsAbGroup opA eA invA} `{!IsAbGroup opB eB invB}
    (e : A -> B) `{!IsGroupHom opA opB e} (f : P -> B) `{!IsGroupHom opP opB f},
    IsSurjection e -> merely {l : hom_carrier (opA := opP) (opB := opA) & forall x, e (l.1 x) = f x}.

(** * 2. Split surjections *)

Section Split.

  Context {P : Type} {opP : P -> P -> P} {eP : P} {invP : P -> P} `{!IsAbGroup opP eP invP}.

  (** Every surjective homomorphism onto [P] merely has a homomorphic
      section. *)
  Definition SurjectionsSplit : Type
    := forall (A : Type) (opA : A -> A -> A) (eA : A) (invA : A -> A) (_ : IsAbGroup opA eA invA)
         (p : A -> P) (_ : IsGroupHom opA opP p),
         IsSurjection p -> merely {s : hom_carrier (opA := opP) (opB := opA) & forall x, p (s.1 x) = x}.

  Example surjectionssplit_unfold
    : SurjectionsSplit
      = forall (A : Type) (opA : A -> A -> A) (eA : A) (invA : A -> A) (_ : IsAbGroup opA eA invA)
          (p : A -> P) (_ : IsGroupHom opA opP p),
          IsSurjection p -> merely {s : hom_carrier (opA := opP) (opB := opA) & forall x, p (s.1 x) = x}
    := idpath.

  Proposition iff_isabprojective_surjections_split : IsAbProjective opP <-> SurjectionsSplit.
  Proof.
    split.
    - intros pr A opA eA invA ? p ? sp. exact (pr A P opA eA invA opP eP invP _ _ p _ idmap _ sp).
    - intros sp A B opA eA invA opB eB invB ? ? e ? f ? se.
      pose proof (sp _ _ _ _ (isabgroup_grp_pullback (eB := eP) (eC := eA) f e)
                    (grp_pullback_pr1 f e) _ _) as m.
      refine (Trunc_functor (-1) _ m). intros [[s hs] q].
      refine ((grp_pullback_pr2 f e o s; isgrouphom_compose s (grp_pullback_pr2 f e)); _).
      intro x. exact ((grp_pullback_commsq f e (s x))^ @ ap f (q x)).
  Qed.

End Split.

(** * 3. The trivial group *)

Theorem isabprojective_unit : IsAbProjective (fun _ _ : Unit => tt).
Proof.
  intros A B opA eA invA opB eB invB ? ? e ? f ? _.
  refine (tr ((fun _ => eA; Build_IsGroupHom _ _ _ _ _ (fun _ _ => (monoid_unit_l eA)^)); _)).
  intros []. exact (grouphom_unit e @ (grouphom_unit (opA := fun _ _ : Unit => tt) f)^).
Qed.
