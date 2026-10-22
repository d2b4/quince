(** Pullbacks of abelian groups. The pullback of two homomorphisms of
    abelian groups, GroupPullback's subgroup of the direct product, is
    abelian, since the operations are componentwise; its maps in and out
    are those of GroupPullback. Pulling back a surjection gives a
    surjection: if [g : C -> A] is surjective, so is the projection of
    the pullback of [f] and [g] onto [B], and symmetrically.

    Re-proved from Coq-HoTT Algebra.AbGroups.AbPullback
    ([ab_pullback_commutative], [ab_pullback], [isepistable_abgroup])
    onto the Quince tower. Differences: the stability of epimorphisms
    under pullback is stated for surjections, which needs neither
    [Univalence] nor upstream's identification of the epimorphisms of
    abelian groups with the surjections, and is proved for groups, as it
    holds there; the wild-category instances [haspullbacks_abgroup] and
    [isabepistable_abgroup] are left out.

    Contents:
    1. The pullback of abelian groups
    2. Pullbacks of surjections

    Layer: Algebra.
    Dependencies: GroupHom, Subgroup, Biproduct, GroupPullback; Hierarchy
    Operations, Notations, Monoid, Group, AlgebraStructures; HoTT
    Basics, Types, Truncations.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup Biproduct GroupPullback.

(** * 1. The pullback of abelian groups *)

Section AbPullback.

  Context {A B C : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    {opC : C -> C -> C} {eC : C} {invC : C -> C}
    `{!IsAbGroup opA eA invA} `{!IsAbGroup opB eB invB} `{!IsAbGroup opC eC invC}
    (f : B -> A) (g : C -> A) `{!IsGroupHom opB opA f} `{!IsGroupHom opC opA g}.

  Global Instance isabgroup_grp_pullback
    : IsAbGroup (grp_pullback_mul (eB := eB) (eC := eC) (invB := invB) (invC := invC) f g)
        (subgroup_one (grp_pullback_pred f g)) (subgroup_neg (grp_pullback_pred f g)).
  Proof.
    refine (Build_IsAbGroup _ _ _ _ _ _).
    intros [[b c] p] [[b' c'] p']. apply path_sigma_hprop.
    exact (path_prod' (abgroup_comm b b') (abgroup_comm c c')).
  Qed.

  Definition ab_pullback : AbGroup
    := Build_AbGroup (grp_pullback_carrier f g) _ _ _ isabgroup_grp_pullback.

  Example ab_pullback_unit_pr2 : grp_pullback_pr2 f g (abgroup_unit ab_pullback) = eC := idpath.

End AbPullback.

(** * 2. Pullbacks of surjections *)

Section Surjection.

  Context {A B C : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    {opC : C -> C -> C} {eC : C} {invC : C -> C}
    `{!IsGroup opA eA invA} `{!IsGroup opB eB invB} `{!IsGroup opC eC invC}
    (f : B -> A) (g : C -> A) `{!IsGroupHom opB opA f} `{!IsGroupHom opC opA g}.

  Global Instance issurj_grp_pullback_pr1 `{!IsSurjection g}
    : IsSurjection (grp_pullback_pr1 f g).
  Proof.
    apply BuildIsSurjection. intro b.
    refine (Trunc_functor (-1) _ (@center _ (IsSurjection0 (f b)))).
    intros [c p]. exact (((b, c); p^); idpath).
  Qed.

  Global Instance issurj_grp_pullback_pr2 `{!IsSurjection f}
    : IsSurjection (grp_pullback_pr2 f g).
  Proof.
    apply BuildIsSurjection. intro c.
    refine (Trunc_functor (-1) _ (@center _ (IsSurjection0 (g c)))).
    intros [b p]. exact (((b, c); p); idpath).
  Qed.

End Surjection.
