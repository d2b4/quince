(** Coequalisers of abelian groups. The coequaliser of two
    homomorphisms [f g : A -> B] into an abelian group, GroupCoeq's
    quotient of [B], is abelian, as every quotient of an abelian group
    is; its maps in and out are those of GroupCoeq. In an abelian group
    every subgroup is normal, so the normal closure of the elements
    [f a · (g a)⁻¹] is just the image of the homomorphism
    [a ↦ f a · (g a)⁻¹], and the coequaliser is the cokernel of that
    difference, upstream's definition.

    Re-proved from Coq-HoTT Algebra.AbGroups.Coequalizer ([ab_coeq],
    [ab_coeq_in], [ab_coeq_glue], [ab_coeq_rec], [ab_coeq_rec_beta_in],
    [ab_coeq_ind_hprop], [ab_coeq_ind_homotopy], [functor_ab_coeq],
    [functor_ab_coeq_compose], [functor_ab_coeq_id], [grp_iso_ab_coeq])
    onto the Quince tower. Differences: the abelian coequaliser is
    GroupCoeq's coequaliser with an abelian-group instance, not a
    second quotient beside it; upstream's cokernel of [-f + g] appears
    as [normal_closure_ab_coeq_image]; the maps in and out, induction
    and functoriality are GroupCoeq's, which hold for any groups, and
    are not restated. Upstream's [functor2_ab_coeq], that homotopic
    maps of parallel pairs induce homotopic maps, is stated neither
    here nor in GroupCoeq.

    Contents:
    1. The abelian coequaliser
    2. The relators' normal closure is an image

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbGroups.Coequalizer (`ab_coeq`,
    the cokernel of the difference); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 125 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup KernelImage NormalSubgroup QuotientGroup
  NormalClosure GroupCoeq.

Section AbCoeq.

  Context {A B : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    `{!IsGroup opA eA invA} `{!IsAbGroup opB eB invB}
    (f g : A -> B) `{!IsGroupHom opA opB f} `{!IsGroupHom opA opB g}.

  Local Notation N := (normal_closure (op := opB) (e := eB) (inv := invB) (groupcoeq_relator (opB := opB) (invB := invB) f g)).

  (** * 1. The abelian coequaliser *)

  Global Instance isabgroup_groupcoeq
    : IsAbGroup (groupcoeq_mul f g) (qone (op := opB) (e := eB) (inv := invB) N)
        (qinv (op := opB) (e := eB) (inv := invB) N)
    := isabgroup_quotient N.

  Definition ab_coeq : AbGroup
    := Build_AbGroup (groupcoeq_carrier f g) _ _ _ isabgroup_groupcoeq.

  Example ab_coeq_op : abgroup_op ab_coeq = groupcoeq_mul f g := idpath.

  (** * 2. The relators' normal closure is an image *)

  Definition ab_coeq_diff (a : A) : B := opB (f a) (invB (g a)).

  Example ab_coeq_diff_relator (a : A) : groupcoeq_relator (opB := opB) (invB := invB) f g (ab_coeq_diff a)
    := (a; idpath).

  Global Instance isgrouphom_ab_coeq_diff : IsGroupHom opA opB ab_coeq_diff.
  Proof.
    constructor. intros x y. unfold ab_coeq_diff.
    rewrite (grouphom_op f), (grouphom_op g), abgroup_inv_op.
    exact (abgroup_interchange _ _ _ _).
  Qed.

  Theorem normal_closure_ab_coeq_image (y : B) : N y <-> image ab_coeq_diff y.
  Proof.
    split.
    - apply (normal_closure_rec _ (image ab_coeq_diff) (IsNormalSubgroup0 := isnormal_abelian _)).
      intros z [a q]. exact (tr (a; q)).
    - intro m. refine (Trunc_rec _ m). intros [a q].
      exact (normal_closure_in (groupcoeq_relator (opB := opB) (invB := invB) f g) y (a; q)).
  Qed.

End AbCoeq.
