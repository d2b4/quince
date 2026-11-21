(** The lattice of submodules of a module. The submodules of a left
    module [M] over a ring, predicates with [IsSubmodule]
    ([Algebra.Submodule]), form a type [Submodules]; under Univalence
    two with the same elements are equal ([path_submodules]), so
    [Submodules] is a set and inclusion a partial order on it. The meet
    of two submodules is their intersection and the join their sum
    [P + Q], so the submodules form a lattice
    ([islatticeorder_submodules]), with least element the zero
    submodule and greatest the whole module.

    Original; the statements are Mathlib's [Submodule.completeLattice]
    restricted to binary meets and joins, with [Submodule.mem_sup] for
    the join (Algebra/Module/Submodule/Lattice.lean and
    LinearAlgebra/Span/Defs.lean, at commit [56a00585]); the proof
    follows [Algebra.SubgroupCompleteLattice]; nothing is copied.

    Contents:
    1. Submodules as a type
    2. The lattice
    3. The least and the greatest submodules

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring Orders Lattice
  LatticeOfOrder.
From Quince.Algebra Require Import Subgroup SylowSet Module Submodule.

Local Open Scope hierarchy_scope.

Section SubmoduleLattice.
  Context `{Univalence} {R : Type} `{IsRing R} {M : Type} `{Plus M, Zero M, Neg M, Scalar R M}
    `{!IsLeftModule R M}.

  (** * 1. Submodules as a type *)

  Global Instance ishprop_issubmodule (P : M -> Type) : IsHProp (IsSubmodule (R := R) P).
  Proof.
    apply hprop_allpath. intros [s1 c1] [s2 c2].
    destruct (path_ishprop s1 s2). f_ap.
    apply path_forall; intro r; apply path_forall; intro m; apply path_forall; intro p.
    apply path_ishprop.
  Qed.

  Definition Submodules : Type := {P : M -> Type & IsSubmodule (R := R) P}.

  Example submodules_at : Submodules = {P : M -> Type & IsSubmodule (R := R) P} := idpath.

  #[local] Instance issubmodule_pr1 (P : Submodules) : IsSubmodule (R := R) P.1 := P.2.

  Definition submodules_zero : Submodules := (fun m => m = 0; issubmodule_zero).

  Example submodules_zero_apply (m : M) : submodules_zero.1 m = (m = 0) := idpath.

  (** [Unit : Type] keeps the predicate in the universe of the others. *)
  Definition submodules_whole : Submodules := (fun _ => (Unit : Type); issubmodule_whole).

  Example submodules_whole_unit (m : M) : submodules_whole.1 m := tt.

  (** Two submodules with the same elements are equal. *)
  Lemma path_submodules (P Q : Submodules) (h : forall m, P.1 m <-> Q.1 m) : P = Q.
  Proof.
    destruct P as [P iP], Q as [Q iQ]. cbn in h, iP, iQ |- *.
    apply path_sigma_hprop. apply path_forall. intro m.
    exact (path_universe_uncurried (equiv_iff_hprop (fst (h m)) (snd (h m)))).
  Qed.

  Global Instance ishset_submodules : IsHSet Submodules.
  Proof.
    pose (S := fun P Q : Submodules => forall m, P.1 m <-> Q.1 m).
    assert (Reflexive S) by (intros P m; exact (idmap, idmap)).
    assert (is_mere_relation Submodules S) by (intros P Q; unfold S; exact _).
    exact (ishset_hrel_subpaths (R := S) path_submodules).
  Defined. (* data: an instance *)

  (** Inclusion. *)
  Global Instance le_submodules : Le Submodules := fun P Q => forall m, P.1 m -> Q.1 m.

  Example le_submodules_refl (P : Submodules) : P ≤ P := fun m pm => pm.

  Global Instance ispartialorder_submodules : IsPartialOrder Submodules.
  Proof.
    split. 1: split.
    - intros [P iP] [Q iQ]. cbn in iP, iQ |- *. unfold le, le_submodules. cbn. exact _.
    - intros P m pm. exact pm.
    - intros P Q S pq qs m pm. exact (qs m (pq m pm)).
    - intros P Q pq qp. apply path_submodules. intro m. exact (pq m, qp m).
  Qed.

  (** * 2. The lattice *)

  Global Instance meet_submodules : Meet Submodules
    := fun P Q => (fun m => P.1 m * Q.1 m; issubmodule_intersection P.1 Q.1)%type.

  Example meet_submodules_apply (P Q : Submodules) (m : M)
    : (P ⊓ Q).1 m = (P.1 m * Q.1 m)%type := idpath.

  (** The join is the sum, Mathlib's [Submodule.mem_sup]. *)
  Global Instance join_submodules : Join Submodules
    := fun P Q => (submodule_sum P.1 Q.1; issubmodule_sum P.1 Q.1).

  Example join_submodules_apply (P Q : Submodules) (m : M)
    : (P ⊔ Q).1 m = submodule_sum P.1 Q.1 m := idpath.

  Global Instance islatticeorder_submodules : IsLatticeOrder Submodules.
  Proof.
    split.
    - exact _.
    - intros P Q m pm. exact (fst pm).
    - intros P Q m pm. exact (snd pm).
    - intros P Q S sp sq m sm. exact (sp m sm, sq m sm).
    - intros P Q m pm. exact (tr (m; (0; (pm, subgroup_unit Q.1, monoid_unit_r m)))).
    - intros P Q m qm. exact (tr (0; (m; (subgroup_unit P.1, qm, monoid_unit_l m)))).
    - intros P Q S ps qs m pq. revert pq. apply Trunc_rec. intros [p [q [[pp qq] e]]].
      destruct e. exact (subgroup_op S.1 _ _ (ps p pp) (qs q qq)).
  Qed.

  (** * 3. The least and the greatest submodules *)

  Lemma submodules_zero_least (P : Submodules) : submodules_zero ≤ P.
  Proof. intros m p. destruct p^. exact (subgroup_unit P.1). Qed.

  Lemma submodules_whole_greatest (P : Submodules) : P ≤ submodules_whole.
  Proof. intros m _. exact tt. Qed.

End SubmoduleLattice.
