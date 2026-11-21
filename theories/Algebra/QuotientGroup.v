(** Quotient groups. For a normal subgroup [N], the quotient of the
    carrier by the coset relation, the kernel's set quotient, is a group
    under [[x] · [y] = [x · y]], with unit [[e]] and inverse
    [[x]⁻¹ = [x⁻¹]], well defined because the coset relation is
    compatible with the operations. The projection is a surjective
    homomorphism. A homomorphism [f] sending [N] to the unit factors
    through the quotient by a homomorphism, uniquely. Under Univalence
    the set quotient is effective, so [[x] = [y]] gives [N (x⁻¹ · y)],
    and the kernel of the projection is [N]. A quotient of an abelian
    group is abelian.

    Re-proved from Coq-HoTT Algebra.Groups.QuotientGroup
    ([QuotientGroup], [grp_quotient_map], [grp_quotient_rec],
    [grp_quotient_ind_hprop], [equiv_grp_quotient_ump],
    [grp_kernel_quotient_iso]) onto the Quince tower: the quotient of a
    carrier with explicit operations by the coset relation, the group
    Hierarchy's [Group] record. Upstream's equivalence
    [equiv_grp_quotient_ump] is here its parts: the map, its
    homomorphism instance and uniqueness; [grp_quotient_ind_hprop] is the
    kernel's [Quotient_ind_hprop], not restated; [grp_kernel_quotient_iso]
    is [kernel_qclass], [N] and the kernel of the projection as
    logically equivalent predicates. The abelian quotient of section 5 is
    re-proved from Algebra.AbGroups.AbelianGroup ([QuotientAbGroup]),
    for any normal subgroup, which [isnormal_abelian] gives from any
    subgroup.

    Contents:
    1. The quotient group
    2. The projection
    3. The universal property
    4. Effectiveness under Univalence
    5. Quotients of abelian groups

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Groups.QuotientGroup; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 414 upstream lines; reproved.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbGroups.AbelianGroup
    (`QuotientAbGroup`, section 5); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 333 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup NormalSubgroup.

Section QuotientGroup.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    (N : A -> Type) `{!IsNormalSubgroup op e inv N}.

  (** * 1. The quotient group *)

  Definition qrel : Relation A := coset (op := op) (inv := inv) N.

  Definition quotient : Type := Quotient qrel.

  Definition qclass (x : A) : quotient := class_of qrel x.

  Definition qmul : quotient -> quotient -> quotient
    := Quotient_rec2 qrel quotient (fun x y => qclass (op x y))
         (fun a a' b r => qglue (coset_op_l N a a' b r))
         (fun a b b' r => qglue (coset_op_r N a b b' r)).

  Definition qone : quotient := qclass e.

  Definition qinv : quotient -> quotient
    := Quotient_rec qrel quotient (fun x => qclass (inv x)) (fun a b r => qglue (coset_inv N a b r)).

  Example qmul_class (x y : A) : qmul (qclass x) (qclass y) = qclass (op x y) := idpath.

  Example qinv_class (x : A) : qinv (qclass x) = qclass (inv x) := idpath.

  Global Instance isgroup_quotient : IsGroup qmul qone qinv.
  Proof.
    snrefine (Build_IsGroup _ _ _ _ (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _).
    - exact _.
    - srapply Quotient_ind3_hprop. intros x y z. exact (ap qclass (sg_assoc x y z)).
    - srapply Quotient_ind_hprop. intro x. exact (ap qclass (monoid_unit_l x)).
    - srapply Quotient_ind_hprop. intro x. exact (ap qclass (monoid_unit_r x)).
    - srapply Quotient_ind_hprop. intro x. exact (ap qclass (group_inv_l x)).
    - srapply Quotient_ind_hprop. intro x. exact (ap qclass (group_inv_r x)).
  Qed.

  Definition quotient_group : Group := Build_Group quotient qmul qone qinv isgroup_quotient.

  Example quotient_group_unit : group_unit quotient_group = qclass e := idpath.

  (** * 2. The projection *)

  Global Instance isgrouphom_qclass : IsGroupHom op qmul qclass
    := Build_IsGroupHom _ _ op qmul qclass (fun _ _ => idpath).

  Global Instance issurj_qclass : IsSurjection qclass.
  Proof.
    apply BuildIsSurjection. srapply Quotient_ind_hprop. intro x. exact (tr (x; idpath)).
  Qed.

  Lemma qclass_normal (x : A) : N x -> qclass x = qone.
  Proof.
    intro p. apply qglue. unfold qrel, coset.
    refine (transport N _ (subgroup_inv N x p)). group_paths op e inv.
  Qed.

  (** * 3. The universal property *)

  Context {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B} `{!IsGroup opB eB invB}
    (f : A -> B) `{!IsGroupHom op opB f} (vanish : forall x, N x -> f x = eB).

  Definition quotient_rec : quotient -> B.
  Proof.
    srapply (Quotient_rec qrel B f). intros a b r.
    refine (_ @ ap f (group_cancel_inv_r (op := op) (e := e) a b)).
    refine ((monoid_unit_r (f a))^ @ _ @ (grouphom_op f a _)^).
    exact (ap (opB (f a)) (vanish _ r)^).
  Defined. (* data: its value is computed with *)

  Example quotient_rec_class (x : A) : quotient_rec (qclass x) = f x := idpath.

  Global Instance isgrouphom_quotient_rec : IsGroupHom qmul opB quotient_rec.
  Proof.
    constructor. srapply Quotient_ind2_hprop. intros x y. exact (grouphom_op f x y).
  Qed.

  Lemma quotient_rec_unique (g : quotient -> B) (h : forall x, g (qclass x) = f x)
    : forall q, g q = quotient_rec q.
  Proof. srapply Quotient_ind_hprop. exact h. Qed.

End QuotientGroup.

(** * 4. Effectiveness under Univalence *)

Section Effective.

  Context `{Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    (N : A -> Type) `{!IsNormalSubgroup op e inv N}.

  Lemma qclass_path_coset (x y : A) : qclass (op := op) (inv := inv) N x = qclass (op := op) (inv := inv) N y -> coset (op := op) (inv := inv) N x y.
  Proof. exact (related_quotient_paths (qrel N) x y). Qed.

  Theorem kernel_qclass (x : A)
    : qclass (op := op) (inv := inv) N x = qone (op := op) (e := e) (inv := inv) N <-> N x.
  Proof.
    split.
    - intro p. pose proof (qclass_path_coset x e p) as q. unfold coset in q.
      refine (transport N _ (subgroup_inv N _ q)). group_paths op e inv.
    - exact (qclass_normal N x).
  Qed.

End Effective.

(** * 5. Quotients of abelian groups *)

(** A quotient of an abelian group is abelian; every subgroup of an
    abelian group is normal, by [isnormal_abelian]. *)
Section Abelian.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsAbGroup op e inv}
    (N : A -> Type) `{!IsNormalSubgroup op e inv N}.

  Global Instance isabgroup_quotient
    : IsAbGroup (qmul (op := op) (e := e) (inv := inv) N) (qone (op := op) (e := e) (inv := inv) N)
        (qinv (op := op) (e := e) (inv := inv) N).
  Proof.
    refine (Build_IsAbGroup _ _ _ _ _ _).
    srapply Quotient_ind2_hprop. intros x y. exact (ap (qclass (op := op) (inv := inv) N) (abgroup_comm x y)).
  Qed.

  Definition quotient_abgroup : AbGroup := Build_AbGroup _ _ _ _ isabgroup_quotient.

  Example quotient_abgroup_unit
    : abgroup_unit quotient_abgroup = qclass (op := op) (inv := inv) N e := idpath.

End Abelian.
