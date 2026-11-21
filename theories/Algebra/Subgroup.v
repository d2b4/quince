(** Subgroups. A subgroup of a group with operation [op], unit [e] and
    inverse [inv] is a family of propositions [P] on the carrier that
    holds at [e] and is closed under [op] and [inv]; equivalently, it
    holds at [e] and is closed under [x, y ↦ x · y⁻¹]. The elements
    satisfying [P] form a group under the restricted operations, and
    the first projection is a homomorphism into the ambient group; in
    an abelian group they form an abelian group. The
    trivial and the whole subgroup, the intersection of two subgroups,
    and the preimage of a subgroup under a homomorphism are subgroups.

    Re-proved from Coq-HoTT Algebra.Groups.Subgroup ([IsSubgroup],
    [Build_IsSubgroup'], [subgroup_group], [subgroup_incl],
    [trivial_subgroup], [maximal_subgroup], [subgroup_intersection],
    [subgroup_preimage]) and Algebra.AbGroups.AbelianGroup
    ([isabgroup_subgroup]) onto the Quince tower: a class over a predicate
    on a carrier with explicit operations, not a record of a bundled
    group.

    Contents:
    1. Subgroups and the one-step criterion
    2. The group of a subgroup
    3. Trivial and whole subgroups, intersections, preimages

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Groups.Subgroup, with
    HoTT.Algebra.AbGroups.AbelianGroup (`isabgroup_subgroup`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 1715 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom.

(** * 1. Subgroups and the one-step criterion *)

Class IsSubgroup {A : Type} (op : A -> A -> A) (e : A) (inv : A -> A) (P : A -> Type) := {
  subgroup_hprop :: forall x : A, IsHProp (P x) ;
  subgroup_unit : P e ;
  subgroup_op : forall x y : A, P x -> P y -> P (op x y) ;
  subgroup_inv : forall x : A, P x -> P (inv x) }.

Arguments subgroup_unit {A op e inv} P {_}.
Arguments subgroup_op {A op e inv} P {_} x y _ _.
Arguments subgroup_inv {A op e inv} P {_} x _.

Section Criterion.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  Definition issubgroup_criterion (P : A -> Type) `{forall x, IsHProp (P x)} (pe : P e)
    (pd : forall x y, P x -> P y -> P (op x (inv y))) : IsSubgroup op e inv P.
  Proof.
    assert (pi : forall x, P x -> P (inv x)).
    { intros x px. exact (transport P (monoid_unit_l (inv x)) (pd e x pe px)). }
    refine (Build_IsSubgroup A op e inv P _ pe _ pi).
    intros x y px py. exact (transport P (ap (op x) (group_inv_inv y)) (pd x (inv y) px (pi y py))).
  Qed.

  Lemma subgroup_op_inv (P : A -> Type) `{!IsSubgroup op e inv P} (x y : A)
    : P x -> P y -> P (op x (inv y)).
  Proof. intros px py. exact (subgroup_op P x _ px (subgroup_inv P y py)). Qed.

  (** * 2. The group of a subgroup *)

  Context (P : A -> Type) `{!IsSubgroup op e inv P}.

  Definition subgroup_carrier : Type := {x : A & P x}.

  Definition subgroup_mul (u v : subgroup_carrier) : subgroup_carrier
    := (op u.1 v.1; subgroup_op P _ _ u.2 v.2).

  Definition subgroup_one : subgroup_carrier := (e; subgroup_unit P).

  Definition subgroup_neg (u : subgroup_carrier) : subgroup_carrier
    := (inv u.1; subgroup_inv P _ u.2).

  Example subgroup_mul_pr1 (u v : subgroup_carrier) : (subgroup_mul u v).1 = op u.1 v.1 := idpath.

  Global Instance isgroup_subgroup : IsGroup subgroup_mul subgroup_one subgroup_neg.
  Proof.
    snrefine (Build_IsGroup _ _ _ _ (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _).
    - exact _.
    - intros u v w. apply path_sigma_hprop. exact (sg_assoc u.1 v.1 w.1).
    - intro u. apply path_sigma_hprop. exact (monoid_unit_l u.1).
    - intro u. apply path_sigma_hprop. exact (monoid_unit_r u.1).
    - intro u. apply path_sigma_hprop. exact (group_inv_l u.1).
    - intro u. apply path_sigma_hprop. exact (group_inv_r u.1).
  Qed.

  Definition subgroup_group : Group
    := Build_Group subgroup_carrier subgroup_mul subgroup_one subgroup_neg isgroup_subgroup.

  Global Instance isgrouphom_subgroup_incl : IsGroupHom subgroup_mul op (pr1 : subgroup_carrier -> A)
    := Build_IsGroupHom _ _ subgroup_mul op pr1 (fun _ _ => idpath).

End Criterion.

(** A subgroup of an abelian group is abelian. *)
Global Instance isabgroup_subgroup {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
  `{!IsAbGroup op e inv} (P : A -> Type) `{!IsSubgroup op e inv P}
  : IsAbGroup (subgroup_mul P) (subgroup_one P) (subgroup_neg P).
Proof.
  refine (Build_IsAbGroup _ _ _ _ _ _).
  intros u v. apply path_sigma_hprop. exact (abgroup_comm u.1 v.1).
Qed.

Definition subgroup_abgroup (G : AbGroup) (P : G -> Type)
  `{!IsSubgroup (abgroup_op G) (abgroup_unit G) (abgroup_inv G) P} : AbGroup
  := Build_AbGroup (subgroup_carrier P) (subgroup_mul P) (subgroup_one P) (subgroup_neg P) _.

(** * 3. Trivial and whole subgroups, intersections, preimages *)

Section Examples.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  Global Instance issubgroup_trivial : IsSubgroup op e inv (fun x => x = e).
  Proof.
    srefine (Build_IsSubgroup A op e inv _ _ idpath _ _).
    - intros x y px py. exact (ap011 op px py @ monoid_unit_l e).
    - intros x px. exact (ap inv px @ group_inv_unit).
  Qed.

  Global Instance issubgroup_whole : IsSubgroup op e inv (fun _ => Unit)
    := Build_IsSubgroup A op e inv _ _ tt (fun _ _ _ _ => tt) (fun _ _ => tt).

  Global Instance issubgroup_intersection (P Q : A -> Type)
    `{!IsSubgroup op e inv P} `{!IsSubgroup op e inv Q}
    : IsSubgroup op e inv (fun x => P x * Q x).
  Proof.
    srefine (Build_IsSubgroup A op e inv _ _ (subgroup_unit P, subgroup_unit Q) _ _).
    - intros x y [px qx] [py qy]. exact (subgroup_op P x y px py, subgroup_op Q x y qx qy).
    - intros x [px qx]. exact (subgroup_inv P x px, subgroup_inv Q x qx).
  Qed.

  Context {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B} `{!IsGroup opB eB invB}.

  Global Instance issubgroup_preimage (f : A -> B) `{!IsGroupHom op opB f} (Q : B -> Type)
    `{!IsSubgroup opB eB invB Q} : IsSubgroup op e inv (fun x => Q (f x)).
  Proof.
    srefine (Build_IsSubgroup A op e inv (fun x => Q (f x)) _ _ _ _).
    - intro x. exact (@subgroup_hprop B opB eB invB Q _ (f x)).
    - exact (transport Q (grouphom_unit f)^ (subgroup_unit Q)).
    - intros x y qx qy. exact (transport Q (grouphom_op f x y)^ (subgroup_op Q _ _ qx qy)).
    - intros x qx. exact (transport Q (grouphom_inv f x)^ (subgroup_inv Q _ qx)).
  Qed.

End Examples.

Example subgroup_group_whole_xorb
  : group_unit (subgroup_group (op := xorb) (e := false) (inv := idmap)
                  (IsGroup0 := @abgroup_group _ _ _ _ isabgroup_xorb) (fun _ => Unit))
    = (false; tt) := idpath.
