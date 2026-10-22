(** Perfect groups. A group is perfect when its abelianisation is
    trivial. A group whose derived subgroup is the whole group is
    perfect, and under Univalence, which makes the quotient effective,
    conversely. A simple group, one whose only normal subgroups are the
    trivial and the whole, is perfect unless it is abelian; a quotient
    of a perfect group is perfect; and a perfect abelian group is
    trivial.

    Re-proved from Coq-HoTT Algebra.Groups.Perfect ([IsPerfect],
    [isperfect_maximal_commutator],
    [ismaximalsubgroup_commutator_isperfect],
    [isperfect_simple_nonabelian], [isperfect_grp_quotient]) and
    Algebra.Groups.Subgroup ([IsSimpleGroup]) onto the Quince tower.
    Differences: [IsPerfect] says every element of the abelianisation
    is its unit, upstream's [IsTrivialGroup]; a subgroup is maximal
    when it holds of every element and trivial when it holds only of
    the unit, stated inline; the simple non-abelian case needs no
    Univalence, since perfection follows from the derived subgroup
    being everything without the converse; the abelian case is new.

    Contents:
    1. Perfect groups and the derived subgroup
    2. Simple groups
    3. Quotients
    4. Example

    Layer: Algebra.
    Dependencies: Abelianization, Commutator, CommutatorSubgroup,
    GroupHom, Subgroup, KernelImage, NormalSubgroup, SubgroupGenerated,
    QuotientGroup;
    Hierarchy Operations, Notations, Monoid, Group, AlgebraStructures;
    HoTT Basics, Types, Truncations, Colimits.Quotient.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup KernelImage NormalSubgroup
  SubgroupGenerated QuotientGroup Commutator CommutatorSubgroup Abelianization.

(** * 1. Perfect groups and the derived subgroup *)

Class IsPerfect {A : Type} (op : A -> A -> A) (e : A) (inv : A -> A) `{!IsGroup op e inv}
  := isperfect_abel : forall q : abel (op := op) (e := e) (inv := inv), q = abel_unit.

Section Perfect.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  Local Notation D := (derived_subgroup (op := op) (e := e) (inv := inv)).

  Lemma isperfect_derived_whole (w : forall x, D x) : IsPerfect op e inv.
  Proof. srapply Quotient_ind_hprop. intro x. exact (qclass_normal D x (w x)). Qed.

  Lemma derived_whole_isperfect `{Univalence} `{!IsPerfect op e inv} (x : A) : D x.
  Proof. exact (fst (kernel_qclass D x) (isperfect_abel (abel_class x))). Qed.

  (** A perfect abelian group is trivial. *)
  Lemma isperfect_abelian_trivial `{Univalence} `{!IsAbGroup op e inv} `{!IsPerfect op e inv}
    (x : A) : x = e.
  Proof. exact (commutator_subgroup_abgroup _ _ x (derived_whole_isperfect x)). Qed.

  (** * 2. Simple groups *)

  Definition IsSimpleGroup : Type
    := forall N : A -> Type, IsNormalSubgroup op e inv N
       -> (forall x, N x -> x = e) + (forall x, N x).

  Theorem isperfect_simple_nonabelian (s : IsSimpleGroup)
    (na : ~ (forall x y : A, op x y = op y x)) : IsPerfect op e inv.
  Proof.
    destruct (s D _) as [triv | whole].
    - apply Empty_rec, na. intros x y.
      refine (op_commutator_swap x y @ _).
      refine (ap (fun z => op (op z y) x) (triv _ (derived_subgroup_in x y)) @ _).
      exact (ap (fun z => op z x) (monoid_unit_l y)).
    - exact (isperfect_derived_whole whole).
  Qed.

End Perfect.

(** * 3. Quotients *)

Theorem isperfect_quotient `{Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
  `{!IsGroup op e inv} (N : A -> Type) `{!IsNormalSubgroup op e inv N}
  `{!IsPerfect op e inv}
  : IsPerfect (qmul (op := op) (inv := inv) N) (qone (e := e) N) (qinv N).
Proof.
  apply (@isperfect_derived_whole _ _ _ _ (isgroup_quotient N)).
  srapply Quotient_ind_hprop. intro x.
  pose proof (commutator_subgroup_image (qclass (op := op) (inv := inv) N)
                (fun _ => Unit) (fun _ => Unit) x (derived_whole_isperfect x)) as m.
  exact (commutator_subgroup_mono (fun _ _ => tt) (fun _ _ => tt) _ m).
Qed.


(** * 4. Example *)

Local Instance isgroup_xorb : IsGroup xorb false idmap := @abgroup_group _ _ _ _ isabgroup_xorb.

(** The trivial subgroup [{false}] of [Bool] under [xorb] is perfect. *)
Example isperfect_xorb_trivial
  : IsPerfect (subgroup_mul (op := xorb) (e := false) (inv := idmap) (fun x : Bool => x = false))
      (subgroup_one (op := xorb) (e := false) (inv := idmap) (fun x : Bool => x = false))
      (subgroup_neg (op := xorb) (e := false) (inv := idmap) (fun x : Bool => x = false)).
Proof.
  apply isperfect_derived_whole. intros [x p].
  assert (r : subgroup_one (op := xorb) (e := false) (inv := idmap) (fun x : Bool => x = false)
              = (x; p)) by (apply path_sigma_hprop; exact p^).
  destruct r. exact (subgroup_unit _).
Qed.
