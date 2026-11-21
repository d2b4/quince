(** Commutators in a group. The commutator of [x] and [y] is
    [[x, y] = x y x⁻¹ y⁻¹]; it is the unit exactly when [x] and [y]
    commute, its inverse is [[y, x]], and it expands over products and
    inverses through conjugates, with the Hall–Witt identity relating
    the commutators of three elements. For a normal subgroup [N], the
    [x] with [N [x, y]] form a subgroup, as do the [y]. Commutator
    subgroups are Algebra/CommutatorSubgroup.

    Re-proved from Coq-HoTT Algebra.Groups.Commutator
    ([grp_commutator] through [grp_hall_witt'],
    [issubgroup_precomp_commutator_l], [_agree], [_r]) onto the Quince
    tower, a carrier with explicit operations and subgroups as
    predicates. Differences: [grp_commutator] is [commutator], and
    names drop upstream's [grp_] prefix, except [grp_commutator_cancel]
    ([commutator_self]), [ab_commutator] ([commutator_abgroup]),
    [grp_commutator_swap_op] ([op_commutator_swap]),
    [grp_op_l_commutator] ([commutator_op_r_conj]),
    [grp_op_r_commutator] ([commutator_op_l_conj]) and
    [issubgroup_precomp_commutator_l], [_r]
    ([issubgroup_commutator_in_l], [_r]); [grp_homo_commutator] is
    Algebra/CommutatorSubgroup's [grouphom_commutator]; upstream's
    [grp_conj] is Algebra/NormalClosure's [conj_by]; [_agree], an
    equivalence upstream, is the implication [commutator_in_symm],
    which gives both directions; the word identities are by
    Algebra/NormalSubgroup's [group_paths].

    Contents:
    1. Commutators of elements
    2. Commutators against a normal subgroup

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Groups.Commutator (commutators
    of elements, sections through `issubgroup_precomp_commutator_r`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 490 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup NormalSubgroup SubgroupGenerated
  NormalClosure.

Section Commutator.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  (** * 1. Commutators of elements *)

  Definition commutator (x y : A) : A := op (op (op x y) (inv x)) (inv y).

  Local Notation "[ x , y ]" := (commutator x y).
  Local Notation conj := (conj_by (op := op) (inv := inv)).

  Example commutator_unfold (x y : A) : [x, y] = op (op (op x y) (inv x)) (inv y) := idpath.

  Lemma commutator_commutes (x y : A) (p : op x y = op y x) : [x, y] = e.
  Proof. unfold commutator. rewrite p. group_paths op e inv. Qed.

  Lemma commutator_self (x : A) : [x, x] = e.
  Proof. exact (commutator_commutes x x idpath). Qed.

  Lemma commutator_unit_l (x : A) : [e, x] = e.
  Proof. unfold commutator. group_paths op e inv. Qed.

  Lemma commutator_unit_r (x : A) : [x, e] = e.
  Proof. unfold commutator. group_paths op e inv. Qed.

  Lemma commutator_abgroup `{!IsAbGroup op e inv} (x y : A) : [x, y] = e.
  Proof. exact (commutator_commutes x y (abgroup_comm x y)). Qed.

  (** The commutator measures the failure of [x] and [y] to commute. *)
  Lemma op_commutator_swap (x y : A) : op x y = op (op [x, y] y) x.
  Proof. unfold commutator. group_paths op e inv. Qed.

  Lemma commutator_inv (x y : A) : inv [x, y] = [y, x].
  Proof. unfold commutator. group_paths op e inv. Qed.

  Lemma commutator_op_l (x y z : A) : [op x y, z] = op (conj x [y, z]) [x, z].
  Proof. unfold commutator, conj_by. group_paths op e inv. Qed.

  Lemma commutator_op_r (x y z : A) : [x, op y z] = op [x, y] (conj y [x, z]).
  Proof. unfold commutator, conj_by. group_paths op e inv. Qed.

  Lemma commutator_op_r_conj (x y : A) : op [x, y] y = conj x y.
  Proof. unfold commutator, conj_by. group_paths op e inv. Qed.

  Lemma commutator_op_l_conj (x y : A) : op (inv x) [x, y] = conj y (inv x).
  Proof. unfold commutator, conj_by. group_paths op e inv. Qed.

  Lemma commutator_inv_l (x y : A) : [inv x, y] = conj (inv x) [y, x].
  Proof. unfold commutator, conj_by. group_paths op e inv. Qed.

  Lemma commutator_inv_r (x y : A) : [x, inv y] = conj (inv y) [y, x].
  Proof. unfold commutator, conj_by. group_paths op e inv. Qed.

  Lemma conj_commutator_inv_l (x y : A) : conj x [inv x, y] = [y, x].
  Proof. unfold commutator, conj_by. group_paths op e inv. Qed.

  Lemma conj_commutator_inv_r (x y : A) : conj y [x, inv y] = [y, x].
  Proof. unfold commutator, conj_by. group_paths op e inv. Qed.

  (** The Hall–Witt identity. *)
  Theorem hall_witt (x y z : A)
    : op (op [[x, y], conj y z] [[y, z], conj z x]) [[z, x], conj x y] = e.
  Proof. unfold commutator, conj_by. group_paths op e inv. Qed.

  Theorem hall_witt' (x y z : A)
    : op (op (conj x [[inv x, y], z]) (conj z [[inv z, x], y]))
        (conj y [[inv y, z], x]) = e.
  Proof. unfold commutator, conj_by. group_paths op e inv. Qed.

  (** * 2. Commutators against a normal subgroup *)

  Context (N : A -> Type) `{!IsNormalSubgroup op e inv N}.

  Global Instance issubgroup_commutator_in_l (y : A)
    : IsSubgroup op e inv (fun x => N [x, y]).
  Proof.
    srefine (Build_IsSubgroup A op e inv _ _ _ _ _).
    - intro x. exact (@subgroup_hprop A op e inv N _ _).
    - exact (transport N (commutator_unit_l y)^ (subgroup_unit N)).
    - intros x z px pz. cbv beta in *. rewrite commutator_op_l.
      exact (subgroup_op N _ _ (normal_conj N x _ pz) px).
    - intros x px. cbv beta in *. rewrite commutator_inv_l.
      exact (normal_conj N (inv x) _ (transport N (commutator_inv x y) (subgroup_inv N _ px))).
  Qed.

  Lemma commutator_in_symm (x y : A) : N [x, y] -> N [y, x].
  Proof. intro p. exact (transport N (commutator_inv x y) (subgroup_inv N _ p)). Qed.

  Global Instance issubgroup_commutator_in_r (x : A)
    : IsSubgroup op e inv (fun y => N [x, y]).
  Proof.
    srefine (Build_IsSubgroup A op e inv _ _ _ _ _).
    - intro y. exact (@subgroup_hprop A op e inv N _ _).
    - exact (commutator_in_symm _ _ (subgroup_unit (fun z => N [z, x]))).
    - intros y z py pz. apply commutator_in_symm.
      exact (subgroup_op (fun w => N [w, x]) y z
               (commutator_in_symm _ _ py) (commutator_in_symm _ _ pz)).
    - intros y py. apply commutator_in_symm.
      exact (subgroup_inv (fun w => N [w, x]) y (commutator_in_symm _ _ py)).
  Qed.

End Commutator.

(** In the group [Bool] under [xorb] the commutator of [true] with
    itself is [false]. *)
Example commutator_xorb : commutator (op := xorb) (inv := idmap) true true = false := idpath.
