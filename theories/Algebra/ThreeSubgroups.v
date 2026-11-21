(** The three subgroups lemma: for subgroups [H], [J], [K] and a
    normal subgroup [N] of a group, if [[[H, J], K]] and [[[J, K], H]]
    lie in [N], so does [[[K, H], J]]; in particular, if the first two
    are trivial, so is the third. The proof solves the Hall–Witt
    identity at [x], [y] and [z⁻¹] for its middle term.

    Re-proved from Coq-HoTT Algebra.Groups.Commutator
    ([three_subgroups_lemma], [three_trivial_commutators]) onto the
    Quince tower, subgroups as predicates and inclusions as functions.
    Differences: the Hall–Witt step is one word identity proved by
    Algebra/NormalSubgroup's [group_paths], where upstream rewrites
    [grp_hall_witt'].

    Contents:
    1. The three subgroups lemma

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Groups.Commutator
    (`three_subgroups_lemma`, `three_trivial_commutators`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 490 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup NormalSubgroup SubgroupGenerated
  NormalClosure Commutator CommutatorSubgroup.

(** * 1. The three subgroups lemma *)

Theorem three_subgroups_lemma {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
  `{!IsGroup op e inv} (H J K N : A -> Type) `{!IsSubgroup op e inv H}
  `{!IsSubgroup op e inv J} `{!IsSubgroup op e inv K} `{!IsNormalSubgroup op e inv N}
  (T1 : forall x, commutator_subgroup (op := op) (e := e) (inv := inv)
          (commutator_subgroup (op := op) (e := e) (inv := inv) H J) K x -> N x)
  (T2 : forall x, commutator_subgroup (op := op) (e := e) (inv := inv)
          (commutator_subgroup (op := op) (e := e) (inv := inv) J K) H x -> N x)
  (x : A)
  : commutator_subgroup (op := op) (e := e) (inv := inv)
      (commutator_subgroup (op := op) (e := e) (inv := inv) K H) J x -> N x.
Proof.
  apply (commutator_subgroup_2_rec N). intros z u y kz hu jy.
  pose (cm := commutator (op := op) (inv := inv)).
  pose (cj := conj_by (op := op) (inv := inv)).
  set (a := cm (cm (inv u) y) (inv z)).
  set (c := cm (cm (inv y) (inv z)) u).
  assert (na : N a).
  { apply T1. apply commutator_subgroup_in; [| exact (subgroup_inv K z kz)].
    exact (commutator_subgroup_in (subgroup_inv H u hu) jy). }
  assert (nc : N c).
  { apply T2. apply commutator_subgroup_in; [| exact hu].
    exact (commutator_subgroup_in (subgroup_inv J y jy) (subgroup_inv K z kz)). }
  (** Hall–Witt at [u], [y] and [z⁻¹], solved for the middle term. *)
  assert (r : cm (cm z u) y = cj z (op (inv (cj u a)) (inv (cj y c)))).
  { unfold a, c, cm, cj, commutator, conj_by. group_paths op e inv. }
  change (N (cm (cm z u) y)). rewrite r.
  exact (normal_conj N z _ (subgroup_op N _ _ (subgroup_inv N _ (normal_conj N u a na))
                              (subgroup_inv N _ (normal_conj N y c nc)))).
Qed.

Corollary three_trivial_commutators {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
  `{!IsGroup op e inv} (H J K : A -> Type) `{!IsSubgroup op e inv H}
  `{!IsSubgroup op e inv J} `{!IsSubgroup op e inv K}
  (T1 : forall x, commutator_subgroup (op := op) (e := e) (inv := inv)
          (commutator_subgroup (op := op) (e := e) (inv := inv) H J) K x -> x = e)
  (T2 : forall x, commutator_subgroup (op := op) (e := e) (inv := inv)
          (commutator_subgroup (op := op) (e := e) (inv := inv) J K) H x -> x = e)
  (x : A)
  : commutator_subgroup (op := op) (e := e) (inv := inv)
      (commutator_subgroup (op := op) (e := e) (inv := inv) K H) J x -> x = e.
Proof. exact (three_subgroups_lemma H J K (fun x => x = e) T1 T2 x). Qed.
