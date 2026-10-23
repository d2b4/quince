(** The derived series. The [n]-th derived subgroup [G⁽ⁿ⁾] of a group
    is the whole group at [0] and the commutator subgroup
    [[G⁽ⁿ⁾, G⁽ⁿ⁾]] at [n + 1]. Each is a normal subgroup, a proposition
    at each element, and the series decreases. The image of a subgroup
    under a homomorphism is a subgroup; the commutator subgroup of two
    subgroups inside images lies in the image of the commutator
    subgroup, so a homomorphism maps the derived series into the
    derived series, onto it when surjective.

    Original. The series and its images are Mathlib's [derivedSeries],
    [derivedSeries_normal], [derivedSeries_antitone],
    [map_derivedSeries_le_derivedSeries] and
    [derivedSeries_le_map_derivedSeries] (GroupTheory.Solvable), and
    [Subgroup.commutator_le_map_commutator]
    (GroupTheory.Commutator.Basic) for the commutator subgroup of
    images; nothing is copied.

    Contents:
    1. The derived series
    2. Images of subgroups
    3. The derived series under homomorphisms

    Layer: Algebra.
    Dependencies: Commutator, GroupHom, Subgroup, NormalSubgroup,
    SubgroupGenerated, CommutatorSubgroup; Hierarchy Operations,
    Notations, Monoid, AlgebraStructures; HoTT Basics, Types,
    Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.Connectedness.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Algebra Require Import Commutator GroupHom Subgroup NormalSubgroup SubgroupGenerated
  CommutatorSubgroup.

Local Open Scope type_scope.

(** * 1. The derived series *)

Section DerivedSeries.
  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  Fixpoint derived_series (n : nat) : A -> Type
    := match n with
       | O => fun _ => Unit
       | S n => commutator_subgroup (op := op) (e := e) (inv := inv)
                  (derived_series n) (derived_series n)
       end.

  Example derived_series_one
    : derived_series 1 = derived_subgroup (op := op) (e := e) (inv := inv)
    := idpath.

  Global Instance isnormal_derived_series (n : nat)
    : IsNormalSubgroup op e inv (derived_series n).
  Proof. induction n as [|n IH]; exact _. Qed.

  Global Instance ishprop_derived_series (n : nat) (x : A) : IsHProp (derived_series n x).
  Proof. destruct n; exact _. Qed.

  (** The series decreases. *)
  Lemma derived_series_succ (n : nat) (x : A) : derived_series (S n) x -> derived_series n x.
  Proof.
    apply (commutator_subgroup_rec (derived_series n)). intros y z hy hz.
    unfold commutator.
    exact (subgroup_op _ _ _ (subgroup_op _ _ _ (subgroup_op _ _ _ hy hz) (subgroup_inv _ _ hy))
             (subgroup_inv _ _ hz)).
  Qed.
End DerivedSeries.

Arguments derived_series {A} op e inv n _.

Section Images.
  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B} `{!IsGroup opB eB invB}
    (f : A -> B) `{!IsGroupHom op opB f}.

  (** * 2. Images of subgroups *)

  Definition subgroup_image (P : A -> Type) (y : B) : Type := merely {x : A & P x * (f x = y)}.

  Example subgroup_image_in (P : A -> Type) (x : A) (p : P x) : subgroup_image P (f x)
    := tr (x; (p, idpath)).

  Global Instance issubgroup_subgroup_image (P : A -> Type) `{!IsSubgroup op e inv P}
    : IsSubgroup opB eB invB (subgroup_image P).
  Proof.
    snapply Build_IsSubgroup; [exact _ | | |].
    - exact (tr (e; (subgroup_unit P, grouphom_unit f))).
    - intros y z hy hz. strip_truncations. destruct hy as [u [pu []]], hz as [v [pv []]].
      exact (tr (op u v; (subgroup_op P u v pu pv, grouphom_op f u v))).
    - intros y hy. strip_truncations. destruct hy as [u [pu []]].
      exact (tr (inv u; (subgroup_inv P u pu, grouphom_inv f u))).
  Qed.

  (** The commutator subgroup of subgroups inside the images of [H] and
      [K] lies in the image of [[H, K]]. *)
  Lemma commutator_subgroup_in_image (H K : A -> Type) (H' K' : B -> Type)
    (hH : forall y, H' y -> subgroup_image H y) (hK : forall y, K' y -> subgroup_image K y) (y : B)
    : commutator_subgroup (op := opB) (e := eB) (inv := invB) H' K' y
      -> subgroup_image (commutator_subgroup (op := op) (e := e) (inv := inv) H K) y.
  Proof.
    apply (commutator_subgroup_rec _). intros u v hu hv.
    pose proof (hH u hu) as a. pose proof (hK v hv) as b. strip_truncations.
    destruct a as [a [ha []]], b as [b [hb []]].
    exact (tr (commutator (op := op) (inv := inv) a b;
                 (commutator_subgroup_in ha hb, grouphom_commutator f a b))).
  Qed.

  (** * 3. The derived series under homomorphisms *)

  Theorem derived_series_image (n : nat) (x : A)
    : derived_series op e inv n x -> derived_series opB eB invB n (f x).
  Proof.
    revert x. induction n as [|n IH]; intros x h; [exact tt |].
    refine (commutator_subgroup_mono _ _ (f x) (commutator_subgroup_image f _ _ x h));
      intros y q; strip_truncations; destruct q as [z [hz []]]; exact (IH z hz).
  Qed.

  Theorem derived_series_surjection `{!IsSurjection f} (n : nat) (y : B)
    : derived_series opB eB invB n y -> subgroup_image (derived_series op e inv n) y.
  Proof.
    revert y. induction n as [|n IH]; intros y h.
    - pose proof (center (merely (hfiber f y))) as c. strip_truncations.
      exact (tr (c.1; (tt, c.2))).
    - exact (commutator_subgroup_in_image _ _ _ _ IH IH y h).
  Qed.
End Images.
