(** Subspaces and closed intervals of premetric spaces. The points of
    a subset [U] of a premetric space, [subset_carrier U], are close
    when their underlying points are, which makes a premetric space on
    which the inclusion is nonexpanding. In a lattice order the closed
    interval [[a, b]] is such a subspace, and for [a ≤ b] the clamp
    [x ↦ a ⊔ (x ⊓ b)] restricts any point into it, fixing the points
    already there.

    Re-proved from Coq-HoTT Classes.theory.premetric (section interval:
    [Interval], [interval_proj], [Interval_restrict],
    [Interval_restrict_pr], [Interval_close], [Interval_premetric],
    [interval_proj_nonexpanding]) onto Numbers/Premetric and
    Hierarchy/Subsets. Differences: upstream's closeness and premetric
    space are for the interval only; here they are for every subset,
    of which the interval is an instance (and Numbers/PremetricQOps'
    [QposUpper] another), so the interval is the carrier of the subset
    [interval_subset a b] and its projection is [pr1]; names put the
    conclusion first, so [Interval_restrict_pr] is
    [interval_restrict_in].

    Contents:
    1. Subspaces
    2. Closed intervals and the clamp

    Layer: Numbers.
    Dependencies: Premetric, PremetricMaps, QPos, PremetricQ, Int,
    Rationals and RationalsOrder (for the examples), RationalsMinMax;
    Hierarchy Operations, Notations, Orders, LatticeOfOrder, Subsets;
    HoTT Basics, Types, Truncations, Universes.TruncType.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType.
From Quince.Hierarchy Require Import Operations Notations Orders LatticeOfOrder Subsets.
From Quince.Numbers Require Import Int Rationals RationalsOrder RationalsMinMax QPos Premetric
  PremetricQ PremetricMaps.
Local Open Scope hierarchy_scope.

(** * 1. Subspaces *)

Section Subspace.

  Context {A : Type} `{Closeness A} (U : A -> HProp).

  Global Instance closeness_subset : Closeness (subset_carrier U)
    := fun e x y => within e x.1 y.1.

  Global Instance ispremetric_subset `{!IsPreMetric A} : IsPreMetric (subset_carrier U).
  Proof.
    constructor.
    - intros e x y. exact (premetric_mere e x.1 y.1).
    - intros e x. exact (premetric_refl e x.1).
    - intros e x y. exact (premetric_symm (A := A) e).
    - intros x y E. apply path_subset_carrier. exact (@within_separated A _ premetric_separated _ _ E).
    - intros u v w e d. exact (@within_triangular A _ premetric_triangular u.1 v.1 w.1 e d).
    - intros e u v. exact (@within_rounded A _ premetric_rounded e u.1 v.1).
  Qed.

  Global Instance nonexpanding_subset_pr1
    : IsNonExpanding (pr1 : subset_carrier U -> A).
  Proof. intros e x y xi. exact xi. Qed.

End Subspace.

(** * 2. Closed intervals and the clamp *)

Section Interval.

  Context {A : Type} `{Le A, Meet A, Join A} `{!IsLatticeOrder A}.

  Definition interval_subset (a b : A) : A -> HProp
    := fun x => Build_HProp ((a ≤ x) * (x ≤ b)).

  Definition Interval (a b : A) : Type := subset_carrier (interval_subset a b).

  (** The clamp of [x] into [[a, b]]. *)
  Definition interval_restrict (a b : A) (E : a ≤ b) (x : A) : Interval a b
    := (a ⊔ (x ⊓ b); (join_ub_l a _, join_lub _ _ _ E (meet_lb_r x b))).

  Lemma interval_restrict_in (a b : A) (E : a ≤ b) (x : A) (E' : (a ≤ x) * (x ≤ b))
    : interval_restrict a b E x = (x; E').
  Proof.
    apply path_subset_carrier. cbn.
    refine (ap (fun t => a ⊔ t) (fst (lo_le_iff_meet x b) (snd E')) @ _).
    exact (fst (lo_le_iff_join a x) (fst E')).
  Qed.

  Context `{Closeness A}.

  Definition ispremetric_interval `{!IsPreMetric A} (a b : A)
    : IsPreMetric (Interval a b) := _.

  Definition nonexpanding_interval_pr1 (a b : A)
    : IsNonExpanding (pr1 : Interval a b -> A) := _.

End Interval.

(** The clamp into [[0, 1]] fixes [1/2]. *)
Example interval_restrict_Q
  : (interval_restrict (A := Q) 0 1 (Q_lt_le 0 1 idpath) (frac 1 2 tt)).1 = frac 1 2 tt
  := ap pr1 (interval_restrict_in _ _ _ _
       (Q_lt_le 0 (frac 1 2 tt) idpath, Q_lt_le (frac 1 2 tt) 1 idpath)).

Example ispremetric_interval_Q (a b : Q) : IsPreMetric (Interval a b) := _.
