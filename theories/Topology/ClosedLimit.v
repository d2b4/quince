(** Closed subsets of a metric space and the limits of sequences. Under
    [ExcludedMiddle] a closed subset contains the limit of each sequence
    of its points ([closed_lim]), and, under countable choice as well, a
    subset containing those limits is closed ([closed_of_lim]); a limit
    [y] of points within [ρ + 1 / (n + 1)] of [x] is within [ρ] of it
    ([lim_dist_le]). The reciprocals [1 / (n + 1)] of the successors,
    which these sequences approach, are bounded here once.

    Moved from NearestExists on 2026-10-21 (known defect S12-6), so
    that the nearest-point file keeps to one subject.

    Original: the sequential characterisation of the closed subsets of
    a metric space, proved over Quince's filters and metrics.

    Contents:
    1. Reciprocals of successors
    2. Closed subsets contain their limits
    3. Limits of points near a distance

    Layer: Topology.
    Dependencies: Space, Filter, FilterConstructions, FilterLimit,
    Metric, MetricLimit, Compact, CompleteMetric; Analysis Sequences;
    Numbers Linarith; Reals Axioms, Ring, Order, Inequalities,
    Archimedean; Hierarchy Operations,
    Notations, Orders, Monoid, Ring, Field, OrderedRing, OrderedField,
    HPropLattice, Subsets; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Projective, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Projective
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField HPropLattice Subsets.
From Quince.Reals Require Import Axioms Ring Order Inequalities Archimedean.
From Quince.Analysis Require Import Sequences.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space Filter FilterConstructions FilterLimit Metric
  MetricLimit Compact CompleteMetric.

Local Open Scope hierarchy_scope.

(** * 1. Reciprocals of successors *)

Lemma Rinv_INR_S_pos (n : nat) : 0 < / INR (S n).
Proof. exact (Rinv_pos _ (INR_S_pos n)). Qed.

Lemma Rinv_INR_S_le_1 (n : nat) : / INR (S n) ≤ 1.
Proof.
  pose proof (INR_le 0 n (leq_zero_l n)) as h. change (0 ≤ INR n) in h.
  refine (Rle_rewrite_r (_ : / 1 = 1) (Rinv_le_contravar 1 (INR (S n)) Rlt_0_1 _)).
  - field_paths. exact (Rlt_Req_neq' _ Rlt_0_1).
  - change (1 ≤ 1 + INR n). linarith.
Qed.

Lemma Rinv_INR_S_le (m n : nat) (p : (m <= n)%nat) : / INR (S n) ≤ / INR (S m).
Proof. exact (Rinv_le_contravar _ _ (INR_S_pos m) (INR_le (S m) (S n) (leq_succ p))). Qed.

Section Closed.

  Context `{ExcludedMiddle} `{Funext} {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X : Open X := open_metric d.

  (** * 2. Closed subsets contain their limits *)

  Lemma closed_lim (K : X -> HProp) (kK : closed K) (u : nat -> X) (hu : forall n, K (u n))
    (y : X) (l : is_lim u eventually y)
    : K y.
  Proof.
    destruct (LEM (K y) _) as [k | n]; [exact k |].
    pose proof (is_lim_open u eventually y l (complement K) kK n) as h.
    strip_truncations. destruct h as [N h].
    elim (h N (leq_refl N) (hu N)).
  Qed.

  (** Conversely, under countable choice, a set holding the limits of its sequences is
      closed: a point outside it with points of it in every ball [1/(n + 1)] is a limit. *)
  (** Its proof's universes are made part of the lemma's universe instance rather than
      global, so that it bounds no universe of [X]. *)
  #[local] Unset Private Polymorphic Universes.
  Lemma closed_of_lim `{HasTrChoice 0 nat} (K : X -> HProp)
    (h : forall (u : nat -> X) (y : X), (forall n, K (u n)) -> is_lim u eventually y -> K y)
    : closed K.
  Proof.
    apply (snd (open_metric_iff d _)). intros x nx.
    destruct (LEM (merely {n : nat & subset (ball d x (/ INR (S n))) (complement K)}) _)
      as [b | nb].
    - strip_truncations. destruct b as [n s]. exact (tr (/ INR (S n); (Rinv_INR_S_pos n, s))).
    - pose (B := fun n => {z : X & (ball d x (/ INR (S n)) z * K z)%type}).
      pose proof (ishset_metric d).
      assert (hB : forall n, IsHSet (B n)) by (intros n; exact _).
      assert (pick : forall n, merely (B n)).
      { intros n. destruct (LEM (merely (B n)) _) as [m | nm]; [exact m |].
        elim nb. exact (tr (n; fun z bz kz => nm (tr (z; (bz, kz))))). }
      refine (Trunc_rec (fun f : forall n, B n => _) (hasochoice B hB pick)).
      refine (Empty_rec (nx (h (fun n => (f n).1) x (fun n => snd (f n).2) _))).
      apply (snd (is_lim_sequence_metric_iff d _ x)). intros e he.
      pose proof (archimedes_inv e he) as an. strip_truncations. destruct an as [N hN].
      refine (tr (N; fun n hn => _)).
      exact (Rlt_le_trans _ _ _ (fst (f n).2) (Rle_trans _ _ _ (Rinv_INR_S_le N n hn)
                                                 (Rlt_le_incl _ _ hN))).
  Qed.
  #[local] Set Private Polymorphic Universes.

  (** * 3. Limits of points near a distance *)

  (** Were [y] farther than [ρ] from [x], a point [u n] within half the excess of [y],
      and with [1 / (n + 1)] below that half, would be farther than [ρ + 1 / (n + 1)]. *)
  Lemma lim_dist_le (x : X) (rho : R) (u : nat -> X)
    (du : forall n, d x (u n) < rho + / INR (S n)) (y : X) (l : is_lim u eventually y)
    : d x y ≤ rho.
  Proof.
    destruct (Rle_lt_dec (d x y) rho) as [le | lt]; [exact le |].
    assert (he : 0 < d x y - rho) by linarith.
    pose proof (fst (is_lim_sequence_metric_iff d u y) l _ (Rhalf_pos _ he)) as h1.
    pose proof (Rinv_INR_lt _ (Rhalf_pos _ he)) as h2.
    strip_truncations. destruct h1 as [N1 h1], h2 as [N2 h2].
    pose (n := nat_max N1 N2).
    pose proof (h1 n (leq_nat_max_l N1 N2)). pose proof (h2 n (leq_nat_max_r N1 N2)).
    pose proof (du n). pose proof (dist_tri x (u n) y) as t. rewrite (dist_sym (u n) y) in t.
    apply Empty_rec. refine (Rlt_irrefl (d x y) _). linarith.
  Qed.

End Closed.
