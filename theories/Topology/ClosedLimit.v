(** Closed subsets of a metric space and the limits of sequences. Under
    [ExcludedMiddle] a closed subset contains the limit of each sequence
    of its points ([closed_lim]), and, under countable choice as well, a
    subset containing those limits is closed ([closed_of_lim]); a limit
    [y] of points within [ρ + 1 / (n + 1)] of [x] is within [ρ] of it
    ([lim_dist_le]), and a bound on the distances to a sequence passes to
    its limit ([dist_le_of_lim]), both by [dist_le_of_lim_lt]. The reciprocals [1 / (n + 1)] of the successors,
    which these sequences approach, are bounded here once.

    Moved from NearestExists on 2026-10-21 (known defect S12-6), so
    that the nearest-point file keeps to one subject. [dist_le_of_lim]
    moved from Functional/BoundedLinearComplete on 2026-11-07 (known
    defect S27-2).

    Original: the sequential characterisation of the closed subsets of
    a metric space, proved over Quince's filters and metrics.

    Contents:
    1. Reciprocals of successors
    2. Closed subsets contain their limits
    3. Limits of points near a distance

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Subsets Projective CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Analysis Require Import Sequences.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space FilterConstructions FilterLimit Metric MetricLimit
  Compact CompleteMetric.

Local Open Scope hierarchy_scope.

(** * 1. Reciprocals of successors *)

Lemma Rinv_INR_S_pos `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : 0 < / INR (S n).
Proof. exact (Rinv_pos _ (INR_S_pos n)). Qed.

Lemma Rinv_INR_S_le_1 `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : / INR (S n) ≤ 1.
Proof.
  pose proof (INR_le 0 n (leq_zero_l n)) as h. change (0 ≤ INR n) in h.
  refine (Rle_rewrite_r (_ : / 1 = 1) (Rinv_le_contravar 1 (INR (S n)) Rlt_0_1 _)).
  - cfield_paths.
  - change (1 ≤ 1 + INR n). linarith.
Qed.

Lemma Rinv_INR_S_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (m n : nat) (p : (m <= n)%nat) : / INR (S n) ≤ / INR (S m).
Proof. exact (Rinv_le_contravar _ _ (INR_S_pos m) (INR_le (S m) (S n) (leq_succ p))). Qed.

Section Closed.

  Context `{Funext} {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X : Open X := open_metric d.

  (** * 2. Closed subsets contain their limits *)

  Lemma closed_lim `{lem : ExcludedMiddle}
      (K : X -> HProp) (kK : closed K) (u : nat -> X) (hu : forall n, K (u n))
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
  Lemma closed_of_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (K : X -> HProp)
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

  (** * 3. Limits of points near a distance *)

  (** Were [x] farther than [b] from [a], a point [u n] within half the excess of [x],
      and within [b] and that half of [a], would be nearer to [x] than the triangle
      inequality allows. *)
  Lemma dist_le_of_lim_lt `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : nat -> X) (x a : X) (l : is_lim u eventually x) (b : R)
    (h : forall e, 0 < e -> merely {N : nat & forall n, (N <= n)%nat -> d a (u n) < b + e})
    : d a x ≤ b.
  Proof.
    destruct (Rle_lt_dec (d a x) b) as [le | lt]; [exact le |].
    assert (he : 0 < d a x - b) by linarith.
    pose proof (fst (is_lim_sequence_metric_iff d u x) l _ (Rhalf_pos _ he)) as h1.
    pose proof (h _ (Rhalf_pos _ he)) as h2.
    strip_truncations. destruct h1 as [N1 h1], h2 as [N2 h2].
    pose (n := nat_max N1 N2).
    pose proof (h1 n (leq_nat_max_l N1 N2)). pose proof (h2 n (leq_nat_max_r N1 N2)).
    pose proof (dist_tri a (u n) x) as t. rewrite (dist_sym (u n) x) in t.
    apply Empty_rec. refine (Rlt_irrefl (d a x) _). linarith.
  Qed.

  Lemma lim_dist_le `{lem : ExcludedMiddle} `{ua : Univalence} (x : X) (rho : R) (u : nat -> X)
    (du : forall n, d x (u n) < rho + / INR (S n)) (y : X) (l : is_lim u eventually y)
    : d x y ≤ rho.
  Proof.
    refine (dist_le_of_lim_lt u y x l rho (fun e he => _)).
    pose proof (Rinv_INR_lt e he) as r. strip_truncations. destruct r as [N r].
    refine (tr (N; fun n hn => _)).
    pose proof (du n). pose proof (r n hn). linarith.
  Qed.

  (** A bound on the distances to a sequence passes to its limit. *)
  Lemma dist_le_of_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : nat -> X) (x a : X) (l : is_lim u eventually x) (N : nat) (b : R)
    (h : forall n, (N <= n)%nat -> d a (u n) ≤ b)
    : d a x ≤ b.
  Proof.
    refine (dist_le_of_lim_lt u x a l b (fun e he => tr (N; fun n hn => _))).
    pose proof (h n hn). linarith.
  Qed.

End Closed.
