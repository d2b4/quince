(** A countable family of open intervals of the reals that every open
    subset is the union of. The interval [grid i] has endpoints
    [(a - 1) / (n + 1)] and [(a + 1) / (n + 1)] for an integer
    [a = k - N], with [(k, N, n)] listed along [diag_pair]; a floor in
    [nat] is found by search over the decidable order, so each point lies
    in grid intervals as short as wanted. An open [U] is the union of the
    pieces [grid_piece U i], each the [i]-th grid interval when that lies
    inside [U] and empty otherwise.

    Original; Folland, *Real Analysis*, section 1.5 (open subsets of the
    reals countable unions of intervals) and Royden, *Real Analysis*,
    chapter 1, for the statements.

    Contents:
    1. A floor in [nat]
    2. The grid intervals
    3. Grid intervals near a point
    4. Open subsets as unions of grid intervals

    Layer: Measure.
    Dependencies: Hierarchy Operations, Notations, Orders, OrderedRing, Subsets,
    DiagonalSum;
    Reals Axioms, Ring, Order, Inequalities, Archimedean, Dist;
    Analysis Sequences; Numbers Linarith;
    Topology Space, Metric, RealMetric; Measure IntervalLength; HoTT Basics,
    Types, Truncations, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing Subsets DiagonalSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities Archimedean Dist.
From Quince.Analysis Require Import Sequences.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space Metric RealMetric.
From Quince.Measure Require Import IntervalLength.

Local Open Scope hierarchy_scope.

(** * 1. A floor in [nat] *)

Definition nat_floor (M : nat) : forall y : R, 0 ≤ y -> y < INR M ->
  {k : nat & prod (INR k ≤ y) (y < 1 + INR k)}.
Proof.
  induction M as [| M IH]; intros y hy hM.
  - apply Empty_rec. exact (Rlt_irrefl 0 (Rle_lt_trans _ _ _ hy hM)).
  - destruct (Rle_lt_dec (INR M) y) as [le | lt].
    + exact (M; (le, hM)).
    + exact (IH y hy lt).
Defined. (* data: its value is computed with *)

Example nat_floor_le (M : nat) (y : R) (hy : 0 ≤ y) (hM : y < INR M)
  : INR (nat_floor M y hy hM).1 ≤ y := fst (nat_floor M y hy hM).2.

(** Every real lies in some [[k - N, k - N + 1)]. *)
Lemma int_floor (y : R)
  : merely {kN : nat * nat
            & prod (INR (fst kN) - INR (snd kN) ≤ y) (y < INR (fst kN) - INR (snd kN) + 1)}.
Proof.
  pose proof (archimedes (- y)) as aN. strip_truncations. destruct aN as [N hN].
  pose proof (archimedes (y + INR N)) as aM. strip_truncations. destruct aM as [M hM].
  assert (hy : 0 ≤ y + INR N) by linarith.
  destruct (nat_floor M (y + INR N) hy hM) as [k [lk uk]].
  refine (tr ((k, N); (_, _))); cbn; linarith.
Qed.

(** * 2. The grid intervals *)

(** The interval [((k - N - 1) / (n + 1), (k - N + 1) / (n + 1))]. *)
Definition grid3 (k N n : nat) : R * R
  := ((INR k - INR N - 1) * / INR (S n), (INR k - INR N + 1) * / INR (S n)).

Definition grid (i : nat) : R * R
  := let (k, j) := diag_pair i in let (N, n) := diag_pair j in grid3 k N n.

Definition grid_index (k N n : nat) : nat := (k + tri (k + (N + tri (N + n))))%nat.

Lemma grid_grid_index (k N n : nat) : grid (grid_index k N n) = grid3 k N n.
Proof. unfold grid, grid_index. rewrite !diag_pair_surjective. reflexivity. Qed.

Example grid_zero : grid 0 = grid3 0 0 0 := idpath.

Definition grid_interval (i : nat) : R -> HProp := open_interval (fst (grid i)) (snd (grid i)).

(** * 3. Grid intervals near a point *)

Lemma Rinv_INR_S_mult (n : nat) : INR (S n) * / INR (S n) = 1.
Proof. exact (Rinv_l _ (fun e => Rlt_irrefl 0 (transport (fun w => 0 < w) e (INR_S_pos n)))). Qed.

Lemma grid_near (x eps : R) (pe : 0 < eps)
  : merely {i : nat & grid_interval i x * subset (grid_interval i) (ball Rdist x eps)}%type.
Proof.
  pose proof (archimedes_inv (eps / 2) (Rhalf_pos _ pe)) as an.
  strip_truncations. destruct an as [n hn].
  pose (s := INR (S n)). pose (w := / s).
  assert (ps : 0 < s) by exact (INR_S_pos n).
  assert (pw : 0 < w) by exact (Rinv_pos _ ps).
  assert (sw : s * w = 1) by exact (Rinv_INR_S_mult n).
  pose proof (int_floor (x * s)) as fl. strip_truncations.
  destruct fl as [[k N] [lk uk]]. cbn in lk, uk.
  pose (a := INR k - INR N).
  assert (xw : x * s * w = x) by (refine (_ @ ap (fun t => x * t) sw @ _); ring_paths).
  assert (lu : a * w ≤ x).
  { rewrite <- xw. unfold a. exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pw) lk). }
  assert (uu : x < a * w + w).
  { rewrite <- xw. refine (Rlt_rewrite_r _ (Rmult_lt_compat_r _ _ _ pw uk)). unfold a. ring_paths. }
  assert (w2 : w + w < eps).
  { assert (h : w < eps / 2) by exact hn. pose proof (Rhalf_sum eps). linarith. }
  assert (eg : grid (grid_index k N n) = (a * w - w, a * w + w)).
  { rewrite grid_grid_index. unfold grid3. unfold a, w, s; apply path_prod; cbn; ring_paths. }
  refine (tr (grid_index k N n; (_, _))); unfold grid_interval; rewrite eg; cbn.
  - split; linarith.
  - intros z [lz uz]. apply Rdist_lt_of_bounds; linarith.
Qed.

(** * 4. Open subsets as unions of grid intervals *)

#[local] Existing Instance open_R.

Section Pieces.

  Context `{Funext}.

  (** The [i]-th grid interval when it lies inside [U], else empty. *)
  Definition grid_piece (U : R -> HProp) (i : nat) : R -> HProp
    := fun x => Build_HProp (grid_interval i x * subset (grid_interval i) U)%type.

  Example grid_piece_at (U : R -> HProp) (i : nat) (x : R)
    : grid_piece U i x = Build_HProp (grid_interval i x * subset (grid_interval i) U)%type := idpath.

  Lemma subset_sup_grid_piece (U : R -> HProp) : subset (sup (grid_piece U)) U.
  Proof. intros x w. strip_truncations. destruct w as [i [g s]]. exact (s x g). Qed.

  Theorem open_sup_grid_piece (U : R -> HProp) (oU : is_open U)
    : subset U (sup (grid_piece U)).
  Proof.
    intros x u. pose proof (fst (open_metric_iff Rdist U) oU x u) as b.
    strip_truncations. destruct b as [eps [pe sb]].
    pose proof (grid_near x eps pe) as g. strip_truncations. destruct g as [i [gx gs]].
    exact (tr (i; (gx, subset_trans _ _ _ gs sb))).
  Qed.

End Pieces.
