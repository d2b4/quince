(** A countable dense family of reals. The point [grid_point i] is
    [(k - N) / (n + 1)], with [(k, N, n)] listed along [diag_pair] as for
    the grid intervals of RealGrid. Between any two reals lies a grid
    point, and grid points exceed every real.

    Original; Folland, *Real Analysis*, section 2.1 (the rationals as a
    countable dense set, used for the measurability of sums), for the
    statements.

    Contents:
    1. Grid points
    2. Density

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders DiagonalSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import RealGrid.

Local Open Scope hierarchy_scope.

(** * 1. Grid points *)

Definition grid_point3 `{lem : ExcludedMiddle} `{ua : Univalence}
  (k N n : nat) : R := (INR k - INR N) * / INR (S n).

Definition grid_point `{lem : ExcludedMiddle} `{ua : Univalence} (i : nat) : R
  := let (k, j) := diag_pair i in let (N, n) := diag_pair j in grid_point3 k N n.

Lemma grid_point_index `{lem : ExcludedMiddle} `{ua : Univalence}
  (k N n : nat) : grid_point (grid_index k N n) = grid_point3 k N n.
Proof. unfold grid_point, grid_index. rewrite !diag_pair_surjective. reflexivity. Qed.

Example grid_point_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  : grid_point 0 = grid_point3 0 0 0 := idpath.

(** * 2. Density *)

Theorem grid_point_between `{lem : ExcludedMiddle} `{ua : Univalence} (y x : R) (p : y < x)
  : merely {i : nat & (y < grid_point i) * (grid_point i < x)}%type.
Proof.
  assert (pe : 0 < x - y) by linarith.
  pose proof (archimedes_inv (x - y) pe) as an. strip_truncations. destruct an as [n hn].
  pose (s := INR (S n)). pose (w := / s).
  assert (ps : 0 < s) by exact (INR_S_pos n).
  assert (pw : 0 < w) by exact (Rinv_pos _ ps).
  assert (sw : s * w = 1) by exact (Rinv_INR_S_mult n).
  pose proof (int_floor (y * s)) as fl. strip_truncations.
  destruct fl as [[k N] [lk uk]]. cbn in lk, uk.
  pose (a := INR k - INR N).
  assert (yw : y * s * w = y) by (refine (_ @ ap (fun t => y * t) sw @ _); cring_paths).
  assert (lu : a * w ≤ y).
  { rewrite <- yw. unfold a. exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pw) lk). }
  assert (uu : y < a * w + w).
  { rewrite <- yw. refine (Rlt_rewrite_r _ (Rmult_lt_compat_r _ _ _ pw uk)). unfold a. cring_paths. }
  assert (wx : w < x - y) by exact hn.
  assert (eg : grid_point (grid_index (S k) N n) = a * w + w).
  { rewrite grid_point_index. unfold grid_point3, a, w, s. change (INR (S k)) with (1 + INR k).
    cring_paths. }
  refine (tr (grid_index (S k) N n; _)). rewrite eg. split; linarith.
Qed.

Corollary grid_point_above `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : merely {i : nat & x < grid_point i}.
Proof.
  assert (p : x < x + 1) by linarith.
  pose proof (grid_point_between x (x + 1) p) as g. strip_truncations.
  exact (tr (g.1; fst g.2)).
Qed.
