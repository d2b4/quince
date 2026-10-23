(** Duality of linear programs over an ordered field. The primal
    program maximises [c · x] subject to [A x ≤ b] and [x ≥ 0]; its
    dual minimises [b · y] subject to [Aᵀ y ≥ c] and [y ≥ 0]. Weak
    duality: for feasible [x] and [y], [c · x ≤ b · y], so feasible
    points of equal value are both optimal. Strong duality: when both
    programs are feasible, both have optimal solutions, of equal value.
    The proof applies Farkas's lemma (Optimization/Farkas) to the
    system in [(x, y)] of Optimization/LPStacked, which stacks the two
    programs' constraints with [b · y ≤ c · x]: a solution is a pair of optimal solutions by weak
    duality, and a certificate of infeasibility contradicts the
    feasibility of the two programs.

    Original, over Optimization/Farkas; the stacked system is the
    textbook route from Farkas's lemma to strong duality. Mathlib (at
    the commit the ledger records) has no duality of linear programs.

    Contents:
    1. The two programs, and weak duality
    2. Strong duality

    Layer: Optimization.
    Dependencies: Optimization LinearCone, Farkas, LPStacked;
    LinearAlgebra DotProduct, BlockVector; Numbers Linarith; Algebra
    Module,
    FreeModule, Matrix, MatrixRing, MatrixTranspose, CRingTactic;
    Hierarchy Operations, Notations, Orders, Monoid, Ring, Field,
    DecField, OrderedRing, OrderedField; HoTT Basics, Types, Spaces.Nat,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field DecField
  OrderedRing OrderedField.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing MatrixTranspose
  CRingTactic.
From Quince.LinearAlgebra Require Import DotProduct BlockVector.
From Quince.Optimization Require Import LinearCone Farkas LPStacked.
Local Open Scope hierarchy_scope.

Section Duality.

  Context {F : Type} `{IsOrderedField F} `{Funext}.
  Context {m n : nat} (A : matrix (R := F) m n) (b : fvec (R := F) m) (c : fvec (R := F) n).

  (** * 1. The two programs, and weak duality *)

  Definition primal_feasible (x : fvec n) : Type
    := (forall i, matrix_apply A x i ≤ b i) * (forall j, 0 ≤ x j).

  Definition dual_feasible (y : fvec m) : Type
    := (forall j, c j ≤ matrix_apply (matrix_transpose A) y j) * (forall i, 0 ≤ y i).

  Definition primal_optimal (x : fvec n) : Type
    := primal_feasible x * (forall x', primal_feasible x' -> dot c x' ≤ dot c x).

  Definition dual_optimal (y : fvec m) : Type
    := dual_feasible y * (forall y', dual_feasible y' -> dot b y ≤ dot b y').

  Example primal_feasible_row (x : fvec n) (h : primal_feasible x) (i : Fin m)
    : dot (A i) x ≤ b i := fst h i.

  Example dual_feasible_column (y : fvec m) (h : dual_feasible y) (j : Fin n)
    : c j ≤ dot (fun l => A l j) y := fst h j.

  Example primal_optimal_feasible (x : fvec n) (h : primal_optimal x) : primal_feasible x
    := fst h.

  Example dual_optimal_feasible (y : fvec m) (h : dual_optimal y) : dual_feasible y := fst h.

  Lemma dot_nonneg {k : nat} (u v : fvec (R := F) k) (hu : forall i, 0 ≤ u i)
    (hv : forall i, 0 ≤ v i) : 0 ≤ dot u v.
  Proof.
    exact (transport (fun w => w ≤ _) (dot_zero_r u) (dot_le_of_le u _ v hu hv)).
  Qed.

  Theorem weak_duality (x : fvec n) (y : fvec m) (hx : primal_feasible x)
    (hy : dual_feasible y) : dot c x ≤ dot b y.
  Proof.
    pose proof (dot_le_of_le x _ _ (snd hx) (fst hy)) as p.
    pose proof (dot_le_of_le y _ _ (snd hy) (fst hx)) as q.
    pose proof (dot_matrix_apply A x y).
    pose proof (dot_comm c x). pose proof (dot_comm y (matrix_apply A x)).
    pose proof (dot_comm b y).
    linarith.
  Qed.

  Corollary optimal_of_value_eq (x : fvec n) (y : fvec m) (hx : primal_feasible x)
    (hy : dual_feasible y) (e : dot c x = dot b y) : primal_optimal x * dual_optimal y.
  Proof.
    refine ((hx, fun x' hx' => _), (hy, fun y' hy' => _)).
    - pose proof (weak_duality x' y hx' hy). linarith.
    - pose proof (weak_duality x y' hx hy'). linarith.
  Qed.

  (** * 2. Strong duality *)

  Theorem strong_duality (x0 : fvec n) (y0 : fvec m) (hx0 : primal_feasible x0)
    (hy0 : dual_feasible y0)
    : {x : fvec n & {y : fvec m &
        prod (primal_optimal x) (prod (dual_optimal y) (dot c x = dot b y))}}.
  Proof.
    destruct (farkas_alternative (lp_matrix A b c) (lp_bound b c)) as [[z hz] | [r [hr [e k]]]].
    - pose (x := fun j => z (fin_l n m j)). pose (y := fun i => z (fin_r n m i)).
      assert (hz' : forall k, matrix_apply (lp_matrix A b c) (fin_app n m x y) k ≤ (lp_bound b c) k).
      { intro k. refine (transport (fun z' => matrix_apply (lp_matrix A b c) z' k ≤ (lp_bound b c) k) _ (hz k)).
        exact (path_forall _ _ (fin_app_eta n m z))^. }
      assert (hx : primal_feasible x).
      { split; intro i.
        - pose proof (hz' (lp_ix_primal i)) as h. rewrite lp_apply_primal in h.
          unfold lp_bound, lp_ix_primal in h. rewrite fin_app_l in h. exact h.
        - pose proof (hz' (lp_ix_xnonneg i)) as h. rewrite lp_apply_xnonneg in h.
          unfold lp_bound, lp_ix_xnonneg in h. rewrite fin_app_r, fin_app_l in h.
          change (- x i ≤ 0) in h. linarith. }
      assert (hy : dual_feasible y).
      { split; intro i.
        - pose proof (hz' (lp_ix_dual i)) as h. rewrite lp_apply_dual in h.
          unfold lp_bound, lp_ix_dual in h. rewrite !fin_app_r, fin_app_l in h.
          change (- matrix_apply (matrix_transpose A) y i ≤ - c i) in h. linarith.
        - pose proof (hz' (lp_ix_ynonneg i)) as h. rewrite lp_apply_ynonneg in h.
          unfold lp_bound, lp_ix_ynonneg in h. rewrite !fin_app_r, fin_app_l in h.
          change (- y i ≤ 0) in h. linarith. }
      pose proof (hz' lp_ix_gap) as h. rewrite lp_apply_gap, lp_bound_gap in h.
      pose proof (weak_duality x y hx hy) as w.
      assert (ev : dot c x = dot b y) by (apply (antisymmetry le); [exact w | linarith]).
      destruct (optimal_of_value_eq x y hx hy ev) as [ox oy].
      exact (x; (y; (ox, (oy, ev)))).
    - pose (u := fun i => r (lp_ix_primal i)). pose (v := fun j => r (lp_ix_xnonneg j)).
      pose (w := fun j => r (lp_ix_dual j)). pose (s := fun i => r (lp_ix_ynonneg i)).
      pose (t := r lp_ix_gap).
      pose proof (lp_certificate_identity A b c r e w u) as i1. rewrite (dot_comm c), (dot_comm b) in i1.
      pose proof (lp_certificate_identity A b c r e x0 0) as i2. rewrite (dot_zero_r b) in i2.
      pose proof (lp_certificate_identity A b c r e 0 y0) as i3. rewrite (dot_zero_r c) in i3.
      pose proof (lp_bound_value b c r) as kv.
      pose proof (dot_matrix_apply A w u). pose proof (dot_comm w (matrix_apply (matrix_transpose A) u)).
      pose proof (dot_matrix_apply (matrix_transpose A) 0 w). pose proof (dot_matrix_apply A 0 u).
      pose proof (dot_zero_l (matrix_apply A w)). pose proof (dot_zero_l (matrix_apply (matrix_transpose A) u)).
      pose proof (dot_zero_l s). pose proof (dot_zero_l v).
      pose proof (dot_nonneg w v (fun _ => hr _) (fun _ => hr _)).
      pose proof (dot_nonneg u s (fun _ => hr _) (fun _ => hr _)).
      pose proof (dot_nonneg x0 v (snd hx0) (fun _ => hr _)).
      pose proof (dot_nonneg y0 s (snd hy0) (fun _ => hr _)).
      pose proof (dot_le_of_le u _ _ (fun _ => hr _) (fst hx0)). pose proof (dot_comm (matrix_apply A x0) u).
      pose proof (dot_le_of_le w _ _ (fun _ => hr _) (fst hy0)).
      pose proof (dot_comm (matrix_apply (matrix_transpose A) y0) w).
      pose proof (weak_duality x0 y0 hx0 hy0).
      change (matrix_transpose (matrix_transpose A)) with A in *.
      subst u v w s t. destruct (le_lt_dec (r lp_ix_gap) 0) as [kt | kt].
      + assert (q : 0 ≤ (- r lp_ix_gap) * (dot b y0 - dot c x0)).
        { apply ordered_ring_mult_nonneg; linarith. }
        assert (z : Empty) by linarith. destruct z.
      + assert (q : 0 < r lp_ix_gap * (dot (fun j => r (lp_ix_dual j)) c
                                       - dot (fun i => r (lp_ix_primal i)) b)).
        { apply strict_ordered_ring_mult_pos; [exact kt | linarith]. }
        assert (z : Empty) by linarith. destruct z.
  Qed.

End Duality.
