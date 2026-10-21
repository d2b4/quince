(** Convex subsets of the reals. A subset [C] of the reals is convex
    when it contains [t * x + (1 - t) * y] for [x] and [y] in [C] and
    [t] in [[0, 1]]: Algebra/Convex's [IsConvex] at [K := R], where the
    whole line and intersections are convex. Closed intervals and the
    half-lines [[0, ∞)] and [(0, ∞)] are convex. A convex subset contains every finite
    convex combination [Σ w i * x i] of its points, with non-negative
    weights [w 0, ..., w n] summing to [1]; the proof splits off the
    last weight and rescales the others by their sum, the step that
    Optimization/Jensen repeats for convex functions.

    Original; Boyd and Vandenberghe, *Convex Optimization*, section 2.1
    (convex sets and convex combinations), for the statements.

    Contents:
    1. Convex subsets
    2. Weights
    3. Finite convex combinations

    Layer: Analysis.
    Dependencies: Algebra Module, Convex; Numbers Linarith; Reals Axioms, Ring, Order,
    Inequalities, Sum; Hierarchy Operations, Notations, HPropLattice, Subsets; HoTT Basics,
    Types, Universes.TruncType, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Universes.TruncType Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets OrderedRing OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities Sum.
From Quince.Algebra Require Import Module Convex.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. Convex subsets

    Convexity is Algebra/Convex's [IsConvex], at the reals as a module
    over themselves, where [scalar t x] is [t * x]. *)

Example isconvex_real (C : R -> HProp)
  : IsConvex R C = forall x y t, C x -> C y -> 0 ≤ t -> t ≤ 1 -> C (t * x + (1 - t) * y)
  := idpath.

(** A convex subset of the reals at a combination, stated with the
    reals' product, so that [ring_paths] and [field_paths] read it. *)
Definition convex_real {C : R -> HProp} (hC : IsConvex R C) (x y t : R)
  : C x -> C y -> 0 ≤ t -> t ≤ 1 -> C (t * x + (1 - t) * y)
  := hC x y t.

(** A combination [t * x + (1 - t) * y] with [t] in [[0, 1]] lies
    between any common bounds of [x] and [y]. *)
Lemma combination_le (x y t b : R) (p : 0 ≤ t) (q : t ≤ 1) (hx : x ≤ b) (hy : y ≤ b)
  : t * x + (1 - t) * y ≤ b.
Proof.
  refine (Rle_rewrite_r _ (Rplus_le_compat _ _ _ _ (Rmult_le_compat_l _ _ _ p hx)
            (Rmult_le_compat_l _ _ _ (sub_nonneg_of_le _ _ q) hy))).
  ring_paths.
Qed.

Lemma le_combination (x y t a : R) (p : 0 ≤ t) (q : t ≤ 1) (hx : a ≤ x) (hy : a ≤ y)
  : a ≤ t * x + (1 - t) * y.
Proof.
  refine (Rle_rewrite_l _ (Rplus_le_compat _ _ _ _ (Rmult_le_compat_l _ _ _ p hx)
            (Rmult_le_compat_l _ _ _ (sub_nonneg_of_le _ _ q) hy))).
  ring_paths.
Qed.

(** The closed interval [[a, b]], written out because its named form,
    Topology/CompactInterval's [closed_interval], is in a layer this
    one does not import. *)
Definition convex_interval_closed (a b : R)
  : IsConvex R (fun x => Build_HProp ((a ≤ x) * (x ≤ b)))
  := fun x y t cx cy p q =>
       (le_combination x y t a p q (fst cx) (fst cy), combination_le x y t b p q (snd cx) (snd cy)).

(** The half-lines [[0, ∞)] and [(0, ∞)], where powers and the Gamma
    function are convex. *)
Definition convex_nonneg : IsConvex R (fun x => Build_HProp (0 ≤ x))
  := fun x y t cx cy p q => le_combination x y t 0 p q cx cy.

Lemma convex_pos : IsConvex R (fun x => Build_HProp (0 < x)).
Proof.
  intros x y t cx cy p q. cbn in cx, cy |- *.
  destruct (Rle_lt_dec x y) as [l | g].
  - pose proof (Rmult_le_pos (1 - t) (y - x) ltac:(linarith) ltac:(linarith)).
    assert (e : t * x + (1 - t) * y = x + (1 - t) * (y - x)) by ring_paths.
    rewrite e. linarith.
  - pose proof (Rmult_le_pos t (x - y) p ltac:(linarith)).
    assert (e : t * x + (1 - t) * y = y + t * (x - y)) by ring_paths.
    rewrite e. linarith.
Qed.

(** * 2. Weights *)

Lemma Rplus_nonneg_zero (a b : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a + b = 0) : a = 0.
Proof.
  apply Rle_antisym; [| exact ha].
  exact (Rle_rewrite_r e (Rle_plus_nonneg a b hb)).
Qed.

Lemma sum_nonneg_zero (w : nat -> R) (hw : forall i, 0 ≤ w i) (n : nat)
  (z : sum_f_R0 w n = 0) (i : nat) (p : (i <= n)%nat)
  : w i = 0.
Proof.
  revert i p z. induction n as [| n IH]; intros i p z.
  - destruct (path_zero_leq_zero_r _ p)^. exact ((Rplus_0_l _)^ @ z).
  - pose proof (Rplus_nonneg_zero _ _ (cond_pos_sum w n hw) (hw (S n)) z) as zn.
    destruct (leq_succ_dichotomy p) as [e | q].
    + destruct e^. refine (Rplus_nonneg_zero _ _ (hw (S n)) (cond_pos_sum w n hw) _).
      exact (Rplus_comm _ _ @ z).
    + exact (IH i q zn).
Qed.

Lemma sum_zero_weights (w g : nat -> R) (hw : forall i, 0 ≤ w i) (n : nat)
  (z : sum_f_R0 w n = 0)
  : sum_f_R0 (fun i => w i * g i) n = 0.
Proof.
  refine (sum_eq _ (fun _ => 0) n _ @ sum_cte 0 n @ _).
  - intros i p. rewrite (sum_nonneg_zero w hw n z i p). ring_paths.
  - ring_paths.
Qed.

(** Rescaling the weights by a non-zero [s]. *)
Lemma sum_rescale (w g : nat -> R) (n : nat) (s : R) (ps : s <> 0)
  : sum_f_R0 (fun i => w i * g i) n = s * sum_f_R0 (fun i => (/ s * w i) * g i) n.
Proof.
  refine (_ @ sum_f_R0_scal _ n s). apply sum_eq. intros i _.
  refine (_ @ (ap (fun u => u * (w i * g i)) (Rinv_l s ps))^ @ _); ring_paths.
Qed.

Lemma sum_rescale_one (w : nat -> R) (n : nat) (ps : 0 < sum_f_R0 w n)
  : sum_f_R0 (fun i => / sum_f_R0 w n * w i) n = 1.
Proof. exact (sum_f_R0_scal w n _ @ Rinv_l_left _ (Rlt_neq _ ps)). Qed.

(** * 3. Finite convex combinations *)

Theorem convex_combination (C : R -> HProp) (hC : IsConvex R C) (n : nat) (w x : nat -> R)
  (hw : forall i, 0 ≤ w i) (s1 : sum_f_R0 w n = 1) (hx : forall i, (i <= n)%nat -> C (x i))
  : C (sum_f_R0 (fun i => w i * x i) n).
Proof.
  revert w hw s1 hx. induction n as [| n IH]; intros w hw s1 hx.
  - change (C (0 + w 0%nat * x 0%nat)).
    rewrite ((Rplus_0_l _)^ @ s1). refine (transport C _ (hx 0%nat (leq_refl _))). ring_paths.
  - pose (s := sum_f_R0 w n). change (s + w (S n) = 1) in s1.
    assert (t1 : w (S n) = 1 - s) by (rewrite <- s1; ring_paths).
    change (C (sum_f_R0 (fun i => w i * x i) n + w (S n) * x (S n))).
    rewrite t1. destruct (cond_pos_sum w n hw) as [pos | z].
    + pose (v := fun i => / s * w i).
      assert (y : C (sum_f_R0 (fun i => v i * x i) n)).
      { refine (IH v (fun i => Rmult_le_pos _ _ (Rlt_le_incl _ _ (Rinv_pos _ pos)) (hw i))
                  (sum_rescale_one w n pos) (fun i p => hx i (leq_succ_r p))). }
      rewrite (sum_rescale w x n s (Rlt_neq _ pos)).
      refine (convex_real hC _ _ s y (hx (S n) (leq_refl _)) (Rlt_le_incl _ _ pos) _).
      exact (Rle_rewrite_r s1 (Rle_plus_nonneg _ _ (hw (S n)))).
    + rewrite (sum_zero_weights w x hw n z^). change (C (0 + (1 - s) * x (S n))).
      assert (e1 : 1 - s = 1) by (unfold s; rewrite <- z; ring_paths). rewrite e1.
      refine (transport C _ (hx (S n) (leq_refl _))). ring_paths.
Qed.
