(** The clamped sign and one step of Dvoretzky's recursion. The clamp
    of [u] to [[-1, 1]] is the sign of [u] where [|u| ≥ 1], and is a
    composite of maxima. If [|y| ≤ A], [al ≤ A] and
    [|t| ≤ max (al, (1 + b) x - g)], then
    [|t + y| ≤ max (2 A, (1 + b) x + y s - g)] with [s] the clamp of
    [t / A]: where [|t| ≤ A] the sum is at most [2 A], and elsewhere
    [t + y] has the sign [s] of [t], so [|t + y| = |t| + s y]. For
    Dvoretzky's theorem in the almost-sure form. Example: the clamp of
    two.

    Re-proved from FormalML QLearn/Dvoretzky (the bound [Haux] inside
    [Dvoretzky_DS]; lines 1835-1873 read; Koundinya Vajjha, Avraham
    Shinnar, Barry Trager, Vasily Pestun, Nathan Fulton; IBM's FormalML
    project).
    Changes: the sign replaced by the clamp of [t / A], which agrees
    with it where [|t| > A] and needs no case on [t = 0].

    Contents:
    1. The clamp and the step
    2. Examples

    Layer: Analysis.
    Dependencies: Numbers Linarith; Reals Axioms, Ring, Order,
    Inequalities, Abs, AbsTriangle, MinMax; Hierarchy Operations,
    Notations, OrderedRing; HoTT Basics.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle MinMax.
From Quince.Numbers Require Import Linarith.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. The clamp and the step *)

Section Step.
  (** [u] clamped to [[-1, 1]]: the sign of [u] where [|u| ≥ 1]. *)
  Definition clamp (u : R) : R := Rmax (- (1 : R)) (- Rmax (- (1 : R)) (- u)).

  Lemma clamp_one (u : R) (h : 1 ≤ u) : clamp u = 1.
  Proof.
    unfold clamp. rewrite (Rmax_left (- (1 : R)) (- u) ltac:(linarith)).
    assert (e : - - (1 : R) = 1) by ring_paths. rewrite e. apply Rmax_right. linarith.
  Qed.

  Lemma clamp_neg_one (u : R) (h : u ≤ - (1 : R)) : clamp u = - (1 : R).
  Proof.
    unfold clamp. rewrite (Rmax_right (- (1 : R)) (- u) ltac:(linarith)).
    assert (e : - - u = u) by ring_paths. rewrite e. exact (Rmax_left _ _ h).
  Qed.

  Lemma clamp_abs (u : R) : Rabs (clamp u) ≤ 1.
  Proof.
    unfold clamp. apply Rabs_le.
    - exact (Rmax_l _ _).
    - apply Rmax_lub; [linarith |]. pose proof (Rmax_l (- (1 : R)) (- u)). linarith.
  Qed.

  (** Where [|t| > A ≥ |y|], [t + y] has the sign of [t], which the clamp of [t / A] is. *)
  Lemma step_bound (t y A al xa b g : R) (hA : 0 < A) (hal : al ≤ A) (hy : Rabs y ≤ A)
    (ht : Rabs t ≤ Rmax al ((1 + b) * xa - g))
    : Rabs (t + y) ≤ Rmax (2 * A) ((1 + b) * xa + y * clamp (/ A * t) - g).
  Proof.
    pose proof (Rle_abs y) as y1. pose proof (Rle_abs (- y)) as y2. rewrite Rabs_Ropp in y2.
    destruct (Rle_lt_dec (Rabs t) A) as [c | c].
    - refine (Rle_trans _ _ _ (Rabs_triang t y) (Rle_trans _ _ _ _ (Rmax_l _ _))). linarith.
    - assert (w : Rabs t ≤ (1 + b) * xa - g).
      { destruct (Rle_lt_dec al ((1 + b) * xa - g)) as [d | d].
        - rewrite (Rmax_right _ _ d) in ht. exact ht.
        - rewrite (Rmax_left _ _ (Rlt_le_incl _ _ d)) in ht. linarith. }
      refine (Rle_trans _ _ _ _ (Rmax_r _ _)).
      assert (iA : / A * A = 1) by (field_paths; exact (Rlt_Req_neq' _ hA)).
      pose proof (Rlt_le_incl _ _ (Rinv_pos _ hA)) as iA0.
      destruct (Rle_lt_dec 0 t) as [s | s].
      + rewrite (Rabs_pos_eq _ s) in c, w.
        assert (k : 1 ≤ / A * t)
          by (rewrite <- iA; exact (Rmult_le_compat_l _ _ _ iA0 (Rlt_le_incl _ _ c))).
        rewrite (clamp_one _ k), (Rabs_pos_eq (t + y) ltac:(linarith)).
        assert (e : y * 1 = y) by ring_paths. rewrite e. linarith.
      + rewrite (Rabs_left _ s) in c, w.
        assert (k : / A * t ≤ - (1 : R)).
        { assert (e : - (1 : R) = / A * - A) by (field_paths; exact (Rlt_Req_neq' _ hA)).
          rewrite e. apply (Rmult_le_compat_l _ _ _ iA0). linarith. }
        rewrite (clamp_neg_one _ k), (Rabs_left (t + y) ltac:(linarith)).
        assert (e : y * - (1 : R) = - y) by ring_paths. rewrite e. linarith.
  Qed.
End Step.

(** * 2. Examples *)

Example clamp_two : clamp 2 = 1.
Proof. apply clamp_one. linarith. Qed.
