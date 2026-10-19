(** The clamped sign and Dvoretzky's recursion along one path. The
    clamp of [u] to [[-1, 1]] is the sign of [u] where [|u| ≥ 1], and is
    a composite of maxima. If [0 < a], [|y| ≤ a] and
    [|t| ≤ max (al, (1 + b) x - g)], then with [A = max (a, al)] and [s]
    the clamp of [t / a], [|t + y| ≤ max (2 A, (1 + b) x + y s - g)]:
    where [|t| ≤ A] the sum is at most [2 A], and elsewhere [t + y] has
    the sign [s] of [t], so [|t + y| = |t| + s y]. Along a path with
    [xₙ₊₁ = tₙ + yₙ], the noise eventually below [aₙ → 0] and [Σ yₙ sₙ]
    convergent, the lemma of Derman and Sacks then gives [xₙ → 0]. For
    Dvoretzky's theorem in the almost-sure form. Example: the clamp of
    two.

    Re-proved from FormalML QLearn/Dvoretzky (the bound [Haux] inside
    [Dvoretzky_DS]; lines 1835-1904 read; Koundinya Vajjha, Avraham
    Shinnar, Barry Trager, Vasily Pestun, Nathan Fulton; IBM's FormalML
    project).
    Changes: the sign replaced by the clamp of [t / a], which agrees
    with it where [|t| > max (a, al)] and needs no case on [t = 0]; the
    pathwise part of [Dvoretzky_DS] (lines 1874-1904) stated for real
    sequences, so that every form of the theorem shares it.

    Contents:
    1. The clamp and the step
    2. Along a path
    3. Examples

    Layer: Analysis.
    Dependencies: DermanSacks, ProductDivergent, Series, LimitOrder,
    LimitAlgebra, Sequences; Numbers Linarith; Reals Axioms, Ring,
    Order, Inequalities, Abs, AbsTriangle, Dist, MinMax; Hierarchy
    Operations, Notations, OrderedRing, RangeSum; HoTT Basics,
    Truncations, Spaces.Nat.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations OrderedRing RangeSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder Series ProductDivergent
  DermanSacks.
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

  (** Where [|t| > max (a, al)] and [|y| ≤ a], [t + y] has the sign of [t], which the clamp
      of [t / a] is. *)
  Lemma step_bound (t y a al xa b g : R) (ha : 0 < a) (hy : Rabs y ≤ a)
    (ht : Rabs t ≤ Rmax al ((1 + b) * xa - g))
    : Rabs (t + y) ≤ Rmax (2 * Rmax a al) ((1 + b) * xa + y * clamp (/ a * t) - g).
  Proof.
    pose proof (Rle_abs y) as y1. pose proof (Rle_abs (- y)) as y2. rewrite Rabs_Ropp in y2.
    pose proof (Rmax_l a al) as m1. pose proof (Rmax_r a al) as m2.
    destruct (Rle_lt_dec (Rabs t) (Rmax a al)) as [c | c].
    - refine (Rle_trans _ _ _ (Rabs_triang t y) (Rle_trans _ _ _ _ (Rmax_l _ _))). linarith.
    - assert (w : Rabs t ≤ (1 + b) * xa - g).
      { destruct (Rle_lt_dec al ((1 + b) * xa - g)) as [d | d].
        - rewrite (Rmax_right _ _ d) in ht. exact ht.
        - rewrite (Rmax_left _ _ (Rlt_le_incl _ _ d)) in ht. linarith. }
      refine (Rle_trans _ _ _ _ (Rmax_r _ _)).
      assert (ia : / a * a = 1) by (field_paths; exact (Rlt_Req_neq' _ ha)).
      pose proof (Rlt_le_incl _ _ (Rinv_pos _ ha)) as ia0.
      destruct (Rle_lt_dec 0 t) as [s | s].
      + rewrite (Rabs_pos_eq _ s) in c, w.
        assert (k : 1 ≤ / a * t).
        { rewrite <- ia. apply (Rmult_le_compat_l _ _ _ ia0). linarith. }
        rewrite (clamp_one _ k), (Rabs_pos_eq (t + y) ltac:(linarith)).
        assert (e : y * 1 = y) by ring_paths. rewrite e. linarith.
      + rewrite (Rabs_left _ s) in c, w.
        assert (k : / a * t ≤ - (1 : R)).
        { assert (e : - (1 : R) = / a * - a) by (field_paths; exact (Rlt_Req_neq' _ ha)).
          rewrite e. apply (Rmult_le_compat_l _ _ _ ia0). linarith. }
        rewrite (clamp_neg_one _ k), (Rabs_left (t + y) ltac:(linarith)).
        assert (e : y * - (1 : R) = - y) by ring_paths. rewrite e. linarith.
  Qed.
End Step.

(** * 2. Along a path *)

Lemma Un_cv_abs_0 (u : nat -> R) (h : Un_cv (fun n => Rabs (u n)) 0) : Un_cv u 0.
Proof.
  intros eps he. pose proof (h eps he) as w. strip_truncations. destruct w as [N hN].
  apply tr. exists N. intros n hn. specialize (hN n hn). unfold Rdist in *.
  assert (e1 : Rabs (u n) - 0 = Rabs (u n)) by ring_paths. assert (e2 : u n - 0 = u n) by ring_paths.
  rewrite e1, Rabs_Rabsolu in hN. rewrite e2. exact hN.
Qed.

(** The recursion [xₙ₊₁ = tₙ + yₙ] along one path: with the noise [yₙ] eventually below
    thresholds [aₙ → 0] and the signed noise summable, [xₙ → 0]. *)
Theorem dvoretzky_path (x t y a al b g : nat -> R) (ha : forall n, 0 < a n)
  (hal0 : forall n, 0 ≤ al n) (hb0 : forall n, 0 ≤ b n) (hg0 : forall n, 0 ≤ g n)
  (hrec : forall n, x (S n) = t n + y n) (N : nat)
  (ht : forall n, (N <= n)%nat -> Rabs (t n) ≤ Rmax (al n) ((1 + b n) * Rabs (x n) - g n))
  (hy : forall n, (N <= n)%nat -> Rabs (y n) ≤ a n)
  (hacv : Un_cv a 0) (halcv : Un_cv al 0) (lb : R) (hb : infinite_sum b lb)
  (hg : cv_infty (sum_range g)) (ls : R) (hs : infinite_sum (fun n => y n * clamp (/ a n * t n)) ls)
  : Un_cv x 0.
Proof.
  apply Un_cv_abs_0.
  assert (m0 : forall n, 0 ≤ Rmax (a n) (al n))
    by (intro n; pose proof (ha n); pose proof (Rmax_l (a n) (al n)); linarith).
  assert (pc : Un_cv (fun n => a n + al n) 0).
  { pose proof (CV_plus _ _ _ _ hacv halcv) as c. assert (e' : (0:R) + 0 = 0) by ring_paths.
    rewrite e' in c. exact c. }
  assert (mcv : Un_cv (fun n => 2 * Rmax (a n) (al n)) 0).
  { assert (e : 2 * (0 : R) = 0) by ring_paths. rewrite <- e. apply CV_scal.
    refine (Un_cv_squeeze (fun _ => 0) _ (fun n => a n + al n) _ (Un_cv_const _) pc m0 (fun n => _)).
    pose proof (ha n). pose proof (hal0 n). apply Rmax_lub; linarith. }
  (* [|xₙ|] follows the recursion of Derman and Sacks from [N] on *)
  refine (derman_sacks (fun n => 2 * Rmax (a n) (al n)) b g (fun n => y n * clamp (/ a n * t n))
            (fun n => Rabs (x n)) (fun n => _) hb0 hg0 (fun n => Rabs_pos _) mcv lb hb ls hs hg N
            (fun n hn => _)).
  - pose proof (m0 n). linarith.
  - rewrite hrec. exact (step_bound _ _ _ _ _ _ _ (ha n) (hy n hn) (ht n hn)).
Qed.

(** * 3. Examples *)

Example clamp_two : clamp 2 = 1.
Proof. apply clamp_one. linarith. Qed.
