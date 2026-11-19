(** Shallow ReLU networks are dense in the continuous functions on an
    interval. Given [f] continuous on [[a, b]] and [ε > 0], uniform
    continuity gives a mesh [δ], and the grid [a + k h] with
    [h = (b - a) / (N + 1) < δ] cuts [[a, b]] into cells on which [f]
    moves by less than [ε]. The interpolant of [f] at the grid is built
    one cell at a time: the [k]-th cell adds the ramp
    [m (relu (x - t_k) - relu (x - t_{k+1}))], two neurons, with [m] the
    slope of the chord over the cell. Left of [t_k] the ramp is zero,
    right of [t_{k+1}] it is the chord's rise, and between it
    interpolates; so on each cell the interpolant is a convex
    combination of the values of [f] at the cell's ends, within [ε] of
    [f]. The interpolant is a sum of neurons, hence piecewise linear by
    [ReluRepresent.relu_sum_pwl], and the shallow network of
    [Feedforward] of the same width by [ReluRepresent.relu_sum_shallow].

    Original; Bach, *Learning Theory from First Principles* (author's
    PDF of May 26, 2025), section 9.3.1, p. 257, for the approximation
    of a continuous function by its piecewise-affine interpolant, on
    [[-R, R]] there and on any [[a, b]] here.

    Contents:
    1. The interpolant on a grid
    2. Density

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Notations OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Positivity Parts Abs Dist
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import ExtremeValue UniformContinuity.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.DeepLearning Require Import Feedforward PiecewiseLinear
  ReluRepresent.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The interpolant on a grid *)

Definition unif_grid (a h : R) (k : nat) : R := a + INR k * h.

Example unif_grid_zero (a h : R) : unif_grid a h 0 = a + 0 * h := idpath.

Lemma unif_grid_S `{ua : Univalence}
  (a h : R) (k : nat) : unif_grid a h (S k) = unif_grid a h k + h.
Proof. unfold unif_grid. change (INR (S k)) with (1 + INR k). cring_paths. Qed.

(** The ramp over the [k]-th cell for each cell below [n]. *)
Fixpoint interp_net `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a h : R) (n : nat) : list (R * R * R)
  := match n with
     | O => nil
     | S k => let m := (f (unif_grid a h (S k)) - f (unif_grid a h k)) / h in
              ((m, 1), - unif_grid a h k) :: ((- m, 1), - unif_grid a h (S k)) :: interp_net f a h k
     end.

Example interp_net_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a h : R) : interp_net f a h 0 = nil := idpath.

Lemma comb_pos `{lem : ExcludedMiddle} `{ua : Univalence}
  (A B P Q : R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B)
  (hP : 0 < P) (hQ : 0 < Q)
  : 0 < A * P + B * Q.
Proof.
  assert (0 ≤ A * P) by (apply Rmult_le_pos; linarith).
  assert (0 ≤ B * Q) by (apply Rmult_le_pos; linarith).
  destruct (Rle_lt_dec A 0) as [hA0 | hA0].
  - assert (0 < B * Q) by (apply Rmult_lt_0_compat; linarith). linarith.
  - assert (0 < A * P) by (apply Rmult_lt_0_compat; linarith). linarith.
Qed.

(** A point of a cell of width [h] interpolated between the values at
    the cell's ends is within [ε] of a value within [ε] of both. *)
Lemma interp_close `{lem : ExcludedMiddle} `{ua : Univalence}
  (p h x fp fq fx eps : R) (hh : 0 < h) (h1 : p ≤ x) (h2 : x ≤ p + h)
  (e1 : Rabs (fp - fx) < eps) (e2 : Rabs (fq - fx) < eps)
  : Rabs (fp + (fq - fp) / h * (x - p) - fx) < eps.
Proof.
  destruct (Rabs_def2 _ _ e1) as [u1 l1]. destruct (Rabs_def2 _ _ e2) as [u2 l2].
  set (u := fp + (fq - fp) / h * (x - p) - fx).
  assert (e : h * u = (p + h - x) * (fp - fx) + (x - p) * (fq - fx)).
  { unfold u. cfield_paths. repeat split; positivity. }
  apply Rabs_def1.
  - assert (k : 0 < eps - u).
    { apply (pos_of_mult_pos_l h); [exact hh|].
      assert (e' : h * (eps - u)
                   = (p + h - x) * (eps - (fp - fx)) + (x - p) * (eps - (fq - fx))).
      { transitivity (h * eps - h * u). { cring_paths. } rewrite e. cring_paths. }
      rewrite e'. apply comb_pos; linarith. }
    linarith.
  - assert (k : 0 < u - - eps).
    { apply (pos_of_mult_pos_l h); [exact hh|].
      assert (e' : h * (u - - eps)
                   = (p + h - x) * ((fp - fx) - - eps) + (x - p) * ((fq - fx) - - eps)).
      { transitivity (h * u + h * eps). { cring_paths. } rewrite e. cring_paths. }
      rewrite e'. apply comb_pos; linarith. }
    linarith.
Qed.

Theorem interp_net_spec `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a h eps : R) (hh : 0 < h) (he : 0 < eps) (n : nat)
  (hstep : forall k, (k < n)%nat -> forall x, unif_grid a h k ≤ x -> x ≤ unif_grid a h (S k)
           -> prod (Rabs (f (unif_grid a h k) - f x) < eps) (Rabs (f (unif_grid a h (S k)) - f x) < eps))
  : prod (forall x, unif_grid a h n ≤ x -> relu_sum (interp_net f a h n) x + f a = f (unif_grid a h n))
      (forall x, a ≤ x -> x ≤ unif_grid a h n
       -> Rabs (relu_sum (interp_net f a h n) x + f a - f x) < eps).
Proof.
  induction n as [|n IH].
  - assert (e0 : unif_grid a h 0 = a) by (unfold unif_grid; cbn; cring_paths).
    rewrite e0. split.
    + intros x _. cbn. cring_paths.
    + intros x h1 h2. rewrite (Rle_antisym _ _ h2 h1). cbn.
      assert (q : 0 + f a - f a = 0) by cring_paths. rewrite q, Rabs_R0. exact he.
  - pose proof (unif_grid_S a h n) as e1.
    destruct (IH (fun k hk => hstep k (lt_succ_r hk))) as [IH1 IH2].
    pose proof (hstep n (leq_refl _)) as hn.
    clear IH hstep.
    set (t0 := unif_grid a h n) in *. set (t1 := unif_grid a h (S n)) in *.
    set (m := (f t1 - f t0) / h).
    assert (unf : forall x, relu_sum (interp_net f a h (S n)) x + f a
                  = m * relu (x - t0) - m * relu (x - t1)
                    + (relu_sum (interp_net f a h n) x + f a)).
    { intro x. cbn. fold t0 t1 m.
      assert (q0 : 1 * x - t0 = x - t0) by cring_paths.
      assert (q1 : 1 * x - t1 = x - t1) by cring_paths. rewrite q0, q1. cring_paths. }
    split.
    (* Right of the cell the ramp is the chord's rise. *)
    + intros x hx. rewrite unf, (IH1 x ltac:(linarith)). unfold relu.
      rewrite (pos_part_of_nonneg (x - t0)) by linarith.
      rewrite (pos_part_of_nonneg (x - t1)) by linarith.
      unfold m. rewrite e1. cfield_paths. repeat split; positivity.
    + intros x h1 h2. rewrite unf.
      destruct (Rle_lt_dec x t0) as [hx0 | hx0].
      (* Left of the cell the ramp is zero. *)
      * unfold relu. rewrite (pos_part_of_nonpos (x - t0)) by linarith.
        rewrite (pos_part_of_nonpos (x - t1)) by linarith.
        assert (q : m * 0 - m * 0 + (relu_sum (interp_net f a h n) x + f a) - f x
                    = relu_sum (interp_net f a h n) x + f a - f x) by cring_paths.
        rewrite q. exact (IH2 x h1 hx0).
      (* On the cell it interpolates. *)
      * rewrite (IH1 x ltac:(linarith)). unfold relu.
        rewrite (pos_part_of_nonneg (x - t0)) by linarith.
        rewrite (pos_part_of_nonpos (x - t1)) by linarith.
        destruct (hn x ltac:(linarith) h2) as [k0 k1].
        assert (q : m * (x - t0) - m * 0 + f t0 - f x
                    = f t0 + (f t1 - f t0) / h * (x - t0) - f x) by (unfold m; cring_paths).
        rewrite q. exact (interp_close t0 h x _ _ _ eps hh ltac:(linarith) ltac:(linarith) k0 k1).
Qed.

(** * 2. Density *)

Theorem relu_universal_1d `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b : R) (hab : a < b)
  (hc : continuous_on f a b) (eps : R) (he : 0 < eps)
  : merely {ns : list (R * R * R) & {d : R &
      forall x, a ≤ x -> x ≤ b -> Rabs (relu_sum ns x + d - f x) < eps}}.
Proof.
  pose proof (Heine_cor2 f a b hc eps he) as hu. strip_truncations.
  destruct hu as [del [hdel hmod]].
  pose proof (archimedes ((b - a) / del)) as hN. strip_truncations. destruct hN as [N hN].
  apply tr.
  (* The grid of [N + 1] cells, of width [h < δ]. *)
  pose proof (INR_S_pos N) as hS.
  set (h := (b - a) / INR (S N)).
  assert (hh : 0 < h) by (apply Rdiv_pos; linarith).
  assert (hend : unif_grid a h (S N) = b).
  { unfold unif_grid, h. cfield_paths. repeat split; positivity. }
  assert (hlt : h < del).
  { assert (e : INR (S N) * (del - h) = del * INR N + del - del * ((b - a) / del)).
    { unfold h. change (INR (S N)) with (1 + INR N). cfield_paths.
      repeat split; positivity. }
    pose proof (Rmult_lt_compat_l del _ _ hdel hN).
    assert (0 < del - h); [|linarith].
    apply (pos_of_mult_pos_l (INR (S N))); [exact hS|]. rewrite e. linarith. }
  assert (ga : forall k, a ≤ unif_grid a h k).
  { intro k. unfold unif_grid.
    assert (0 ≤ INR k * h) by (apply Rmult_le_pos; [apply INR_nonneg | linarith]).
    linarith. }
  assert (gb : forall k, (k < S N)%nat -> unif_grid a h (S k) ≤ b).
  { intros k hk. rewrite <- hend. unfold unif_grid.
    assert (INR (S k) * h ≤ INR (S N) * h); [|linarith].
    apply Rmult_le_compat_r; [linarith | apply INR_le; exact hk]. }
  exists (interp_net f a h (S N)), (f a).
  refine (fun x h1 h2 => snd (interp_net_spec f a h eps hh he (S N) _) x h1 _);
    [| rewrite hend; exact h2].
  (* On each cell [f] moves by less than [ε]. *)
  intros k hk y k1 k2.
  pose proof (unif_grid_S a h k) as e1.
  pose proof (ga k). pose proof (gb k hk).
  split.
  - apply (hmod (unif_grid a h k) y); try linarith.
    apply Rdist_lt_of_bounds; linarith.
  - apply (hmod (unif_grid a h (S k)) y); try linarith.
    apply Rdist_lt_of_bounds; linarith.
Qed.

(** The same, with the shallow network of [Feedforward]. *)
Corollary relu_universal_1d_shallow `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b : R) (hab : a < b)
  (hc : continuous_on f a b) (eps : R) (he : 0 < eps)
  : merely {m : nat & {u : fvec (R := R) m & {w : matrix (R := R) m 1 & {t : fvec (R := R) m &
      {c : R & forall x, a ≤ x -> x ≤ b -> Rabs (shallow relu u w t c (fun _ => x) - f x) < eps}}}}}.
Proof.
  refine (Trunc_functor (-1) _ (relu_universal_1d f a b hab hc eps he)).
  intros [ns [d e]]. destruct (relu_sum_shallow ns) as [u [w [t es]]].
  refine (length ns; (u; (w; (t; (d; fun x h1 h2 => _))))).
  rewrite (es d x). exact (e x h1 h2).
Qed.

Corollary pwl_interpolant `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b : R) (hab : a < b)
  (hc : continuous_on f a b) (eps : R) (he : 0 < eps)
  : merely {g : R -> R & {l : list R & prod (IsPwlOn g a b l)
      (forall x, a ≤ x -> x ≤ b -> Rabs (g x - f x) < eps)}}.
Proof.
  refine (Trunc_functor (-1) _ (relu_universal_1d f a b hab hc eps he)).
  intros [ns [d e]]. destruct (relu_sum_pwl ns a b) as [l hl].
  exact (fun x => relu_sum ns x + d; (l ++ nil;
           (pwl_plus_app _ _ a b l nil hl (pwl_const d a b nil), e))).
Qed.
