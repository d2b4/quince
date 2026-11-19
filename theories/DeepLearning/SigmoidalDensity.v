(** Shallow networks with a sigmoidal activation are dense in the
    continuous functions on an interval, by an explicit network. For [f]
    continuous on [[a, b]] and the grid [t_k = a + k h], the network

      [f(a) σ(w (x - (a - h))) + Σ_{k<n} (f(t_{k+1}) - f(t_k)) σ(w (x - t_{k+1}))]

    with a steep [σ] is close to the step network, which at [x] sums the
    increments of [f] up to the last node left of [x]. The error bound is
    proved by induction over the terms, with three cases for where [x]
    lies against the last node [t_n]: past [t_n + h] every term is near
    its step value; within [h] of [t_n] the last term is only bounded,
    by [σ]'s bound times one increment; left of [t_n] the error is that
    of [n - 1] terms, plus one increment where [x] lies within [h] of
    [t_{n-1}]. So no step locates the cell of [x]. With [h = (b - a) / n]
    the network is the one of Costarelli and Spigler, in the indexing
    of the AFP entry below with [x_{k+1} = t_k].

    Original; the AFP entry *Sigmoid_Universal_Approximation* (BSD,
    document of October 26, 2026), theorem
    [sigmoidal-approximation-theorem], p. 25, and arXiv 2512.03635v1,
    Lemma 6.1, p. 7, and Theorem 6.2, pp. 7-8, for the statement;
    Costarelli and Spigler, Anal. Theory Appl. 29 (2013), not read
    (closed). [sigmoidal_approximation] is Theorem 6.2 with the paper's
    [N > 0] as [S N], under [ExcludedMiddle], and its [N] and [w]
    exist merely.

    Contents:
    1. The network and its error
    2. Density

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import RangeSum FinBlocks Notations OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs AbsTriangle Dist
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import ExtremeValue UniformContinuity.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.DeepLearning Require Import Feedforward ReluDensity Sigmoidal.

Local Open Scope hierarchy_scope.

(** * 1. The network and its error *)

Definition cs_net (sigma f : R -> R) (a h : R) (n : nat) (w x : R) : R
  := f a * sigma (w * (x - (a - h)))
     + sum_range (fun k => (f (unif_grid a h (S k)) - f (unif_grid a h k))
                           * sigma (w * (x - unif_grid a h (S k)))) n.

Example cs_net_zero (sigma f : R -> R) (a h w x : R)
  : cs_net sigma f a h 0 w x = f a * sigma (w * (x - (a - h))) + 0
  := idpath.

Lemma cs_net_S `{ua : Univalence} (sigma f : R -> R) (a h : R) (n : nat) (w x : R)
  : cs_net sigma f a h (S n) w x
    = cs_net sigma f a h n w x
      + (f (unif_grid a h (S n)) - f (unif_grid a h n)) * sigma (w * (x - unif_grid a h (S n))).
Proof. unfold cs_net. rewrite sum_range_succ. cring_paths. Qed.

Section Error.

  Context (sigma f : R -> R) (a h w M eta eps' : R) (hh : 0 < h) (heta : 0 ≤ eta) (he' : 0 ≤ eps').

  Let t := unif_grid a h.
  Let e `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) := Rabs (f a) * eps' + INR n * (eta * eps').

  Lemma sigma_shift_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hM : forall z, Rabs (sigma z) ≤ M) (z : R) : Rabs (sigma z - 1) ≤ M + 1.
  Proof.
    eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp, Rabs_R1. pose proof (hM z). linarith.
  Qed.

  (** Past [t_n + h], within [h] of [t_n], and between [a] and [t_n]. *)
  Theorem cs_error `{lem : ExcludedMiddle} `{ua : Univalence}
      (hM : forall z, Rabs (sigma z) ≤ M) (h1 : forall z, h ≤ z -> Rabs (sigma (w * z) - 1) ≤ eps')
      (h0 : forall z, z ≤ - h -> Rabs (sigma (w * z)) ≤ eps') (n : nat)
    (hmod : forall k, (k < n)%nat -> forall x, t k ≤ x -> x ≤ t (S k)
            -> Rabs (f x - f (t k)) ≤ eta)
    : prod (forall x, t n + h ≤ x -> Rabs (cs_net sigma f a h n w x - f (t n)) ≤ e n)
      (prod (forall x, t n ≤ x -> x ≤ t n + h
             -> Rabs (cs_net sigma f a h n w x - f (t n)) ≤ e n + (M + 1) * eta)
       (forall x, a ≤ x -> x ≤ t n
        -> Rabs (cs_net sigma f a h n w x - f x) ≤ e n + (2 * M + 3) * eta)).
  Proof.
    assert (hM0 : 0 ≤ M) by (pose proof (hM 0); pose proof (Rabs_pos (sigma 0)); linarith).
    assert (0 ≤ eta * eps') by (apply Rmult_le_pos; assumption).
    assert (0 ≤ (M + 1) * eta) by (apply Rmult_le_pos; linarith).
    assert (0 ≤ M * eta) by (apply Rmult_le_pos; linarith).
    induction n as [|n IH].
    - assert (e0 : t 0 = a) by (unfold t, unif_grid; cbn; cring_paths).
      assert (en : e 0 = Rabs (f a) * eps') by (unfold e; cbn; cring_paths).
      rewrite e0, en.
      assert (base : forall x, a ≤ x
                -> Rabs (cs_net sigma f a h 0 w x - f a) ≤ Rabs (f a) * eps').
      { intros x hx. cbn.
        assert (q : f a * sigma (w * (x - (a - h))) + 0 - f a
                    = f a * (sigma (w * (x - (a - h))) - 1)) by cring_paths.
        rewrite q. apply Rabs_mult_le; [apply Rle_refl | apply h1; linarith]. }
      refine (_, (_, _)).
      + intros x hx. apply base. linarith.
      + intros x hx _. pose proof (base x hx). linarith.
      + intros x hx hx'. rewrite (Rle_antisym _ _ hx' hx). pose proof (base a (Rle_refl _)). linarith.
    - destruct (IH (fun k hk => hmod k (lt_succ_r hk))) as [I1 [I2 I3]].
      pose proof (hmod n (leq_refl _)) as hn. clear IH hmod.
      assert (e1 : t (S n) = t n + h) by exact (unif_grid_S a h n).
      assert (en : e (S n) = e n + eta * eps') by (unfold e; cbn; cring_paths).
      rewrite en.
      assert (hD : Rabs (f (t (S n)) - f (t n)) ≤ eta) by (apply hn; linarith).
      set (D := f (t (S n)) - f (t n)) in *.
      set (s := fun x => sigma (w * (x - t (S n)))).
      assert (unf : forall x, cs_net sigma f a h (S n) w x = cs_net sigma f a h n w x + D * s x).
      { intro x. exact (cs_net_S sigma f a h n w x). }
      (* Past [t_{n+1}]: the new term is near [D]. *)
      assert (far : forall x, t n + h ≤ x -> Rabs (D * (s x - 1)) ≤ eta * (M + 1)).
      { intros x hx. apply Rabs_mult_le; [exact hD | apply (sigma_shift_le hM)]. }
      refine (_, (_, _)).
      + intros x hx. rewrite unf.
        assert (q : cs_net sigma f a h n w x + D * s x - f (t (S n))
                    = (cs_net sigma f a h n w x - f (t n)) + D * (s x - 1))
          by (unfold D; cring_paths).
        rewrite q. eapply Rle_trans; [apply Rabs_triang|].
        pose proof (I1 x ltac:(linarith)).
        assert (Rabs (D * (s x - 1)) ≤ eta * eps')
          by (apply Rabs_mult_le; [exact hD | apply h1; linarith]).
        linarith.
      + intros x hx hx'. rewrite unf.
        assert (q : cs_net sigma f a h n w x + D * s x - f (t (S n))
                    = (cs_net sigma f a h n w x - f (t n)) + D * (s x - 1))
          by (unfold D; cring_paths).
        rewrite q. eapply Rle_trans; [apply Rabs_triang|].
        pose proof (I1 x ltac:(linarith)). pose proof (far x ltac:(linarith)).
        assert (q' : eta * (M + 1) = (M + 1) * eta) by cring_paths. linarith.
      + intros x hx hx'. rewrite unf.
        destruct (Rle_lt_dec x (t n)) as [hl | hl].
        (* Left of [t_n]: the new term is near [0]. *)
        * assert (q : cs_net sigma f a h n w x + D * s x - f x
                      = (cs_net sigma f a h n w x - f x) + D * s x) by cring_paths.
          rewrite q. eapply Rle_trans; [apply Rabs_triang|].
          pose proof (I3 x hx hl).
          assert (Rabs (D * s x) ≤ eta * eps')
            by (apply Rabs_mult_le; [exact hD | apply h0; linarith]).
          linarith.
        (* Within [h] of [t_n]: the new term is bounded. *)
        * assert (q : cs_net sigma f a h n w x + D * s x - f x
                      = (cs_net sigma f a h n w x - f (t n)) + D * s x + (f (t n) - f x))
            by cring_paths.
          rewrite q. eapply Rle_trans; [apply Rabs_triang|].
          eapply Rle_trans; [apply Rplus_le_compat_r, Rabs_triang|].
          pose proof (I2 x ltac:(linarith) ltac:(linarith)).
          assert (Rabs (D * s x) ≤ eta * M) by (apply Rabs_mult_le; [exact hD | apply hM]).
          assert (Rabs (f (t n) - f x) ≤ eta)
            by (rewrite Rabs_minus_sym; apply hn; linarith).
          assert (q' : eta * M = M * eta) by cring_paths.
          assert (q'' : (2 * M + 3) * eta = 2 * (M * eta) + 3 * eta) by cring_paths.
          assert (q''' : (M + 1) * eta = M * eta + eta) by cring_paths.
          linarith.
  Qed.

End Error.

(** * 2. Density *)

Theorem sigmoidal_approximation `{lem : ExcludedMiddle} `{ua : Univalence}
    (sigma : R -> R) (hs : IsSigmoidal sigma)
  (hb : IsBoundedFun sigma) (f : R -> R) (a b : R) (hab : a < b) (hc : continuous_on f a b)
  (eps : R) (he : 0 < eps)
  : merely {N : nat & {w : R & prod (0 < w) (forall x, a ≤ x -> x ≤ b
      -> Rabs (cs_net sigma f a ((b - a) / INR (S N)) (S N) w x - f x) < eps)}}.
Proof.
  destruct hb as [M hM].
  assert (hM0 : 0 ≤ M) by (pose proof (hM 0); pose proof (Rabs_pos (sigma 0)); linarith).
  set (eta := eps / (2 * (2 * M + 3))).
  assert (heta : 0 < eta) by (unfold eta; apply Rdiv_pos; linarith).
  assert (eeta : (2 * M + 3) * eta = eps / 2).
  { unfold eta. cfield_paths. split; apply Rlt_neq;
      [exact (ltac:(linarith) : (0 : R) < 2) | exact (ltac:(linarith) : 0 < 2 * M + 3)]. }
  pose proof (Heine_cor2 f a b hc eta heta) as hu. strip_truncations.
  destruct hu as [del [hdel hmod]].
  pose proof (archimedes ((b - a) / del)) as hN. strip_truncations. destruct hN as [N hN].
  (* The grid of [N + 1] cells, of width [h < δ]. *)
  pose proof (INR_S_pos N) as hS.
  set (h := (b - a) / INR (S N)).
  assert (hh : 0 < h) by (apply Rdiv_pos; linarith).
  assert (hend : unif_grid a h (S N) = b).
  { unfold unif_grid, h. cfield_paths. repeat split; positivity. }
  assert (hlt : h < del).
  { assert (e : INR (S N) * (del - h) = del * INR N + del - del * ((b - a) / del)).
    { unfold h. change (INR (S N)) with (1 + INR N). cfield_paths. repeat split; positivity. }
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
  (* The steepness, for the error of the far terms. *)
  set (K := Rabs (f a) + INR (S N) * eta).
  assert (hK : 0 ≤ K).
  { pose proof (Rabs_pos (f a)). assert (0 ≤ INR (S N) * eta) by (apply Rmult_le_pos; linarith).
    unfold K. linarith. }
  set (eps' := eps / (2 * (K + 1))).
  assert (he' : 0 < eps') by (unfold eps'; apply Rdiv_pos; linarith).
  assert (eK : (K + 1) * eps' = eps / 2).
  { unfold eps'. cfield_paths. split; apply Rlt_neq;
      [exact (ltac:(linarith) : (0 : R) < 2) | exact (ltac:(linarith) : 0 < K + 1)]. }
  pose proof (sigmoidal_step sigma hs eps' h he' hh) as hw. strip_truncations.
  destruct hw as [w [hw [hw1 hw0]]].
  apply tr. refine (N; (w; (hw, fun x h1 h2 => _))).
  refine (Rle_lt_trans _ _ _ (snd (snd (cs_error sigma f a h w M eta eps' hh
    ltac:(linarith) ltac:(linarith) hM (fun z hz => Rlt_le_incl _ _ (hw1 z hz))
    (fun z hz => Rlt_le_incl _ _ (hw0 z hz)) (S N) _)) x h1 ltac:(rewrite hend; exact h2)) _).
  (* On each cell [f] moves by at most [η]. *)
  - intros k hk y k1 k2.
    pose proof (unif_grid_S a h k) as e1.
    pose proof (ga k). pose proof (gb k hk).
    apply Rlt_le_incl. apply (hmod y (unif_grid a h k)); try linarith.
    apply Rdist_lt_of_bounds; linarith.
  - assert (q : Rabs (f a) * eps' + INR (S N) * (eta * eps') = K * eps')
      by (unfold K; cring_paths).
    rewrite q, eeta.
    assert (K * eps' < (K + 1) * eps').
    { assert (q' : (K + 1) * eps' = K * eps' + eps') by cring_paths. linarith. }
    linarith.
Qed.

(** The network as [Feedforward.shallow], of width [n + 1]. *)
Lemma cs_net_shallow `{ua : Univalence} (sigma f : R -> R) (a h w : R) (n : nat)
  : {u : fvec (R := R) (S n) & {W : matrix (R := R) (S n) 1 & {t : fvec (R := R) (S n) &
      forall x, shallow sigma u W t 0 (fun _ => x) = cs_net sigma f a h n w x}}}.
Proof.
  induction n as [|n [u [W [t e]]]].
  - exists (fun _ => f a), (fun _ _ => w), (fun _ => - (w * (a - h))).
    intro x. unfold shallow, cs_net. cbn.
    assert (z : 0 + w * x + - (w * (a - h)) = w * (x - (a - h))) by cring_paths.
    rewrite z. cring_paths.
  - set (c0 := f (unif_grid a h (S n)) - f (unif_grid a h n)).
    set (t0 := - (w * unif_grid a h (S n))).
    set (u' := fin_app 1 (S n) (fun _ => c0) u).
    set (W' := fin_app 1 (S n) (fun _ _ => w) W).
    set (t' := fin_app 1 (S n) (fun _ => t0) t).
    exists u', W', t'. intro x.
    transitivity (shallow sigma u' W' t' (0 + 0) (fun _ => x)).
    { apply (ap (fun c' => shallow sigma u' W' t' c' (fun _ => x))). cring_paths. }
    unfold u', W', t'.
    rewrite shallow_plus, e, cs_net_S. unfold shallow. cbn. fold c0.
    assert (z : 0 + w * x + t0 = w * (x - unif_grid a h (S n))) by (unfold t0; cring_paths).
    rewrite z. cring_paths.
Qed.

Corollary sigmoidal_universal_1d_shallow `{lem : ExcludedMiddle} `{ua : Univalence} (sigma : R -> R)
  (hs : IsSigmoidal sigma) (hb : IsBoundedFun sigma) (f : R -> R) (a b : R) (hab : a < b)
  (hc : continuous_on f a b) (eps : R) (he : 0 < eps)
  : merely {m : nat & {u : fvec (R := R) m & {W : matrix (R := R) m 1 & {t : fvec (R := R) m &
      {c : R & forall x, a ≤ x -> x ≤ b
        -> Rabs (shallow sigma u W t c (fun _ => x) - f x) < eps}}}}}.
Proof.
  refine (Trunc_functor (-1) _ (sigmoidal_approximation sigma hs hb f a b hab hc eps he)).
  intros [N [w [_ e]]].
  destruct (cs_net_shallow sigma f a ((b - a) / INR (S N)) w (S N)) as [u [W [t es]]].
  refine (S (S N); (u; (W; (t; (0; fun x h1 h2 => _))))).
  rewrite es. exact (e x h1 h2).
Qed.

Corollary logistic_universal_1d_shallow `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (a b : R) (hab : a < b)
  (hc : continuous_on f a b) (eps : R) (he : 0 < eps)
  : merely {m : nat & {u : fvec (R := R) m & {W : matrix (R := R) m 1 & {t : fvec (R := R) m &
      {c : R & forall x, a ≤ x -> x ≤ b
        -> Rabs (shallow logistic u W t c (fun _ => x) - f x) < eps}}}}}.
Proof.
  exact (sigmoidal_universal_1d_shallow logistic logistic_sigmoidal logistic_bounded
           f a b hab hc eps he).
Qed.
