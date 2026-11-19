(** A continuously differentiable ramp between rays. For [a < b],
    [smooth_ramp a b] is [1] up to [a], [0] from [b] on, takes values in
    [[0, 1]], and has the derivative [smooth_ramp_deriv a b] everywhere,
    bounded by [6 / (b - a)] ([derivable_smooth_ramp],
    [smooth_ramp_deriv_bound]). It lies between the indicators of the
    rays [(-∞, a]] and [(-∞, b]], as Ramp's piecewise-linear ramp does,
    so tests with bounded continuous derivatives bracket distribution
    functions (CentralLimitWeak).

    The function is [r² (3 - 2r)] of the ramp [r = ramp a b x], the
    cubic smoothstep. Inside [(a, b)] the ramp is linear and the chain
    rule applies; outside [[a, b]] the function is locally constant. At
    [a] and at [b] the cubic's derivative vanishes at the ramp's value
    ([1] and [0]), so the increment is quadratic in the ramp's
    increment, which is at most [|k| / (b - a)] ([ramp_dist]), and
    [derivable_pt_lim_quadratic] gives the derivative [0].

    Original over Ramp and Analysis Derivatives; the cubic smoothstep
    [3t² - 2t³] is the textbook C¹ interpolant between [0] and [1].

    Contents:
    1. The ramp's increments
    2. The smooth ramp and its derivative
    3. Bounds and the indicator sandwich
    4. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import FunctionLimits Continuity Derivatives ChainRule Rolle.
From Quince.Measure Require Import IndicatorReal Borel.
From Quince.Probability Require Import Ramp.

Local Open Scope hierarchy_scope.

(** * 1. The ramp's increments *)

Lemma ramp_dist `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b x y : R) (hab : a < b) : Rdist (ramp a b y) (ramp a b x) ≤ / (b - a) * Rdist y x.
Proof.
  refine (Rle_trans _ _ _ (clamp_dist 0 1 _ _) _).
  rewrite Rdist_mult_l.
  assert (hi : 0 < / (b - a)) by (apply Rinv_pos; linarith).
  rewrite (Rabs_right _ (Rlt_le_incl _ _ hi)).
  apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ hi) |].
  unfold Rdist. assert (e : b - y - (b - x) = - (y - x)) by cring_paths. rewrite e, Rabs_Ropp.
  exact (Rle_refl _).
Qed.

(** * 2. The smooth ramp and its derivative *)

Definition smooth_ramp `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b x : R) : R := ramp a b x * ramp a b x * (3 - 2 * ramp a b x).

Definition smooth_ramp_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b x : R) : R := - (6 * ramp a b x * (1 - ramp a b x)) / (b - a).

Section SmoothRamp.

  Context (a b : R) (hab : a < b).

  Let hinv `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < / (b - a).
  Proof. apply Rinv_pos. linarith. Qed.

  Let hba `{lem : ExcludedMiddle} `{ua : Univalence} : / (b - a) * (b - a) = 1.
  Proof.
    apply Rinv_l_left. intro p. assert (q : 0 < b - a) by linarith. rewrite p in q.
    exact (Rlt_irrefl _ q).
  Qed.

  Lemma ramp_mid `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) (h1 : a ≤ y) (h2 : y ≤ b) : ramp a b y = / (b - a) * (b - y).
  Proof.
    apply clamp_id.
    - assert (e : / (b - a) * 0 = 0) by cring_paths. rewrite <- e.
      apply (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hinv)). linarith.
    - rewrite <- hba. apply (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hinv)). linarith.
  Qed.

  Lemma smooth_ramp_left_deriv `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : x < a)
    : derivable_pt_lim (smooth_ramp a b) x (smooth_ramp_deriv a b x).
  Proof.
    assert (e : smooth_ramp_deriv a b x = 0).
    { unfold smooth_ramp_deriv. rewrite (ramp_left a b hab x (Rlt_le_incl _ _ hx)). cring_paths. }
    rewrite e. refine (deriv_locally_const _ x (a - x) ltac:(linarith) (fun y hy => _)).
    destruct (Rdist_lt_bounds _ _ _ hy).
    unfold smooth_ramp.
    rewrite (ramp_left a b hab x (Rlt_le_incl _ _ hx)), (ramp_left a b hab y ltac:(linarith)).
    reflexivity.
  Qed.

  Lemma smooth_ramp_right_deriv `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : b < x)
    : derivable_pt_lim (smooth_ramp a b) x (smooth_ramp_deriv a b x).
  Proof.
    assert (e : smooth_ramp_deriv a b x = 0).
    { unfold smooth_ramp_deriv. rewrite (ramp_right a b hab x (Rlt_le_incl _ _ hx)). cring_paths. }
    rewrite e. refine (deriv_locally_const _ x (x - b) ltac:(linarith) (fun y hy => _)).
    destruct (Rdist_lt_bounds _ _ _ hy).
    unfold smooth_ramp.
    rewrite (ramp_right a b hab x (Rlt_le_incl _ _ hx)), (ramp_right a b hab y ltac:(linarith)).
    reflexivity.
  Qed.

  Lemma smooth_ramp_mid_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) (h1 : a < x) (h2 : x < b)
    : derivable_pt_lim (smooth_ramp a b) x (smooth_ramp_deriv a b x).
  Proof.
    pose (u := fun y => / (b - a) * (b - y)).
    pose (g := fun v : R => v * v * (3 - 2 * v)).
    pose proof (derivable_pt_lim_scal (/ (b - a)) _ x _
                  (derivable_pt_lim_minus _ _ x _ _ (derivable_pt_lim_const b x)
                     (derivable_pt_lim_id x))) as du.
    pose proof (derivable_pt_lim_mult _ _ (u x) _ _
                  (derivable_pt_lim_mult _ _ (u x) _ _ (derivable_pt_lim_id (u x))
                     (derivable_pt_lim_id (u x)))
                  (derivable_pt_lim_minus _ _ (u x) _ _ (derivable_pt_lim_const 3 (u x))
                     (derivable_pt_lim_scal 2 _ (u x) _ (derivable_pt_lim_id (u x))))) as dg.
    pose proof (derivable_pt_lim_comp u g x _ _ du dg) as dc.
    assert (hd : 0 < Rmin (x - a) (b - x)) by (apply Rmin_glb_lt; linarith).
    refine (derivable_pt_lim_local (fun y => g (u y)) _ x _ _ hd (fun y hy => _) _).
    - pose proof (Rmin_l (x - a) (b - x)). pose proof (Rmin_r (x - a) (b - x)).
      destruct (Rdist_lt_bounds _ _ _ hy).
      unfold smooth_ramp, g. rewrite (ramp_mid y ltac:(linarith) ltac:(linarith)). reflexivity.
    - refine (transport (derivable_pt_lim _ x) _ dc).
      unfold smooth_ramp_deriv. rewrite (ramp_mid x (Rlt_le_incl _ _ h1) (Rlt_le_incl _ _ h2)).
      unfold u. cfield_paths. apply Rlt_neq; linarith.
  Qed.

  Let glue_bound `{lem : ExcludedMiddle} `{ua : Univalence} (t c k : R) (h0 : 0 ≤ t) (ht : t ≤ Rabs (/ (b - a) * k)) (hc0 : 0 ≤ c) (hc : c ≤ 3)
    : t * t * c ≤ 3 * (/ (b - a) * / (b - a)) * (k * k).
  Proof.
    pose proof (sqr_le_of_abs _ _ h0 ht) as s.
    assert (tt : 0 ≤ t * t) by exact (Rmult_le_pos _ _ h0 h0).
    refine (Rle_trans _ (t * t * 3) _ (Rmult_le_compat_l _ _ _ tt hc) _).
    assert (e : 3 * (/ (b - a) * / (b - a)) * (k * k) = (/ (b - a) * k) * (/ (b - a) * k) * 3)
      by cring_paths.
    rewrite e. apply Rmult_le_compat_r; [linarith | exact s].
  Qed.

  Let ramp_step `{lem : ExcludedMiddle} `{ua : Univalence} (x k : R) : Rdist (ramp a b (x + k)) (ramp a b x) ≤ Rabs (/ (b - a) * k).
  Proof.
    refine (Rle_trans _ _ _ (ramp_dist a b x (x + k) hab) _).
    rewrite Rabs_mult, (Rabs_right _ (Rlt_le_incl _ _ hinv)).
    unfold Rdist. assert (e : x + k - x = k) by cring_paths. rewrite e. exact (Rle_refl _).
  Qed.

  (** At [a] the ramp is [1], where the cubic's derivative vanishes. *)
  Lemma smooth_ramp_a_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      : derivable_pt_lim (smooth_ramp a b) a (smooth_ramp_deriv a b a).
  Proof.
    pose proof (ramp_left a b hab a (Rle_refl a)) as ra.
    assert (e : smooth_ramp_deriv a b a = 0) by (unfold smooth_ramp_deriv; rewrite ra; cring_paths).
    rewrite e.
    refine (derivable_pt_lim_quadratic _ a 0 1 (3 * (/ (b - a) * / (b - a))) Rlt_0_1 _
              (fun k _ _ => _)).
    - pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hinv) (Rlt_le_incl _ _ hinv)). linarith.
    - pose proof (ramp_step a k) as hs. rewrite ra in hs.
      pose proof (ramp_nonneg a b (a + k)). pose proof (ramp_le_one a b (a + k)).
      set (s := ramp a b (a + k)) in *.
      assert (ex : smooth_ramp a b (a + k) - smooth_ramp a b a - 0 * k
                   = - ((1 - s) * (1 - s) * (1 + 2 * s))).
      { unfold smooth_ramp. rewrite ra. unfold s. cring_paths. }
      assert (ed : Rdist s 1 = 1 - s).
      { unfold Rdist. assert (e1 : s - 1 = - (1 - s)) by cring_paths. rewrite e1, Rabs_Ropp.
        apply Rabs_right. linarith. }
      rewrite ed in hs.
      assert (hn : 0 ≤ (1 - s) * (1 - s) * (1 + 2 * s)).
      { refine (Rmult_le_pos _ _ (Rmult_le_pos _ _ _ _) _); linarith. }
      rewrite ex, Rabs_Ropp, (Rabs_right _ hn).
      apply glue_bound; linarith.
  Qed.

  (** At [b] the ramp is [0], where the cubic's derivative vanishes. *)
  Lemma smooth_ramp_b_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      : derivable_pt_lim (smooth_ramp a b) b (smooth_ramp_deriv a b b).
  Proof.
    pose proof (ramp_right a b hab b (Rle_refl b)) as rb.
    assert (e : smooth_ramp_deriv a b b = 0) by (unfold smooth_ramp_deriv; rewrite rb; cring_paths).
    rewrite e.
    refine (derivable_pt_lim_quadratic _ b 0 1 (3 * (/ (b - a) * / (b - a))) Rlt_0_1 _
              (fun k _ _ => _)).
    - pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hinv) (Rlt_le_incl _ _ hinv)). linarith.
    - pose proof (ramp_step b k) as hs. rewrite rb in hs.
      pose proof (ramp_nonneg a b (b + k)). pose proof (ramp_le_one a b (b + k)).
      set (s := ramp a b (b + k)) in *.
      assert (ex : smooth_ramp a b (b + k) - smooth_ramp a b b - 0 * k = s * s * (3 - 2 * s)).
      { unfold smooth_ramp. rewrite rb. unfold s. cring_paths. }
      assert (ed : Rdist s 0 = s).
      { unfold Rdist. assert (e1 : s - 0 = s) by cring_paths. rewrite e1. apply Rabs_right. linarith. }
      rewrite ed in hs.
      assert (hn : 0 ≤ s * s * (3 - 2 * s)).
      { refine (Rmult_le_pos _ _ (Rmult_le_pos _ _ _ _) _); linarith. }
      rewrite ex, (Rabs_right _ hn).
      apply glue_bound; linarith.
  Qed.

  Theorem derivable_smooth_ramp `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
    : derivable_pt_lim (smooth_ramp a b) x (smooth_ramp_deriv a b x).
  Proof.
    destruct (Rle_lt_dec a x) as [h1 | h1]; [| exact (smooth_ramp_left_deriv x h1)].
    destruct (Rle_lt_dec x a) as [h2 | h2].
    { rewrite (Rle_antisym _ _ h2 h1). exact smooth_ramp_a_deriv. }
    destruct (Rle_lt_dec b x) as [h3 | h3]; [| exact (smooth_ramp_mid_deriv x h2 h3)].
    destruct (Rle_lt_dec x b) as [h4 | h4]; [| exact (smooth_ramp_right_deriv x h4)].
    rewrite (Rle_antisym _ _ h4 h3). exact smooth_ramp_b_deriv.
  Qed.

  Lemma continuity_pt_smooth_ramp `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : continuity_pt (smooth_ramp a b) x.
  Proof. exact (derivable_continuous_pt _ x _ (derivable_smooth_ramp x)). Qed.

  (** * 3. Bounds and the indicator sandwich *)

  Lemma smooth_ramp_deriv_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : Rabs (smooth_ramp_deriv a b x) ≤ 6 * / (b - a).
  Proof.
    pose proof (ramp_nonneg a b x). pose proof (ramp_le_one a b x).
    set (r := ramp a b x) in *.
    assert (p : 0 ≤ r * (1 - r)) by (apply Rmult_le_pos; linarith).
    assert (q : r * (1 - r) ≤ 1).
    { refine (Rle_trans _ (1 * (1 - r)) _ (Rmult_le_compat_r _ _ _ _ _) _); linarith. }
    assert (e : smooth_ramp_deriv a b x = - (6 * / (b - a) * (r * (1 - r))))
      by (unfold smooth_ramp_deriv, r; cring_paths).
    rewrite e, Rabs_Ropp.
    assert (c : 0 ≤ 6 * / (b - a)) by (pose proof (Rlt_le_incl _ _ hinv); linarith).
    rewrite (Rabs_right _ (Rmult_le_pos _ _ c p)).
    assert (e1 : 6 * / (b - a) = 6 * / (b - a) * 1) by cring_paths.
    pose proof (Rmult_le_compat_l _ _ _ c q) as w. rewrite <- e1 in w. exact w.
  Qed.

  Lemma smooth_ramp_left `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) (hx : x ≤ a) : smooth_ramp a b x = 1.
  Proof. unfold smooth_ramp. rewrite (ramp_left a b hab x hx). cring_paths. Qed.

  Lemma smooth_ramp_right `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) (hx : b ≤ x) : smooth_ramp a b x = 0.
  Proof. unfold smooth_ramp. rewrite (ramp_right a b hab x hx). cring_paths. Qed.

End SmoothRamp.

Lemma smooth_ramp_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b x : R) : 0 ≤ smooth_ramp a b x.
Proof.
  pose proof (ramp_nonneg a b x). pose proof (ramp_le_one a b x). unfold smooth_ramp.
  refine (Rmult_le_pos _ _ (Rmult_le_pos _ _ _ _) _); linarith.
Qed.

Lemma smooth_ramp_le_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b x : R) : smooth_ramp a b x ≤ 1.
Proof.
  pose proof (ramp_nonneg a b x). pose proof (ramp_le_one a b x).
  set (r := ramp a b x) in *.
  assert (p : 0 ≤ (1 - r) * (1 - r) * (1 + 2 * r)).
  { refine (Rmult_le_pos _ _ (Rmult_le_pos _ _ _ _) _); linarith. }
  assert (e : smooth_ramp a b x = 1 - (1 - r) * (1 - r) * (1 + 2 * r))
    by (unfold smooth_ramp, r; cring_paths).
  rewrite e. linarith.
Qed.

Lemma smooth_ramp_abs `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b x : R) : Rabs (smooth_ramp a b x) ≤ 1.
Proof. rewrite (Rabs_right _ (smooth_ramp_nonneg a b x)). exact (smooth_ramp_le_one a b x). Qed.

Section Indicators.

  Context (a b : R) (hab : a < b).

  Lemma rind_le_smooth_ramp `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : rind (ray_le a) x ≤ smooth_ramp a b x.
  Proof.
    destruct (Rle_lt_dec x a) as [h | h].
    - rewrite (rind_in _ x h), (smooth_ramp_left a b hab x h). exact (Rle_refl 1).
    - rewrite (rind_out _ x (fun k => Rlt_not_le _ _ h k)). exact (smooth_ramp_nonneg a b x).
  Qed.

  Lemma smooth_ramp_le_rind `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : smooth_ramp a b x ≤ rind (ray_le b) x.
  Proof.
    destruct (Rle_lt_dec x b) as [h | h].
    - rewrite (rind_in _ x h). exact (smooth_ramp_le_one a b x).
    - rewrite (smooth_ramp_right a b hab x (Rlt_le_incl _ _ h)). exact (rind_nonneg _ x).
  Qed.

End Indicators.

(** * 4. Examples *)

Example smooth_ramp_mid_value `{lem : ExcludedMiddle} `{ua : Univalence} : smooth_ramp 0 2 1 = / 2.
Proof.
  assert (r : ramp 0 2 1 = / 2).
  { refine (ramp_mid 0 2 _ 1 _ _ @ _). 1-3: linarith.
    cfield_paths. repeat split; apply Rlt_neq; linarith. }
  unfold smooth_ramp. rewrite r. cfield_paths. repeat split; apply Rlt_neq; linarith.
Qed.

Example smooth_ramp_deriv_at_left `{lem : ExcludedMiddle} `{ua : Univalence}
    : smooth_ramp_deriv 0 1 (- (1 : R)) = 0.
Proof.
  unfold smooth_ramp_deriv. rewrite (ramp_left 0 1 Rlt_0_1 (- (1 : R)) ltac:(linarith)).
  cring_paths.
Qed.
