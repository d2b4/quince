(** Stein's equation for the standard normal law. For bounded [k], a
    solution [g] of [g' (w) = w g (w) + k (w)] is [Φ / φ] for a
    primitive [Φ] of [k φ], [φ] the standard normal density, since
    [φ' (w) = - w φ (w)]. If [|k| ≤ M] and [Φ] has the same limit [I] at
    [+∞] and [-∞], then [|Φ (w) - I| (1 + |w|) ≤ 2 M φ (w)]
    ([stein_tail]): for [w ≥ 0], [Φ ± 2 M m] decreases on [[w, ∞)],
    where [m (t) = φ (t) / (1 + t)], because
    [- m' (t) = φ (t) (t² + t + 1) / (1 + t)² ≥ φ (t) / 2]; the case
    [w ≤ 0] is the reflection [t ↦ - t]. So every bounded solution has
    [|g (w)| (1 + |w|) ≤ 2 M], [|g| ≤ 2 M], [|w g (w)| ≤ 2 M] and
    [|g'| ≤ 3 M] ([bounded_solution]), its [Φ = g φ] tending to [0].

    For a continuous [h] bounded by [H] with normal expectation [c],
    the primitive of [(h - c) φ] has equal limits at both ends, its
    integral over the line being [c - c = 0]; so a bounded solution [f]
    of [f' (w) - w f (w) = h (w) - c] exists. If [h] has a derivative
    bounded by [H₁], then [f'] is a bounded solution of the same
    equation with [k = f + h'], so [|f''| ≤ 3 (2 (H + |c|) + H₁)]
    ([stein_solution]).

    Original, following Ross, Fundamentals of Stein's method,
    Probability Surveys 8 (2011), arXiv 1109.1880v1, Lemma 2.5 (page 9),
    for the solution and the shape of its bounds; the constants here
    are cruder and the second-derivative bound is argued afresh, by
    applying the first-derivative bound to [f'].

    Contents:
    1. The standard normal density
    2. The tail bound
    3. Bounded solutions
    4. Existence, and the second derivative
    5. Examples

    Layer: Probability.
    Dependencies: Density, NormalDensity; Analysis Sequences, FunctionLimits,
    Continuity, Derivatives, ChainRule, Reciprocal, MeanValue, Integral,
    IntegralContinuous,
    FTC, Primitive, ImproperLine, ImproperAlgebra, ImproperSubstitution,
    GaussianDerivative, LimitAtInfinity; Reals Axioms, Ring, Order,
    Inequalities, Abs, AbsTriangle, Dist, MinMax; Numbers Linarith;
    Hierarchy Operations, Notations, Orders, OrderedRing; HoTT Basics,
    Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Analysis Require Import Sequences FunctionLimits Continuity Derivatives ChainRule Reciprocal
  MeanValue Integral IntegralContinuous FTC Primitive ImproperLine ImproperAlgebra ImproperSubstitution
  GaussianDerivative LimitAtInfinity.
From Quince.Probability Require Import Density NormalDensity.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

Section Stein.

  Context `{ExcludedMiddle}.

  (** * 1. The standard normal density *)

  Definition std_normal (x : R) : R := normal 0 1 x.

  Lemma std_normal_pos (x : R) : 0 < std_normal x.
  Proof. exact (normal_pos 0 1 Rlt_0_1 x). Qed.

  Lemma derivable_std_normal (x : R) : derivable_pt_lim std_normal x (- (x * std_normal x)).
  Proof.
    refine (limit_value _ _ _ _ _ (derivable_normal 0 1 Rlt_0_1 x)).
    pose proof sqrt2_sq as s2. unfold normal_scale, std_normal.
    assert (e : 1 * Sqrt.sqrt 2 * (1 * Sqrt.sqrt 2) = 2) by (refine (_ @ s2); ring_paths).
    rewrite e. field_paths. apply Rlt_Req_neq'; exact Rlt_0_2.
  Qed.

  Lemma std_normal_opp (x : R) : std_normal (- x) = std_normal x.
  Proof.
    unfold std_normal, normal, gauss.
    assert (e : (- x - 0) / normal_scale 1 * ((- x - 0) / normal_scale 1)
                = (x - 0) / normal_scale 1 * ((x - 0) / normal_scale 1)) by ring_paths.
    rewrite e. reflexivity.
  Qed.

  Lemma std_normal_vanishes : vanishes std_normal.
  Proof.
    pose proof (normal_tail_vanishes 0 1 Rlt_0_1) as v. pose proof sqrt2_sq as s2.
    assert (e : normal_scale 1 * normal_scale 1 / 2 = 1).
    { unfold normal_scale. refine (_ @ ap (fun z => z / 2) s2 @ _);
        [ring_paths | field_paths; apply Rlt_Req_neq'; exact Rlt_0_2]. }
    refine (vanishes_ext _ _ (fun x => _) (vanishes_scal (- (1)) _ v)).
    cbv beta. rewrite e. unfold std_normal. ring_paths.
  Qed.

  Lemma continuity_std_normal (x : R) : continuity_pt std_normal x.
  Proof. exact (derivable_continuous_pt _ _ _ (derivable_std_normal x)). Qed.

  (** * 2. The tail bound *)

  Section Tail.

    Context (k Phi : R -> R) (M : R) (hk : forall x, Rabs (k x) ≤ M)
      (hP : forall x, derivable_pt_lim Phi x (k x * std_normal x)).

    Lemma M_nonneg : 0 ≤ M.
    Proof. exact (Rle_trans _ _ _ (Rabs_pos (k 0)) (hk 0)). Qed.

    (** [m (t) = φ (t) / (1 + t)], used for [t ≥ 0]. *)
    Definition mills (t : R) : R := std_normal t / (1 + t).

    Definition mills_rate (t : R) : R
      := std_normal t * (t * t + t + 1) / ((1 + t) * (1 + t)).

    Lemma derivable_mills (t : R) (ht : 0 ≤ t)
      : derivable_pt_lim mills t (- mills_rate t).
    Proof.
      assert (p : 0 < 1 + t) by linarith.
      refine (limit_value _ _ _ _ _
                (derivable_pt_lim_div std_normal (fun u => 1 + u) t _ _ (Rlt_neq _ p)
                   (derivable_std_normal t)
                   (derivable_pt_lim_plus _ _ t _ _ (derivable_pt_lim_const 1 t)
                      (derivable_pt_lim_id t)))).
      unfold mills_rate. field_paths. apply Rlt_Req_neq'; exact p.
    Qed.

    Lemma mills_rate_ge (t : R) (ht : 0 ≤ t) : std_normal t ≤ 2 * mills_rate t.
    Proof.
      assert (p : 0 < 1 + t) by linarith. pose proof (std_normal_pos t) as q.
      assert (e : 2 * mills_rate t - std_normal t
                  = std_normal t * (t * t + 1) * / ((1 + t) * (1 + t))).
      { unfold mills_rate. field_paths. apply Rlt_Req_neq'; exact p. }
      assert (n : 0 ≤ std_normal t * (t * t + 1) * / ((1 + t) * (1 + t))).
      { pose proof (Rmult_le_pos _ _ ht ht).
        apply Rmult_le_pos; [apply Rmult_le_pos; [exact (Rlt_le_incl _ _ q) | linarith] |].
        exact (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ p p))). }
      rewrite <- e in n. linarith.
    Qed.

    Lemma mills_nonneg (t : R) (ht : 0 ≤ t) : 0 ≤ mills t.
    Proof.
      assert (p : 0 < 1 + t) by linarith.
      exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (std_normal_pos t))
               (Rlt_le_incl _ _ (Rinv_pos _ p))).
    Qed.

    Lemma mills_le (t : R) (ht : 0 ≤ t) : mills t ≤ std_normal t.
    Proof.
      assert (p : 0 < 1 + t) by linarith.
      assert (e : std_normal t - mills t = std_normal t * t * / (1 + t)).
      { unfold mills. field_paths. apply Rlt_Req_neq'; exact p. }
      assert (n : 0 ≤ std_normal t * t * / (1 + t)).
      { exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ (std_normal_pos t)) ht)
                 (Rlt_le_incl _ _ (Rinv_pos _ p))). }
      rewrite <- e in n. linarith.
    Qed.

    Lemma mills_one_side (k0 Psi : R -> R) (hk0 : forall t, k0 t ≤ M)
      (hPsi : forall t, derivable_pt_lim Psi t (k0 t * std_normal t))
      (x y : R) (hx : 0 ≤ x) (xy : x ≤ y)
      : Psi y - Psi x ≤ 2 * M * (mills x - mills y).
    Proof.
      set (E := fun t => - (Psi t + 2 * M * mills t)).
      assert (dE : forall t, 0 ≤ t
                   -> derivable_pt_lim E t (- (k0 t * std_normal t + 2 * M * - mills_rate t))).
      { intros t ht. exact (derivable_pt_lim_opp _ t _
          (derivable_pt_lim_plus _ _ t _ _ (hPsi t)
             (derivable_pt_lim_scal (2 * M) _ t _ (derivable_mills t ht)))). }
      refine (_ (derive_increasing_interv E x y
                   (fun t h1 _ => derivable_continuous_pt _ t _ (dE t (Rle_trans _ _ _ hx h1)))
                   (fun t h1 _ => (_; (dE t (Rle_trans _ _ _ hx (Rlt_le_incl _ _ h1)), _)))
                   x y (Rle_refl x) (Rle_refl y) xy)).
      - unfold E. intro h.
        assert (e : 2 * M * (mills x - mills y) = 2 * M * mills x - 2 * M * mills y)
          by ring_paths.
        rewrite e. linarith.
      - pose proof (Rle_trans _ _ _ hx (Rlt_le_incl _ _ h1)) as ht.
        pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (std_normal_pos t)) (hk0 t)) as a.
        pose proof (Rmult_le_compat_l _ _ _ M_nonneg (mills_rate_ge t ht)) as b.
        assert (e1 : M * (2 * mills_rate t) = - (2 * M * - mills_rate t)) by ring_paths.
        rewrite e1 in b. linarith.
    Qed.

    (** [Φ ± 2 M m] decreases on [[0, ∞)]. *)
    Lemma mills_increment (x y : R) (hx : 0 ≤ x) (xy : x ≤ y)
      : Rdist (Phi y) (Phi x) ≤ 2 * M * (mills x - mills y).
    Proof.
      assert (hN : forall t, derivable_pt_lim (fun t => - Phi t) t ((- k t) * std_normal t)).
      { intro t. refine (limit_value _ _ _ _ _ (derivable_pt_lim_opp _ t _ (hP t))). ring_paths. }
      pose proof (mills_one_side k Phi (fun t => Rle_trans _ _ _ (Rle_abs _) (hk t)) hP x y hx xy).
      pose proof (mills_one_side (fun t => - k t) (fun t => - Phi t)
                    (fun t => Rle_trans _ _ _ (Rle_rewrite_r (Rabs_Ropp _) (Rle_abs _)) (hk t))
                    hN x y hx xy).
      cbv beta in *. apply Rabs_le; linarith.
    Qed.

    Lemma stein_right_tail (I : R) (hI : limit_top Phi I) (x : R) (hx : 0 ≤ x)
      : Rdist I (Phi x) ≤ 2 * M * mills x.
    Proof.
      refine (limit_top_bound Phi I x _ hI (fun y xy => _)).
      pose proof (mills_increment x y hx xy) as h.
      pose proof (mills_nonneg y (Rle_trans _ _ _ hx xy)) as m.
      pose proof M_nonneg as m0.
      assert (e : 2 * M * (mills x - mills y) = 2 * M * mills x - 2 * M * mills y) by ring_paths.
      pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ Rlt_0_2) m0) m).
      rewrite e in h. linarith.
    Qed.

    Lemma right_limit : {I : R & limit_top Phi I}.
    Proof.
      refine (limit_top_of_cauchy Phi (fun x => 2 * M * mills x)
                (fun x y hx xy => _) (fun eps he => _)).
      - pose proof (mills_increment x y hx xy) as h.
        pose proof (mills_nonneg y (Rle_trans _ _ _ hx xy)) as m.
        pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ Rlt_0_2) M_nonneg) m).
        assert (e : 2 * M * (mills x - mills y) = 2 * M * mills x - 2 * M * mills y)
          by ring_paths.
        rewrite e in h. cbv beta. linarith.
      - pose proof M_nonneg as m0.
        assert (p : 0 < 2 * M + 1) by linarith.
        refine (Trunc_functor (-1) _ (std_normal_vanishes (eps / (2 * M + 1))
                                         (Rmult_lt_0_compat _ _ he (Rinv_pos _ p)))).
        intros [K hK]. exists (Rmax K 0). intros x hx.
        pose proof (Rmax_l K 0) as k1. pose proof (Rmax_r K 0) as k2.
        assert (x0 : 0 ≤ x) by linarith.
        pose proof (hK x (Rle_rewrite_r (Rabs_pos_eq x x0)^ (Rle_trans _ _ _ k1 hx))) as v.
        rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (std_normal_pos x))) in v.
        pose proof (Rmult_lt_compat_l _ _ _ p v) as a.
        assert (e : (2 * M + 1) * (eps / (2 * M + 1)) = eps).
        { field_paths. apply Rlt_Req_neq'; exact p. }
        rewrite e in a.
        pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ Rlt_0_2) m0)
                      (mills_le x x0)) as b.
        assert (e2 : (2 * M + 1) * std_normal x = 2 * M * std_normal x + std_normal x)
          by ring_paths.
        rewrite e2 in a. pose proof (std_normal_pos x). cbv beta. linarith.
    Qed.

  End Tail.

  (** The reflection [t ↦ - t] carries a primitive of [k φ] to one of
      [- k (- t) φ (t)]. *)
  Lemma derivable_reflect (k Phi : R -> R)
    (hP : forall x, derivable_pt_lim Phi x (k x * std_normal x)) (x : R)
    : derivable_pt_lim (fun t => Phi (- t)) x ((fun t => - k (- t)) x * std_normal x).
  Proof.
    refine (limit_value _ _ _ _ _ (derivable_pt_lim_comp (fun t => - t) Phi x (- (1)) _
              (derivable_pt_lim_opp _ x _ (derivable_pt_lim_id x)) (hP (- x)))).
    rewrite std_normal_opp. ring_paths.
  Qed.

  Theorem stein_tail (k Phi : R -> R) (M I : R) (hk : forall x, Rabs (k x) ≤ M)
    (hP : forall x, derivable_pt_lim Phi x (k x * std_normal x))
    (hplus : limit_top Phi I) (hminus : limit_bot Phi I) (x : R)
    : Rdist I (Phi x) * (1 + Rabs x) ≤ 2 * M * std_normal x.
  Proof.
    assert (cancel : forall t, 0 ≤ t -> 2 * M * mills t * (1 + t) = 2 * M * std_normal t).
    { intros t ht. assert (p : 0 < 1 + t) by linarith.
      unfold mills. field_paths. apply Rlt_Req_neq'; exact p. }
    destruct (Rle_lt_dec 0 x) as [hx | hx].
    - rewrite (Rabs_pos_eq x hx), <- (cancel x hx).
      apply Rmult_le_compat_r; [linarith | exact (stein_right_tail k Phi M hk hP I hplus x hx)].
    - assert (hx' : 0 ≤ - x) by linarith.
      pose proof (stein_right_tail (fun t => - k (- t)) (fun t => Phi (- t)) M
                    (fun t => Rle_rewrite_l (Rabs_Ropp _)^ (hk (- t)))
                    (derivable_reflect k Phi hP) I hminus (- x) hx') as h.
      cbv beta in h. rewrite Ropp_involutive in h.
      rewrite (Rabs_left x hx), <- std_normal_opp, <- (cancel (- x) hx').
      apply Rmult_le_compat_r; [linarith | exact h].
  Qed.

  (** * 3. Bounded solutions *)

  (** A bounded function times [φ] tends to [0] at both ends. *)
  Lemma bounded_times_normal (u : R -> R) (G : R) (hu : forall y, Rabs (u y) ≤ G)
    : limit_top (fun y => u y * std_normal y) 0 * limit_bot (fun y => u y * std_normal y) 0.
  Proof.
    pose proof (Rle_trans _ _ _ (Rabs_pos (u 0)) (hu 0)) as g0.
    assert (p : 0 < G + 1) by linarith.
    assert (core : forall eps, 0 < eps -> merely {K : R & forall y, K ≤ Rabs y
                     -> Rdist (u y * std_normal y) 0 < eps}).
    { intros eps he.
      refine (Trunc_functor (-1) _ (std_normal_vanishes (eps / (G + 1))
                                       (Rmult_lt_0_compat _ _ he (Rinv_pos _ p)))).
      intros [K hK]. exists K. intros y hy.
      pose proof (hK y hy) as v. pose proof (std_normal_pos y) as q.
      rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ q)) in v.
      rewrite Rdist_0_r, Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ q)).
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ q) (hu y)) as a.
      pose proof (Rmult_lt_compat_l _ _ _ p v) as b.
      assert (e : (G + 1) * (eps / (G + 1)) = eps).
      { field_paths. apply Rlt_Req_neq'; exact p. }
      assert (e2 : (G + 1) * std_normal y = G * std_normal y + std_normal y) by ring_paths.
      rewrite e, e2 in b. linarith. }
    split; intros eps he; refine (Trunc_functor (-1) _ (core eps he)); intros [K hK];
      exists (Rmax K 0); intros y hy; pose proof (Rmax_l K 0); pose proof (Rmax_r K 0).
    - apply hK. rewrite Rabs_pos_eq; linarith.
    - apply hK. rewrite Rabs_left1; linarith.
  Qed.

  Section Bounded.

    Context (g k : R -> R) (M G : R) (hk : forall x, Rabs (k x) ≤ M)
      (hg : forall w, derivable_pt_lim g w (w * g w + k w)) (hG : forall w, Rabs (g w) ≤ G).

    Lemma derivable_solution_normal (w : R)
      : derivable_pt_lim (fun v => g v * std_normal v) w (k w * std_normal w).
    Proof.
      refine (limit_value _ _ _ _ _
                (derivable_pt_lim_mult _ _ w _ _ (hg w) (derivable_std_normal w))).
      ring_paths.
    Qed.

    Theorem bounded_solution (w : R) : Rabs (g w) * (1 + Rabs w) ≤ 2 * M.
    Proof.
      destruct (bounded_times_normal g G hG) as [ht hb].
      pose proof (stein_tail k (fun v => g v * std_normal v) M 0 hk derivable_solution_normal
                    ht hb w) as h.
      pose proof (std_normal_pos w) as q.
      rewrite Rdist_sym, Rdist_0_r, Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ q)) in h.
      apply (Rmult_le_reg_r _ _ _ q).
      refine (Rle_rewrite_l _ h). ring_paths.
    Qed.

    Corollary solution_bound (w : R) : Rabs (g w) ≤ 2 * M.
    Proof.
      pose proof (bounded_solution w) as h.
      pose proof (Rmult_le_pos _ _ (Rabs_pos (g w)) (Rabs_pos w)).
      assert (e : Rabs (g w) * (1 + Rabs w) = Rabs (g w) + Rabs (g w) * Rabs w) by ring_paths.
      rewrite e in h. linarith.
    Qed.

    Corollary solution_mult_bound (w : R) : Rabs (w * g w) ≤ 2 * M.
    Proof.
      pose proof (bounded_solution w) as h. rewrite Rabs_mult.
      pose proof (Rabs_pos (g w)).
      assert (e : Rabs (g w) * (1 + Rabs w) = Rabs (g w) + Rabs w * Rabs (g w)) by ring_paths.
      rewrite e in h. linarith.
    Qed.

    Corollary solution_deriv_bound (w : R) : Rabs (w * g w + k w) ≤ 3 * M.
    Proof.
      pose proof (Rabs_triang (w * g w) (k w)). pose proof (solution_mult_bound w).
      pose proof (hk w). linarith.
    Qed.

  End Bounded.


  (** * 4. Existence, and the second derivative *)

  (** A primitive with limits at both ends gives the integral over the
      line. *)
  Lemma improper_of_limits (u P : R -> R) (hc : forall x, continuity_pt u x)
    (hP : forall x, derivable_pt_lim P x (u x)) (L1 L2 : R)
    (h1 : limit_top P L1) (h2 : limit_bot P L2)
    : is_improper u (L1 - L2).
  Proof.
    refine (fun A B AB => continuity_implies_RiemannInt u A B AB (fun t _ _ => hc t),
            fun eps he => _).
    refine (Trunc_rec _ (h1 (eps / 2) (Rhalf_pos eps he))). intros [B1 hB1].
    refine (Trunc_functor (-1) _ (h2 (eps / 2) (Rhalf_pos eps he))). intros [B2 hB2].
    exists (Rmax 0 (Rmax B1 B2)). intros A B pr hA hB.
    pose proof (Rmax_l 0 (Rmax B1 B2)). pose proof (Rmax_r 0 (Rmax B1 B2)).
    pose proof (Rmax_l B1 B2). pose proof (Rmax_r B1 B2).
    rewrite (FTC_Riemann P u A B pr (fun x _ _ => hP x)).
    pose proof (Rdist_lt_bounds _ _ _ (hB1 B ltac:(linarith))) as [a1 a2].
    pose proof (hB2 (- A) ltac:(linarith)) as v. cbv beta in v. rewrite Ropp_involutive in v.
    destruct (Rdist_lt_bounds _ _ _ v) as [b1 b2].
    apply Rdist_lt_of_bounds; linarith.
  Qed.

  Section Existence.

    Context (h : R -> R) (hcont : forall x, continuity_pt h x) (Hb : R)
      (hb : forall x, Rabs (h x) ≤ Hb).

    (** The limits of a primitive of [k φ] for bounded continuous [k]. *)
    Lemma primitive_limits (k : R -> R) (hkc : forall x, continuity_pt k x) (M : R)
      (hk : forall x, Rabs (k x) ≤ M)
      : {P : R -> R & prod (forall x, derivable_pt_lim P x (k x * std_normal x))
          {L1 : R & {L2 : R & prod (limit_top P L1) (limit_bot P L2)}}}.
    Proof.
      pose proof (fun x => continuity_pt_mult _ _ x (hkc x) (continuity_std_normal x)) as cm.
      set (P := primitive (fun t => k t * std_normal t) cm 0).
      assert (hP : forall x, derivable_pt_lim P x (k x * std_normal x))
        by exact (derivable_pt_lim_primitive _ cm 0).
      destruct (right_limit k P M hk hP) as [L1 h1].
      destruct (right_limit (fun t => - k (- t)) (fun t => P (- t)) M
                  (fun t => Rle_rewrite_l (Rabs_Ropp _)^ (hk (- t)))
                  (derivable_reflect k P hP)) as [L2 h2].
      exact (P; (hP, (L1; (L2; (h1, h2))))).
    Qed.

    Theorem normal_expectation_exists : {c : R & is_expectation (normal_density 0 1 Rlt_0_1) h c}.
    Proof.
      destruct (primitive_limits h hcont Hb hb) as [P [hP [L1 [L2 [h1 h2]]]]].
      exact (L1 - L2; improper_of_limits _ P
                        (fun x => continuity_pt_mult _ _ x (hcont x) (continuity_std_normal x))
                        hP L1 L2 h1 h2).
    Qed.

    Section Solution.

      Context (c : R) (hN : is_expectation (normal_density 0 1 Rlt_0_1) h c).

      Definition stein_d1 (f : R -> R) (w : R) : R := w * f w + (h w - c).

      Lemma centered_bound (x : R) : Rabs (h x - c) ≤ Hb + Rabs c.
      Proof.
        pose proof (Rabs_triang (h x) (- c)). rewrite Rabs_Ropp in *. pose proof (hb x).
        linarith.
      Qed.

      (** The centred integrand integrates to [0] over the line. *)
      Lemma centered_total : is_improper (fun y => (h y - c) * std_normal y) 0.
      Proof.
        pose proof (improper_plus _ _ _ _ hN (improper_scal (- c) _ _ (normal_total 0 1 Rlt_0_1)))
          as t.
        assert (e : c + - c * 1 = 0) by ring_paths. rewrite e in t.
        refine (improper_ext _ _ _ (fun y => _) t). unfold std_normal.
        change (h y * normal 0 1 y + - c * normal 0 1 y = (h y - c) * normal 0 1 y). ring_paths.
      Qed.

      Theorem stein_first
        : {f : R -> R & prod (forall w, derivable_pt_lim f w (stein_d1 f w))
                             (forall w, Rabs (f w) ≤ 2 * (Hb + Rabs c))}.
      Proof.
        pose proof (fun x => continuity_pt_minus _ _ x (hcont x) (continuity_pt_const c x)) as kc.
        destruct (primitive_limits (fun t => h t - c) kc (Hb + Rabs c) centered_bound)
          as [P [hP [L1 [L2 [h1 h2]]]]].
        assert (e : L1 - L2 = 0).
        { exact (improper_unique _ _ _ (improper_of_limits _ P
                   (fun x => continuity_pt_mult _ _ x (kc x) (continuity_std_normal x))
                   hP L1 L2 h1 h2) centered_total). }
        assert (e2 : L2 = L1).
        { refine (_ @ ap (fun z => L1 - z) e @ _); ring_paths. }
        rewrite e2 in h2.
        exists (fun w => (P w - L1) / std_normal w). split.
        - intro w. pose proof (std_normal_pos w) as q.
          refine (limit_value _ _ _ _ _
                    (derivable_pt_lim_div (fun v => P v - L1) std_normal w _ _ (Rlt_neq _ q)
                       (derivable_pt_lim_minus _ _ w _ _ (hP w) (derivable_pt_lim_const L1 w))
                       (derivable_std_normal w))).
          unfold stein_d1. field_paths. apply Rlt_Req_neq'; exact q.
        - intro w. pose proof (std_normal_pos w) as q.
          pose proof (stein_tail _ P (Hb + Rabs c) L1 centered_bound hP h1 h2 w) as t.
          rewrite Rdist_sym in t. unfold Rdist in t.
          assert (e3 : Rabs ((P w - L1) / std_normal w) * std_normal w = Rabs (P w - L1)).
          { rewrite Rabs_mult, (Rabs_pos_eq (/ std_normal w)) by
              exact (Rlt_le_incl _ _ (Rinv_pos _ q)).
            field_paths. apply Rlt_Req_neq'; exact q. }
          apply (Rmult_le_reg_r _ _ _ q). rewrite e3.
          pose proof (Rabs_pos w). pose proof (Rabs_pos (P w - L1)).
          pose proof (Rmult_le_pos _ _ (Rabs_pos (P w - L1)) (Rabs_pos w)).
          assert (e4 : Rabs (P w - L1) * (1 + Rabs w)
                       = Rabs (P w - L1) + Rabs (P w - L1) * Rabs w) by ring_paths.
          assert (e5 : 2 * (Hb + Rabs c) * std_normal w = 2 * (Hb + Rabs c) * std_normal w)
            by reflexivity.
          rewrite e4 in t. linarith.
      Qed.

      Section Second.

        Context (h' : R -> R) (hd : forall x, derivable_pt_lim h x (h' x)) (H1 : R)
          (hb1 : forall x, Rabs (h' x) ≤ H1).

        Definition stein_d2 (f : R -> R) (w : R) : R := f w + w * stein_d1 f w + h' w.

        (** For [h - c] with a bounded derivative, the bounded solution has
            [|f| ≤ 2 M₀], [|f'| ≤ 3 M₀] and [|f''| ≤ 3 (2 M₀ + H₁)], where
            [M₀ = H + |c|]. *)
        Theorem stein_solution
          : {f : R -> R & prod
              (prod (forall w, derivable_pt_lim f w (stein_d1 f w))
                    (forall w, derivable_pt_lim (stein_d1 f) w (stein_d2 f w)))
              (prod (prod (forall w, Rabs (f w) ≤ 2 * (Hb + Rabs c))
                          (forall w, Rabs (stein_d1 f w) ≤ 3 * (Hb + Rabs c)))
                    (forall w, Rabs (stein_d2 f w) ≤ 3 * (2 * (Hb + Rabs c) + H1)))}.
        Proof.
          destruct stein_first as [f [hf bf]].
          assert (d1 : forall w, derivable_pt_lim (stein_d1 f) w (stein_d2 f w)).
          { intro w. refine (limit_value _ _ _ _ _
              (derivable_pt_lim_plus _ _ w _ _
                 (derivable_pt_lim_mult _ _ w _ _ (derivable_pt_lim_id w) (hf w))
                 (derivable_pt_lim_minus _ _ w _ _ (hd w) (derivable_pt_lim_const c w)))).
            unfold stein_d2. ring_paths. }
          assert (b1 : forall w, Rabs (stein_d1 f w) ≤ 3 * (Hb + Rabs c)).
          { exact (solution_deriv_bound f (fun t => h t - c) (Hb + Rabs c) (2 * (Hb + Rabs c))
                     centered_bound hf bf). }
          refine (f; ((hf, d1), ((bf, b1), fun w => _))).
          assert (kb : forall x, Rabs (f x + h' x) ≤ 2 * (Hb + Rabs c) + H1).
          { intro x. pose proof (Rabs_triang (f x) (h' x)). pose proof (bf x). pose proof (hb1 x).
            linarith. }
          assert (d1' : forall x, derivable_pt_lim (stein_d1 f) x
                                    (x * stein_d1 f x + (f x + h' x))).
          { intro x. refine (limit_value _ _ _ _ _ (d1 x)). unfold stein_d2. ring_paths. }
          pose proof (solution_deriv_bound (stein_d1 f) (fun x => f x + h' x)
                        (2 * (Hb + Rabs c) + H1) (3 * (Hb + Rabs c)) kb d1' b1 w) as r.
          refine (Rle_rewrite_l (ap Rabs _) r). unfold stein_d2. ring_paths.
        Qed.

      End Second.

    End Solution.

  End Existence.

  (** * 5. Examples *)

  Example std_normal_at (x : R) : std_normal x = normal 0 1 x := idpath.

  Example mills_at (t : R) : mills t = std_normal t / (1 + t) := idpath.

  Example mills_rate_at (t : R)
    : mills_rate t = std_normal t * (t * t + t + 1) / ((1 + t) * (1 + t)) := idpath.

  Example stein_d1_at (h f : R -> R) (c w : R) : stein_d1 h c f w = w * f w + (h w - c)
    := idpath.

  Example stein_d2_at (h h' f : R -> R) (c w : R)
    : stein_d2 h c h' f w = f w + w * stein_d1 h c f w + h' w := idpath.

End Stein.
