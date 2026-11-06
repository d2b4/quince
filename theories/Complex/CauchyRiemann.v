(** The Cauchy–Riemann equations both ways. A complex derivative [l] at [z]
    gives the four partial derivatives of the real and imaginary parts
    there: [uₓ = Re l = v_y] and [u_y = - Im l = - vₓ]. Conversely, partial
    derivatives near [z], continuous at [z] and satisfying those equations,
    give a complex derivative at [z].

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First
    Course in Complex Analysis, edition 1.6 (August 2025), Theorem 2.3.1
    (p. 29, read on the rendered page), in parts as on p. 30. The book asks
    for the partials on an open disc; here they are on the open square of
    half-side [r], which holds a disc and lies in one. Part (b) splits an
    increment into a horizontal and a vertical step and uses the mean value
    theorem on each, so it is under [ExcludedMiddle], as [MVT] is; part (a)
    needs none.

    Contents:
    1. Limits along a line through [z]
    2. Cauchy–Riemann
    3. An increment by the mean value theorem
    4. The first-order expansion of a function of two variables
    5. The converse

    Layer: Complex.
    Dependencies: Complex CLimit, CDerivative; Analysis Complex,
    ComplexModulus, Sequences, FunctionLimits, Continuity, Derivatives,
    ExtremeValue, MeanValue, ParamContinuity; Reals Axioms, Derived, Ring,
    Order, Inequalities, Abs, AbsTriangle, Dist, MinMax; Numbers Linarith;
    Algebra CRingTactic; Hierarchy Operations, Notations, Monoid, Ring,
    Field; HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import CRingTactic.
From Quince.Analysis Require Import Sequences FunctionLimits Continuity Derivatives ExtremeValue
  MeanValue ParamContinuity Complex ComplexModulus.
From Quince.Complex Require Import CLimit CDerivative.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. Limits along a line through [z] *)

Lemma near_neq (x0 : R) : near x0 (fun x => x <> x0).
Proof. apply tr. exists 1. exact (Rlt_0_1, fun _ n _ => n). Qed.

Lemma Cinv_C_of_R (h : R) (n : h <> 0) : / C_of_R h = C_of_R (/ h).
Proof.
  assert (e : h * h + 0 * 0 = h * h) by ring_paths.
  apply path_C; cbn; unfold C_norm_sq; cbn; rewrite e; field_paths; exact (neq_not_Req _ _ n).
Qed.

(** Along the line [z + d h], for real [h], the quotient by [h] tends to [l d]. *)
Lemma C_line_limit (f : C -> C) (z l d : C) (nd : d <> 0) (hf : C_derivable_pt_lim f z l)
  (eps : R) (heps : 0 < eps)
  : near 0 (fun h : R => Cmod ((f (z + d * C_of_R h) - f z) / C_of_R h - l * d) < eps).
Proof.
  pose proof (Cmod_pos d nd) as Pd.
  refine (Trunc_rec _ (hf (eps / Cmod d) (Rdiv_pos _ _ heps Pd))). intros [r [Hr H]].
  apply tr. exists (r / Cmod d). refine (Rdiv_pos _ _ Hr Pd, fun h n Hh => _).
  assert (nh : C_of_R h <> 0) by (intro p; exact (n (ap Re p))).
  assert (nw := C_mult_neq_0 d (C_of_R h) nd nh).
  assert (mw : Cmod (d * C_of_R h - 0) < r).
  { assert (e0 : d * C_of_R h - 0 = d * C_of_R h) by cring_paths.
    assert (e1 : Rabs (h - 0) = Rabs h) by (apply ap; ring_paths).
    unfold Rdist in Hh. rewrite e1 in Hh.
    rewrite e0, Cmod_mult, Cmod_C_of_R.
    assert (e2 : Cmod d * (r / Cmod d) = r) by field_lra.
    exact (Rlt_rewrite_r e2 (Rmult_lt_compat_l _ _ _ Pd Hh)). }
  pose proof (H _ nw mw) as Q. cbn beta in Q.
  assert (e : (f (z + d * C_of_R h) - f z) / C_of_R h - l * d
              = ((f (z + d * C_of_R h) - f z) / (d * C_of_R h) - l) * d).
  { rewrite (Cinv_mult _ _ nd nh).
    transitivity ((f (z + d * C_of_R h) - f z) * / C_of_R h * (d * / d) - l * d).
    - rewrite (decfield_mult_inv d nd). cring_paths.
    - cring_paths. }
  rewrite e, Cmod_mult.
  assert (e3 : eps / Cmod d * Cmod d = eps) by field_lra.
  exact (Rlt_rewrite_r e3 (Rmult_lt_compat_r _ _ _ Pd Q)).
Qed.

Lemma C_line_Re (f : C -> C) (z l d : C) (nd : d <> 0) (hf : C_derivable_pt_lim f z l)
  : limit_pt (fun h => (Re (f (z + d * C_of_R h)) - Re (f z)) / h) 0 (Re (l * d)).
Proof.
  intros eps heps.
  refine (near_mono _ _ _ (fun h H => _)
            (near_and _ _ _ (near_neq 0) (C_line_limit f z l d nd hf eps heps))).
  destruct H as [n H]. cbn beta in H. unfold Rdist.
  refine (Rle_lt_trans _ _ _ _ H).
  rewrite (Cinv_C_of_R h n).
  refine (Rle_rewrite_l (y := Cmod _) (ap Rabs _) (Rabs_Re_le _)).
  cbn. ring_paths.
Qed.

Lemma C_line_Im (f : C -> C) (z l d : C) (nd : d <> 0) (hf : C_derivable_pt_lim f z l)
  : limit_pt (fun h => (Im (f (z + d * C_of_R h)) - Im (f z)) / h) 0 (Im (l * d)).
Proof.
  intros eps heps.
  refine (near_mono _ _ _ (fun h H => _)
            (near_and _ _ _ (near_neq 0) (C_line_limit f z l d nd hf eps heps))).
  destruct H as [n H]. cbn beta in H. unfold Rdist.
  refine (Rle_lt_trans _ _ _ _ H).
  rewrite (Cinv_C_of_R h n).
  refine (Rle_rewrite_l (y := Cmod _) (ap Rabs _) (Rabs_Im_le _)).
  cbn. ring_paths.
Qed.

(** * 2. Cauchy–Riemann *)

Lemma C_one_neq_0 : (1 : C) <> 0.
Proof. intro e. exact (R1_neq_R0 (ap Re e)). Qed.

Lemma Ci_neq_0 : Ci <> 0.
Proof. intro e. exact (R1_neq_R0 (ap Im e)). Qed.

Theorem cauchy_riemann (f : C -> C) (z l : C) (h : C_derivable_pt_lim f z l)
  : derivable_pt_lim (fun x => Re (f (Build_C x (Im z)))) (Re z) (Re l)
    * derivable_pt_lim (fun x => Im (f (Build_C x (Im z)))) (Re z) (Im l)
    * derivable_pt_lim (fun y => Re (f (Build_C (Re z) y))) (Im z) (- Im l)
    * derivable_pt_lim (fun y => Im (f (Build_C (Re z) y))) (Im z) (Re l).
Proof.
  assert (ez : Build_C (Re z) (Im z) = z) by (apply path_C; reflexivity).
  assert (ex : forall t : R, Build_C (Re z + t) (Im z) = z + 1 * C_of_R t)
    by (intro t; apply path_C; cbn; ring_paths).
  assert (ey : forall t : R, Build_C (Re z) (Im z + t) = z + Ci * C_of_R t)
    by (intro t; apply path_C; cbn; ring_paths).
  refine (_, _, _, _).
  - unfold derivable_pt_lim.
    refine (limit_value _ _ _ _ _ (limit_ext _ _ _ _ (fun t => _) (C_line_Re f z l 1 C_one_neq_0 h))).
    + cbn. ring_paths.
    + cbn beta. rewrite ex, ez. reflexivity.
  - unfold derivable_pt_lim.
    refine (limit_value _ _ _ _ _ (limit_ext _ _ _ _ (fun t => _) (C_line_Im f z l 1 C_one_neq_0 h))).
    + cbn. ring_paths.
    + cbn beta. rewrite ex, ez. reflexivity.
  - unfold derivable_pt_lim.
    refine (limit_value _ _ _ _ _ (limit_ext _ _ _ _ (fun t => _) (C_line_Re f z l Ci Ci_neq_0 h))).
    + cbn. ring_paths.
    + cbn beta. rewrite ey, ez. reflexivity.
  - unfold derivable_pt_lim.
    refine (limit_value _ _ _ _ _ (limit_ext _ _ _ _ (fun t => _) (C_line_Im f z l Ci Ci_neq_0 h))).
    + cbn. ring_paths.
    + cbn beta. rewrite ey, ez. reflexivity.
Qed.

(** * 3. An increment by the mean value theorem *)

Lemma Rdist_add_r (x a : R) : Rdist (x + a) x = Rabs a.
Proof. unfold Rdist. apply ap. ring_paths. Qed.

Section Converse.
  Context `{ExcludedMiddle}.

  Lemma increment_mvt (g g' : R -> R) (x a rho : R) (ha : Rabs a < rho)
    (hg : forall s, Rdist s x < rho -> derivable_pt_lim g s (g' s))
    : merely {c : R & prod (Rabs (c - x) ≤ Rabs a) (g (x + a) - g x = a * g' c)}.
  Proof.
    assert (cont : forall s, Rabs (s - x) ≤ Rabs a -> continuity_pt g s).
    { intros s hs. exact (derivable_continuous_pt g s _ (hg s (Rle_lt_trans _ _ _ hs ha))). }
    assert (der : forall s, Rabs (s - x) ≤ Rabs a -> derivable_pt_lim g s (g' s)).
    { intros s hs. exact (hg s (Rle_lt_trans _ _ _ hs ha)). }
    destruct (Rle_lt_dec a 0) as [[na | e0] | pa].
    - change (a < 0) in na. rewrite (Rabs_left _ na) in *.
      assert (nz : a <> 0) by (intro p; rewrite p in na; exact (Rlt_irrefl _ na)).
      assert (lt : x + a < x) by linarith.
      assert (bd : forall s, x + a ≤ s -> s ≤ x -> Rabs (s - x) ≤ - a).
      { intros s h1 h2. apply Rabs_le; linarith. }
      refine (Trunc_functor (-1) _ (MVT g (x + a) x lt (fun s h1 h2 => cont s (bd s h1 h2))
                                      (fun s h1 h2 => (g' s; der s (bd s (Rlt_le_incl _ _ h1) (Rlt_le_incl _ _ h2)))))).
      intros [c [[h1 h2] hd]]. exists c.
      assert (b := bd c (Rlt_le_incl _ _ h1) (Rlt_le_incl _ _ h2)).
      refine (b, _).
      rewrite (uniqueness_limite g c _ _ (der c b) hd).
      assert (ex : x - (x + a) = - a) by ring_paths.
      rewrite ex. field_paths. apply Rlt_Req_neq'. linarith.
    - apply tr. exists x. refine (_, _).
      + assert (ex : x - x = 0) by ring_paths.
        rewrite ex, e0. exact (Rle_refl _).
      + assert (ex : x + a = x) by (rewrite e0; ring_paths).
        rewrite ex, e0. ring_paths.
    - rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ pa)) in *.
      assert (nz : a <> 0) by (intro p; rewrite p in pa; exact (Rlt_irrefl _ pa)).
      assert (lt : x < x + a) by linarith.
      assert (bd : forall s, x ≤ s -> s ≤ x + a -> Rabs (s - x) ≤ a).
      { intros s h1 h2. apply Rabs_le; linarith. }
      refine (Trunc_functor (-1) _ (MVT g x (x + a) lt (fun s h1 h2 => cont s (bd s h1 h2))
                                      (fun s h1 h2 => (g' s; der s (bd s (Rlt_le_incl _ _ h1) (Rlt_le_incl _ _ h2)))))).
      intros [c [[h1 h2] hd]]. exists c.
      assert (b := bd c (Rlt_le_incl _ _ h1) (Rlt_le_incl _ _ h2)).
      refine (b, _).
      rewrite (uniqueness_limite g c _ _ (der c b) hd).
      assert (ex : x + a - x = a) by ring_paths.
      rewrite ex. field_paths. exact (neq_not_Req _ _ nz).
  Qed.

  (** * 4. The first-order expansion of a function of two variables *)

  Lemma cont2_expansion (u ux uy : R -> R -> R) (x0 y0 r : R) (hr : 0 < r)
    (hux : forall x y, Rdist x x0 < r -> Rdist y y0 < r
           -> derivable_pt_lim (fun s => u s y) x (ux x y))
    (huy : forall x y, Rdist x x0 < r -> Rdist y y0 < r
           -> derivable_pt_lim (fun s => u x s) y (uy x y))
    (cux : cont2_at ux x0 y0) (cuy : cont2_at uy x0 y0) (eps : R) (heps : 0 < eps)
    : merely {d : R & prod (0 < d) (forall a b, Rabs a < d -> Rabs b < d ->
        Rabs (u (x0 + a) (y0 + b) - u x0 y0 - a * ux x0 y0 - b * uy x0 y0)
        ≤ eps * (Rabs a + Rabs b))}.
  Proof.
    refine (Trunc_rec _ (cux eps heps)). intros [r1 [Hr1 H1]].
    refine (Trunc_rec _ (cuy eps heps)). intros [r2 [Hr2 H2]].
    apply tr. exists (Rmin r (Rmin r1 r2)).
    refine (Rmin_pos _ _ hr (Rmin_pos _ _ Hr1 Hr2), fun a b ha hb => _).
    pose proof (Rmin_l r (Rmin r1 r2)) as m1. pose proof (Rmin_r r (Rmin r1 r2)) as m2.
    pose proof (Rmin_l r1 r2) as m3. pose proof (Rmin_r r1 r2) as m4.
    assert (ar : Rabs a < r) by linarith. assert (br : Rabs b < r) by linarith.
    assert (ar1 : Rabs a < r1) by linarith. assert (br1 : Rabs b < r1) by linarith.
    assert (br2 : Rabs b < r2) by linarith.
    assert (dbr : Rdist (y0 + b) y0 < r) by (rewrite Rdist_add_r; exact br).
    assert (d0 : forall k : R, 0 < k -> Rdist x0 x0 < k)
      by (intros k hk; exact (Rlt_rewrite_l (Rdist_eq x0)^ hk)).
    refine (Trunc_rec _ (increment_mvt (fun s => u s (y0 + b)) (fun s => ux s (y0 + b)) x0 a r ar
                           (fun s hs => hux s _ hs dbr))). intros [c1 [h1 e1]].
    refine (Trunc_rec _ (increment_mvt (fun t => u x0 t) (fun t => uy x0 t) y0 b r br
                           (fun t ht => huy _ t (d0 r hr) ht))). intros [c2 [h2 e2]].
    cbn beta in e1, e2.
    pose proof (H1 c1 (y0 + b) (Rle_lt_trans _ _ _ h1 ar1)
                  (Rlt_rewrite_l (Rdist_add_r y0 b)^ br1)) as A.
    pose proof (H2 x0 c2 (d0 r2 Hr2) (Rle_lt_trans _ _ _ h2 br2)) as B.
    assert (e : u (x0 + a) (y0 + b) - u x0 y0 - a * ux x0 y0 - b * uy x0 y0
                = a * (ux c1 (y0 + b) - ux x0 y0) + b * (uy x0 c2 - uy x0 y0)).
    { transitivity ((u (x0 + a) (y0 + b) - u x0 (y0 + b)) + (u x0 (y0 + b) - u x0 y0)
                    - a * ux x0 y0 - b * uy x0 y0); [ring_paths | rewrite e1, e2; ring_paths]. }
    rewrite e.
    refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
    rewrite !Rabs_mult.
    pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos a) (Rlt_le_incl _ _ A)) as P1.
    pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos b) (Rlt_le_incl _ _ B)) as P2.
    unfold Rdist in P1, P2.
    assert (e4 : eps * (Rabs a + Rabs b) = Rabs a * eps + Rabs b * eps) by ring_paths.
    rewrite e4. linarith.
  Qed.

  (** * 5. The converse *)

  Theorem cauchy_riemann_converse (f : C -> C) (z : C) (r : R) (hr : 0 < r)
    (ux uy vx vy : R -> R -> R)
    (hux : forall x y, Rdist x (Re z) < r -> Rdist y (Im z) < r
           -> derivable_pt_lim (fun s => Re (f (Build_C s y))) x (ux x y))
    (huy : forall x y, Rdist x (Re z) < r -> Rdist y (Im z) < r
           -> derivable_pt_lim (fun s => Re (f (Build_C x s))) y (uy x y))
    (hvx : forall x y, Rdist x (Re z) < r -> Rdist y (Im z) < r
           -> derivable_pt_lim (fun s => Im (f (Build_C s y))) x (vx x y))
    (hvy : forall x y, Rdist x (Re z) < r -> Rdist y (Im z) < r
           -> derivable_pt_lim (fun s => Im (f (Build_C x s))) y (vy x y))
    (cux : cont2_at ux (Re z) (Im z)) (cuy : cont2_at uy (Re z) (Im z))
    (cvx : cont2_at vx (Re z) (Im z)) (cvy : cont2_at vy (Re z) (Im z))
    (e1 : ux (Re z) (Im z) = vy (Re z) (Im z)) (e2 : uy (Re z) (Im z) = - vx (Re z) (Im z))
    : C_derivable_pt_lim f z (Build_C (ux (Re z) (Im z)) (vx (Re z) (Im z))).
  Proof.
    intros eps heps.
    pose proof (Rhalf_pos _ heps) as p1. pose proof (Rhalf_pos _ p1) as p2.
    pose proof (Rhalf_pos _ p2) as p3.
    pose proof (Rhalf_sum eps) as s1. pose proof (Rhalf_sum (eps / 2)) as s2.
    pose proof (Rhalf_sum (eps / 2 / 2)) as s3.
    refine (Trunc_rec _ (cont2_expansion (fun s t => Re (f (Build_C s t))) ux uy (Re z) (Im z) r hr
                           hux huy cux cuy _ p3)). intros [d1 [Hd1 H1]].
    refine (Trunc_rec _ (cont2_expansion (fun s t => Im (f (Build_C s t))) vx vy (Re z) (Im z) r hr
                           hvx hvy cvx cvy _ p3)). intros [d2 [Hd2 H2]].
    apply tr. exists (Rmin d1 d2). refine (Rmin_pos _ _ Hd1 Hd2, fun h n Hh => _).
    assert (e0 : h - 0 = h) by cring_paths.
    rewrite e0 in Hh.
    pose proof (Rmin_l d1 d2) as m1. pose proof (Rmin_r d1 d2) as m2.
    pose proof (Rabs_Re_le h) as ra. pose proof (Rabs_Im_le h) as rb.
    pose proof (H1 (Re h) (Im h) ltac:(linarith) ltac:(linarith)) as E1.
    pose proof (H2 (Re h) (Im h) ltac:(linarith) ltac:(linarith)) as E2.
    cbn beta in E1, E2.
    assert (ez : Build_C (Re z) (Im z) = z) by (apply path_C; reflexivity).
    assert (ezh : Build_C (Re z + Re h) (Im z + Im h) = z + h) by (apply path_C; reflexivity).
    rewrite ez, ezh, e2 in E1. rewrite ez, ezh, <- e1 in E2.
    set (l := Build_C (ux (Re z) (Im z)) (vx (Re z) (Im z))).
    set (w := f (z + h) - f z - l * h).
    assert (hRe : Rabs (Re w) ≤ eps / 2 / 2 / 2 * (Rabs (Re h) + Rabs (Im h))).
    { refine (Rle_rewrite_l (ap Rabs _) E1). unfold w, l. cbn. ring_paths. }
    assert (hIm : Rabs (Im w) ≤ eps / 2 / 2 / 2 * (Rabs (Re h) + Rabs (Im h))).
    { refine (Rle_rewrite_l (ap Rabs _) E2). unfold w, l. cbn. ring_paths. }
    pose proof (Cmod_pos h n) as Pm.
    assert (hab : eps / 2 / 2 / 2 * (Rabs (Re h) + Rabs (Im h))
                  ≤ eps / 2 / 2 / 2 * (Cmod h + Cmod h))
      by (apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ p3) | linarith]).
    assert (bound : Cmod w ≤ (eps / 2) * Cmod h).
    { pose proof (Cmod_le_parts w) as par.
      assert (ee : eps / 2 * Cmod h = eps / 2 / 2 / 2 * (Cmod h + Cmod h)
                                      + eps / 2 / 2 / 2 * (Cmod h + Cmod h)).
      { transitivity ((eps / 2 / 2 + eps / 2 / 2) * Cmod h); [rewrite s2; reflexivity |].
        transitivity (((eps / 2 / 2 / 2 + eps / 2 / 2 / 2) + (eps / 2 / 2 / 2 + eps / 2 / 2 / 2)) * Cmod h);
          [rewrite s3; reflexivity | ring_paths]. }
      rewrite ee. linarith. }
    assert (eq : (f (z + h) - f z) / h - l = w / h).
    { unfold w. transitivity ((f (z + h) - f z) / h - l * (h / h)).
      - rewrite (decfield_mult_inv h n). cring_paths.
      - cring_paths. }
    rewrite eq, Cmod_mult, (Cmod_inv h n).
    refine (Rle_lt_trans _ (eps / 2) _ _ _).
    - assert (e3 : forall k m : R, 0 < m -> k * m * / m = k) by (intros k m pm; field_lra).
      refine (Rle_rewrite_r (e3 _ _ Pm) _).
      exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ Pm)) bound).
    - linarith.
  Qed.
End Converse.
