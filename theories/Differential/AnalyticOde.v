(** Cauchy's theorem for one autonomous equation [u' = f (u)], [u (0) = 0], with [f] a
    power series: let [|a_k| r^k ≤ M] with [r, M > 0], and let [f (y) = Σ_k a_k y^k] for
    [|y| < r]. The coefficients [c] of the formal solution satisfy [|c n| τⁿ ≤ r / 2] at
    [τ = r / (4 M)]; their series converges for [|t| < τ] ([analytic_ode_cv]), and its sum
    [u] satisfies [u (0) = 0] ([analytic_ode_zero]), [|u (t)| ≤ r / 2] and
    [u' (t) = f (u (t))] for [|t| < τ] ([analytic_ode_solution]). A power series
    [Σ c'_n tⁿ] with [c'_0 = 0] and [|c'_n| sⁿ] bounded for some [s > 0], whose sum [v] has
    [v' (t) = f (v (t))] for [|t| < s], has [c' = c] ([analytic_ode_unique]).

    Original, following T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya
    theorem (McGill, 2011), Theorem 9, p. 6: the problem [u' = f (u)], [u (0) = e], "with
    [f : C → C] analytic at 0, has a unique solution [u] that is analytic at 0".
    Differences: the field is [R]; [e = 0], to which p. 4 reduces; [f] is given by its
    series on [|y| < r] with [|a_k| r^k ≤ M]; a radius [r / (4 M)] is given, smaller than
    the [r / (2 M)] of the closed-form majorant solution (the source's (18) and its
    estimate [R ≥ r / M] are misprinted); and uniqueness is among power series with a
    positive radius, which is what "analytic at 0" asks.

    Contents:
    1. Convergence
    2. The equation
    3. Uniqueness

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Spaces.Nat.Core.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Pow.
From Quince.Reals Require Import Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import LimitOrder.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import AbsoluteSeries.
From Quince.Analysis Require Import GeometricSeries.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import Radius.
From Quince.Analysis Require Import PowerSeriesTerms.
From Quince.Analysis Require Import PowerSeries.
From Quince.Analysis Require Import PsIdentity.
From Quince.Analysis Require Import MultiMajorant.
From Quince.Analysis Require Import Majorant.
From Quince.Analysis Require Import MajorantSubst.
From Quince.Analysis Require Import MajorantBound.
From Quince.Analysis Require Import MajorantSubstSum.

Local Open Scope hierarchy_scope.

Section Cauchy.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (r M : R) (hr : 0 < r)
    (hM : 0 < M) (ha : forall k, Rabs (a k) * pow r k ≤ M)
    (f : R -> R) (hf : forall y, Rabs y < r -> infinite_sum (fun k => a k * pow y k) (f y)).

  Let A (k : nat) : R := M / pow r k.

  Let hA : ps_majorises A a := ps_majorises_geom a r M hr ha.

  Let hA0 : forall k, 0 ≤ A k := ps_majorises_nonneg A a hA.

  Let hC : ps_majorises (ode_ps_coef A) (ode_ps_coef a) := ode_ps_coef_majorises A a hA.

  Let hτ : 0 < r / (4 * M).
  Proof. assert (h4 : 0 < 4 * M) by linarith. exact (Rmult_lt_0_compat _ _ hr (Rinv_pos _ h4)). Qed.

  (** * 1. Convergence *)

  (** The majorant series converges for [0 ≤ y < τ], to at most [r / 2]. *)
  Lemma analytic_ode_major_cv (y : R) (hy0 : 0 ≤ y) (hy : y < r / (4 * M))
    : {ρ : R & prod (infinite_sum (fun n => ode_ps_coef A n * pow y n) ρ)
                    (prod (0 ≤ ρ) (ρ ≤ r / 2))}.
  Proof.
    set (τ := r / (4 * M)) in *. set (C := ode_ps_coef A).
    assert (hCn : forall n, 0 ≤ C n) by exact (ode_ps_coef_nonneg A hA0).
    assert (hCτ : forall n, C n * pow τ n ≤ r / 2).
    { intros n. refine (Rle_trans _ _ _ _ (ode_ps_geom_partial_le r M hr hM n)).
      exact (sum_f_R0_term_le (fun k => C k * pow τ k)
               (fun k => Rmult_le_pos _ _ (hCn k) (pow_le _ k (Rlt_le_incl _ _ hτ))) n n
               (leq_refl n)). }
    assert (τn : τ <> 0) by (intros p; rewrite p in hτ; linarith).
    set (q := y / τ).
    assert (hq0 : 0 ≤ q) by exact (Rmult_le_pos _ _ hy0 (Rlt_le_incl _ _ (Rinv_pos _ hτ))).
    assert (hyq : y = τ * q) by (unfold q; cfield_paths; exact τn).
    assert (hq1 : q < 1).
    { assert (e : τ * 1 = τ) by cring_paths.
      assert (h : τ * q < τ * 1) by (rewrite <- hyq, e; exact hy).
      exact (Rmult_lt_reg_l _ _ _ hτ h). }
    assert (hq : Rabs q < 1) by (rewrite (Rabs_right _ hq0); exact hq1).
    assert (hterm : forall n, Rabs (C n * pow y n) ≤ r / 2 * pow q n).
    { intros n. rewrite (Rabs_right _ (Rmult_le_pos _ _ (hCn n) (pow_le _ n hy0))).
      rewrite hyq, pow_mult_distrib.
      assert (e : C n * (pow τ n * pow q n) = C n * pow τ n * pow q n) by cring_paths.
      rewrite e. exact (Rmult_le_compat_r _ _ _ (pow_le _ n hq0) (hCτ n)). }
    destruct (sum_cv_compare (fun n => C n * pow y n) (fun n => r / 2 * pow q n) hterm
                (r / 2 * / (1 - q)) (infinite_sum_scal (r / 2) _ _ (GP_infinite q hq)))
      as [ρ hρ].
    refine (ρ; (hρ, (_, _))).
    - refine (Un_cv_le (fun _ => 0) _ 0 ρ (Un_cv_const 0) hρ (fun N => _)).
      exact (cond_pos_sum _ N (fun n => Rmult_le_pos _ _ (hCn n) (pow_le y n hy0))).
    - refine (Un_cv_le _ (fun _ => r / 2) ρ (r / 2) hρ (Un_cv_const _) (fun N => _)).
      refine (Rle_trans _ _ _ _ (ode_ps_geom_partial_le r M hr hM N)).
      apply sum_Rle. intros n _. apply Rmult_le_compat_l; [exact (hCn n)|].
      exact (pow_incr _ _ n hy0 (Rlt_le_incl _ _ hy)).
  Qed.

  Theorem analytic_ode_cv (t : R) (ht : Rabs t < r / (4 * M))
    : {u : R & infinite_sum (fun n => ode_ps_coef a n * pow t n) u}.
  Proof.
    destruct (analytic_ode_major_cv (Rabs t) (Rabs_pos t) ht) as [ρ [hρ _]].
    refine (sum_cv_compare _ _ (fun n => _) ρ hρ).
    rewrite Rabs_mult, pow_abs.
    exact (Rmult_le_compat_r _ _ _ (pow_le _ n (Rabs_pos t)) (hC n)).
  Qed.

  (** * 2. The equation *)

  Context (u : R -> R)
    (hu : forall t, Rabs t < r / (4 * M) ->
                    infinite_sum (fun n => ode_ps_coef a n * pow t n) (u t)).

  Lemma analytic_ode_zero : u 0 = 0.
  Proof.
    assert (h0 : Rabs 0 < r / (4 * M)) by (rewrite Rabs_R0; exact hτ).
    assert (z : infinite_sum (fun n => ode_ps_coef a n * pow 0 n) 0).
    { refine (Un_cv_ext (fun _ => 0) _ 0 (fun N => _) (Un_cv_const 0)).
      assert (hz : forall n, (n <= N)%nat -> ode_ps_coef a n * pow 0 n = 0).
      { intros n _. destruct n as [|n]; [rewrite ode_ps_coef_0 | rewrite pow_S]; cring_paths. }
      rewrite (sum_eq _ (fun _ => 0) N hz), sum_cte. cring_paths. }
    exact (infinite_sum_unique _ _ _ (hu 0 h0) z).
  Qed.

  (** For [|t| < τ], [|u (t)| ≤ r / 2] and the series of [ps_subst a c] at [t] sums to
      [f (u (t))]. *)
  Lemma analytic_ode_rhs (t : R) (ht : Rabs t < r / (4 * M))
    : prod (Rabs (u t) ≤ r / 2) (infinite_sum (fun n => ps_subst a (ode_ps_coef a) n * pow t n)
                                   (f (u t))).
  Proof.
    set (y := (Rabs t + r / (4 * M)) / 2).
    pose proof (Rabs_pos t) as t0.
    assert (hty : Rabs t < y) by (unfold y; linarith).
    assert (hyτ : y < r / (4 * M)) by (unfold y; linarith).
    assert (hy0 : 0 < y) by linarith.
    destruct (analytic_ode_major_cv y (Rlt_le_incl _ _ hy0) hyτ) as [ρ [hρ [hρ0 hρle]]].
    set (θ := Rabs t / y).
    assert (yn : y <> 0) by (intros p; rewrite p in hy0; linarith).
    assert (hθ0 : 0 ≤ θ) by exact (Rmult_le_pos _ _ t0 (Rlt_le_incl _ _ (Rinv_pos _ hy0))).
    assert (eθ : Rabs t = θ * y) by (unfold θ; cfield_paths; exact yn).
    assert (hθ1 : θ < 1).
    { assert (e1 : 1 * y = y) by cring_paths.
      assert (h : θ * y < 1 * y) by (rewrite <- eθ, e1; exact hty).
      rewrite (Rmult_comm θ), (Rmult_comm 1) in h. exact (Rmult_lt_reg_l _ _ _ hy0 h). }
    assert (ht' : Rabs t ≤ θ * y) by (rewrite <- eθ; apply Rle_refl).
    assert (hρr : Rabs ρ < r) by (rewrite (Rabs_right _ hρ0); linarith).
    pose proof (geom_majorant_sum r M ρ hr hρr) as hSA.
    pose proof (ps_subst_inner_le _ _ hC y (Rlt_le_incl _ _ hy0) θ hθ0 hθ1 ρ hρ t ht'
                  (u t) (hu t ht)) as hle.
    refine (Rle_trans _ _ _ hle hρle, _).
    assert (hur : Rabs (u t) < r) by linarith.
    exact (ps_subst_sum a A hA _ _ hC (ode_ps_coef_0 A) y (Rlt_le_incl _ _ hy0) θ hθ0 hθ1 ρ hρ
             _ hSA t ht' (u t) (hu t ht) (f (u t)) (hf (u t) hur)).
  Qed.

  (** Theorem 9 with a radius: [|u (t)| ≤ r / 2] and [u' (t) = f (u (t))]
      for [|t| < r / (4 M)]. *)
  Theorem analytic_ode_solution (t : R) (ht : Rabs t < r / (4 * M))
    : prod (Rabs (u t) ≤ r / 2) (derivable_pt_lim u t (f (u t))).
  Proof.
    refine (fst (analytic_ode_rhs t ht), _).
    assert (hb : ps_bounded (ode_ps_coef a) (r / (4 * M)))
      by exact (tr (r / 2; ode_ps_coef_bounded a r M hr hM ha)).
    refine (ps_derivative _ _ hb u hu (fun x => f (u x)) (fun x hx => _) t ht).
    refine (infinite_sum_ext _ _ _ (fun k => _) (snd (analytic_ode_rhs x hx))).
    exact (ap (fun z => z * pow x k) (ode_ps_coef_step a k)^).
  Qed.

End Cauchy.

(** * 3. Uniqueness *)

Section Unique.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (r M : R) (hr : 0 < r)
    (ha : forall k, Rabs (a k) * pow r k ≤ M)
    (f : R -> R) (hf : forall y, Rabs y < r -> infinite_sum (fun k => a k * pow y k) (f y))
    (c' : nat -> R) (hc0 : c' O = 0) (s : R) (hs : 0 < s) (hb : ps_bounded c' s)
    (v : R -> R) (hv : forall t, Rabs t < s -> infinite_sum (fun n => c' n * pow t n) (v t))
    (hder : forall t, Rabs t < s -> derivable_pt_lim v t (f (v t))).

  (** The derived series of [c'] sums to [f (v (t))] for [|t| < s]. *)
  Lemma analytic_ode_unique_deriv (t : R) (ht : Rabs t < s)
    : infinite_sum (fun k => ps_deriv c' k * pow t k) (f (v t)).
  Proof.
    set (g := fun x => match LEM (Rabs x < s) _ with
                       | inl h => (ps_deriv_cv c' s hb x h).1
                       | inr _ => 0 end).
    assert (hg : forall x, Rabs x < s -> infinite_sum (fun k => ps_deriv c' k * pow x k) (g x)).
    { intros x hx. unfold g. destruct (LEM (Rabs x < s) _) as [h|n].
      - exact (ps_deriv_cv c' s hb x h).2.
      - destruct (n hx). }
    pose proof (ps_derivative c' s hb v hv g hg t ht) as d.
    rewrite <- (uniqueness_limite v t _ _ d (hder t ht)). exact (hg t ht).
  Qed.

  (** Near [0] the series of [ps_subst a c'] sums to [f (v (t))]. *)
  Lemma analytic_ode_unique_rhs
    : merely {y : R & prod (0 < y) (forall t, Rabs t < y ->
        prod (Rabs t < s) (infinite_sum (fun n => ps_subst a c' n * pow t n) (f (v t))))}.
  Proof.
    refine (Trunc_functor (-1) (fun bK => _) hb). destruct bK as [K hK].
    assert (K0 : 0 ≤ K).
    { pose proof (hK O) as h0. rewrite hc0, Rabs_R0 in h0.
      assert (e : 0 * pow s 0 = 0) by cring_paths. rewrite e in h0. exact h0. }
    assert (hd : 0 < 8 * K + 2 * r) by linarith.
    assert (dn : 8 * K + 2 * r <> 0) by (intros p; rewrite p in hd; linarith).
    (* [q = r / (8 K + 2 r)] gives [q ≤ 1 / 2] and [4 K q < r]. *)
    set (q := r / (8 * K + 2 * r)).
    assert (hq0 : 0 < q) by exact (Rmult_lt_0_compat _ _ hr (Rinv_pos _ hd)).
    assert (hq2 : q ≤ 1 / 2).
    { assert (e : 1 / 2 - q = 4 * K / (8 * K + 2 * r)).
      { unfold q. cfield_paths. repeat split; first [exact dn | intros p; linarith]. }
      assert (h : 0 ≤ 4 * K / (8 * K + 2 * r)).
      { refine (Rmult_le_pos _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hd))). linarith. }
      linarith. }
    assert (h4 : 4 * K * q < r).
    { assert (e : r - 4 * K * q = r * (4 * K + 2 * r) / (8 * K + 2 * r)).
      { unfold q. cfield_paths. repeat split; first [exact dn | intros p; linarith]. }
      assert (h : 0 < r * (4 * K + 2 * r) / (8 * K + 2 * r)).
      { assert (h1 : 0 < 4 * K + 2 * r) by linarith.
        exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ hr h1) (Rinv_pos _ hd)). }
      linarith. }
    set (y := s * q).
    assert (hy0 : 0 < y) by exact (Rmult_lt_0_compat _ _ hs hq0).
    assert (hys : y ≤ s / 2).
    { assert (e : s / 2 = s * (1 / 2)) by (cfield_paths; intros p; linarith).
      rewrite e. exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hs) hq2). }
    assert (hKq : 0 ≤ K * q) by exact (Rmult_le_pos _ _ K0 (Rlt_le_incl _ _ hq0)).
    assert (h12 : 0 ≤ 1 / 2) by linarith.
    (* Since [c' 0 = 0], [|c'_n| yⁿ ≤ K qⁿ ≤ 2 K q (1 / 2)ⁿ]. *)
    assert (hterm : forall n, Rabs (Rabs (c' n) * pow y n) ≤ 2 * K * q * pow (1 / 2) n).
    { intros n.
      rewrite (Rabs_right _ (Rmult_le_pos _ _ (Rabs_pos _) (pow_le y _ (Rlt_le_incl _ _ hy0)))).
      destruct n as [|m].
      - rewrite hc0, Rabs_R0. assert (e : 0 * pow y 0 = 0) by cring_paths. rewrite e.
        refine (Rmult_le_pos _ _ _ (pow_le _ 0 h12)). linarith.
      - unfold y. rewrite pow_mult_distrib.
        refine (Rle_trans _ (K * pow q (S m)) _ _ _).
        + assert (e : Rabs (c' (S m)) * (pow s (S m) * pow q (S m))
                      = Rabs (c' (S m)) * pow s (S m) * pow q (S m)) by cring_paths.
          rewrite e.
          exact (Rmult_le_compat_r _ _ _ (pow_le q _ (Rlt_le_incl _ _ hq0)) (hK (S m))).
        + rewrite !pow_S.
          assert (e : 2 * K * q * (1 / 2 * pow (1 / 2) m) = K * q * pow (1 / 2) m)
            by (cfield_paths; intros p; linarith).
          assert (e' : K * (q * pow q m) = K * q * pow q m) by cring_paths.
          rewrite e, e'. apply Rmult_le_compat_l; [exact hKq|].
          exact (pow_incr _ _ m (Rlt_le_incl _ _ hq0) hq2). }
    assert (h12a : Rabs (1 / 2) < 1) by (rewrite (Rabs_right _ h12); linarith).
    pose proof (infinite_sum_scal (2 * K * q) _ _ (GP_infinite (1 / 2) h12a)) as hgeom.
    destruct (sum_cv_compare _ _ hterm _ hgeom) as [ρ hρ].
    assert (hρle : ρ ≤ 4 * K * q).
    { assert (e : 2 * K * q * / (1 - 1 / 2) = 4 * K * q).
      { cfield_paths. repeat split; intros p; linarith. }
      rewrite <- e.
      exact (infinite_sum_le _ _ _ _ (fun n => Rle_trans _ _ _ (Rle_abs _) (hterm n)) hρ hgeom). }
    assert (hρ0 : 0 ≤ ρ).
    { refine (Un_cv_le (fun _ => 0) _ 0 ρ (Un_cv_const 0) hρ (fun N => _)).
      exact (cond_pos_sum _ N (fun n => Rmult_le_pos _ _ (Rabs_pos _)
                                         (pow_le y n (Rlt_le_incl _ _ hy0)))). }
    assert (hρr : Rabs ρ < r) by (rewrite (Rabs_right _ hρ0); linarith).
    pose proof (geom_majorant_sum r M ρ hr hρr) as hSA.
    pose proof (ps_majorises_geom a r M hr ha) as hA.
    assert (hC' : ps_majorises (fun n => Rabs (c' n)) c') by exact (fun k => Rle_refl _).
    assert (hC'0 : Rabs (c' O) = 0) by (rewrite hc0; exact Rabs_R0).
    assert (h12b : 1 / 2 < 1) by linarith.
    refine (y / 2; (_, fun t ht => _)); [linarith|].
    assert (hts : Rabs t < s) by linarith.
    assert (ht' : Rabs t ≤ 1 / 2 * y) by linarith.
    pose proof (ps_subst_inner_le c' _ hC' y (Rlt_le_incl _ _ hy0) _ h12 h12b ρ hρ t ht'
                  (v t) (hv t hts)) as hle.
    assert (hvr : Rabs (v t) < r) by linarith.
    exact (hts, ps_subst_sum a _ hA c' _ hC' hC'0 y (Rlt_le_incl _ _ hy0) _ h12 h12b ρ hρ _ hSA
                  t ht' (v t) (hv t hts) (f (v t)) (hf (v t) hvr)).
  Qed.

  Lemma analytic_ode_unique_step (k : nat) : ps_deriv c' k = ps_subst a c' k.
  Proof.
    refine (Trunc_rec (fun h => _) analytic_ode_unique_rhs). destruct h as [y [hy h]].
    exact (ps_unique _ _ y hy (fun x => f (v x))
             (fun x hx => analytic_ode_unique_deriv x (fst (h x hx))) (fun x hx => snd (h x hx)) k).
  Qed.

  (** Uniqueness: [c'] is the formal solution. *)
  Theorem analytic_ode_unique (n : nat) : c' n = ode_ps_coef a n.
  Proof.
    assert (h : forall n j, (j <= n)%nat -> c' j = ode_ps_coef a j).
    { intros m. induction m as [|m IH]; intros [|j] hj.
      - rewrite hc0, ode_ps_coef_0. reflexivity.
      - exact (Empty_rec (not_lt_zero_r _ hj)).
      - rewrite hc0, ode_ps_coef_0. reflexivity.
      - pose proof (INR_S_pos j) as P.
        refine (Rmult_eq_reg_l (INR (S j)) _ _ P _).
        refine (analytic_ode_unique_step j @ _ @ (ode_ps_coef_step a j)^).
        apply ps_subst_ext. intros i hi. exact (IH i (leq_trans hi (leq_pred' hj))). }
    exact (h n n (leq_refl n)).
  Qed.

End Unique.

