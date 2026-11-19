(** Continuity and termwise differentiation of a power series inside
    a radius. Let [|a k| r^k] be bounded and [f x] be the sum of
    [sum a k x^k] for [|x| < r]. On [[- rho, rho]] with
    [|x| < rho < r] the series is dominated by [sum |a k| rho^k], which
    converges by Abel's lemma, so by the M-test the partial sums
    converge uniformly and [f] is continuous at [x]. The derived series
    [sum (k + 1) a (k + 1) x^k] converges for [|x| < r], dominated by a
    multiple of [sum (k + 1) (rho / r)^k]; if [g x] is its sum, then
    under [ExcludedMiddle] [f] has derivative [g x] at [x], the
    derivatives of the partial sums converging uniformly.

    Original; Rocq Stdlib's PSeries_reg.v ([CVU_cv]) and Ranalysis4.v
    ([derivable_pt_lim_fs]) gave the statement list only.

    Contents:
    1. The interval around [x]
    2. Continuity
    3. The derived series and the derivative

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Pow Sum.
From Quince.Analysis Require Import Sequences Series FunctionLimits Continuity Derivatives
  CauchyComplete AbsoluteSeries RatioTest Radius UniformConvergence UniformDerivative
  PowerSeriesTerms.
Local Open Scope hierarchy_scope.

Section PowerSeries.

  (** * 1. The interval around [x] *)

  Definition ps_rho `{lem : ExcludedMiddle} `{ua : Univalence}
      (r : R) (x : R) : R := (Rabs x + r) / 2.

  Example ps_rho_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
      (r : R) (x : R) : ps_rho r x = (Rabs x + r) / 2 := idpath.

  Lemma ps_rho_bounds `{lem : ExcludedMiddle} `{ua : Univalence} (r : R) (x : R) (hx : Rabs x < r)
    : (Rabs x < (ps_rho r) x) * (ps_rho r x < r) * (0 ≤ (ps_rho r) x) * (0 < r).
  Proof.
    pose proof (Rmid_gt _ _ hx) as h1.
    refine (((h1, Rmid_lt _ _ hx), Rle_trans _ _ _ (Rabs_pos x) (Rlt_le_incl _ _ h1)), _).
    exact (Rle_lt_trans _ _ _ (Rabs_pos x) hx).
  Qed.

  Lemma in_interval `{lem : ExcludedMiddle} `{ua : Univalence}
      (rho y : R) (h1 : - rho ≤ y) (h2 : y ≤ rho) : Rabs y ≤ rho.
  Proof. exact (Rabs_le y rho h1 h2). Qed.

  (** * 2. Continuity *)

  Theorem ps_continuity `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : nat -> R) (r : R) (hb : ps_bounded a r) (f : R -> R)
      (hf : forall x, Rabs x < r -> infinite_sum (fun k => a k * pow x k) (f x))
      (x : R) (hx : Rabs x < r) : continuity_pt f x.
  Proof.
    destruct (ps_rho_bounds r x hx) as [[[hxr hrr] r0] _]. set (rho := ps_rho r x) in *.
    destruct (abel_lemma a r rho hb (Rlt_rewrite_l (Rabs_pos_eq rho r0)^ hrr)) as [s hs].
    destruct (Rabs_def2 _ _ hxr) as [xh lx].
    refine (cvu_continuity _ f (- rho) rho
              (weierstrass_m (fun k y => a k * pow y k) _ (- rho) rho s hs (fun k y h1 h2 => _) f
                 (fun y h1 h2 => hf y (Rle_lt_trans _ _ _ (in_interval rho y h1 h2) hrr)))
              x (fun n => derivable_continuous_pt _ x _ (derivable_pt_lim_ps_partial_dpow a n x))
              lx xh).
    refine (Rle_rewrite_r _ (term_bound a rho y (in_interval rho y h1 h2) k)).
    rewrite Rabs_mult, (Rabs_pos_eq (pow rho k) (pow_le rho k r0)). reflexivity.
  Qed.

  (** * 3. The derived series and the derivative *)

  Lemma ps_deriv_dominated `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : nat -> R) (r : R) (x : R) (hx : Rabs x < r) (M : R)
    (hM : forall n, Rabs (a n) * pow r n ≤ M)
    : {s : R & infinite_sum (fun k => M / r * (INR (S k) * pow (ps_rho r x / r) k)) s}.
  Proof.
    destruct (ps_rho_bounds r x hx) as [[[hxr hrr] r0] rpos]. set (rho := ps_rho r x) in *.
    assert (q0 : 0 < rho / r).
    { exact (Rdiv_pos _ _ (Rle_lt_trans _ _ _ (Rabs_pos x) hxr) rpos). }
    assert (q1 : rho / r < 1).
    { refine (Rlt_rewrite_r _ (Rmult_lt_compat_r _ _ _ (Rinv_pos _ rpos) hrr)).
      cfield_paths. exact (Rlt_neq _ rpos). }
    destruct (sum_n_geometric _ q0 q1) as [s hs].
    exact (M / r * s; infinite_sum_scal _ _ _ hs).
  Qed.

  Theorem ps_deriv_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : nat -> R) (r : R) (hb : ps_bounded a r) (x : R) (hx : Rabs x < r)
    : {s : R & infinite_sum (fun k => ps_deriv a k * pow x k) s}.
  Proof.
    destruct (ps_rho_bounds r x hx) as [[[hxr hrr] r0] rpos].
    apply R_complete, cauchy_merely. refine (Trunc_functor (-1) _ hb). intros [M hM].
    destruct (ps_deriv_dominated a r x hx M hM) as [s hs].
    exact (sum_cauchy_compare _ _ (deriv_term_bound a r M (ps_rho r x) x rpos hM
                                     (Rlt_le_incl _ _ hxr)) s hs).
  Qed.

  Theorem ps_derivative `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : nat -> R) (r : R) (hb : ps_bounded a r) (f : R -> R)
      (hf : forall x, Rabs x < r -> infinite_sum (fun k => a k * pow x k) (f x)) (g : R -> R)
    (hg : forall x, Rabs x < r -> infinite_sum (fun k => ps_deriv a k * pow x k) (g x))
    (x : R) (hx : Rabs x < r)
    : derivable_pt_lim f x (g x).
  Proof.
    destruct (ps_rho_bounds r x hx) as [[[hxr hrr] r0] rpos]. set (rho := ps_rho r x) in *.
    destruct (Rabs_def2 _ _ hxr) as [xh lx].
    intros eps he. refine (Trunc_rec _ hb). intros [M hM].
    destruct (ps_deriv_dominated a r x hx M hM) as [s hs].
    refine (derivable_pt_lim_cvu (fun n => ps_partial a (S n)) (fun n => ps_partial (ps_deriv a) n)
              f g (- rho) rho (fun n y _ _ => derivable_pt_lim_ps_partial a n y)
              (fun y h1 h2 => Un_cv_shift_S _ _
                                (hf y (Rle_lt_trans _ _ _ (in_interval rho y h1 h2) hrr)))
              (weierstrass_m (fun k y => ps_deriv a k * pow y k) _ (- rho) rho _ hs
                 (fun k y h1 h2 => deriv_term_bound a r M rho y rpos hM (in_interval rho y h1 h2) k)
                 g (fun y h1 h2 => hg y (Rle_lt_trans _ _ _ (in_interval rho y h1 h2) hrr)))
              x lx xh eps he).
  Qed.

End PowerSeries.
