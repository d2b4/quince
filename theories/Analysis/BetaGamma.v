(** The Beta function through the Gamma function: under
    [ExcludedMiddle], [B (x, y) = Γ x Γ y / Γ (x + y)] for [x, y > 0]
    ([beta_gamma]). Fix [y]. [B (x, y)] is log-convex in [x]
    ([beta_log_convex]): on each head of BetaReal the integrand is the
    exponential of an affine function of [x], so GammaConvex's
    [exp_affine_convex] bounds it pointwise and the proof of
    [gamma_log_convex] repeats. Then
    [f x = B (x, y) Γ (x + y) / Γ y] ([beta_gamma_ratio]) is positive and
    log-convex, satisfies [f (x + 1) = x f x] by BetaRecurrence's
    [beta_succ], and [f 1 = 1] by [beta_one]; Bohr–Mollerup makes it
    [Γ]. With [Γ (1/2) = √π], [B (1/2, 1/2) = π] ([beta_half_half]).

    Original; the formula is E. Artin, The Gamma Function (transl.
    M. Butler, Holt, Rinehart and Winston, 1964), eq. (2.13), p. 19,
    proved there the same way, with the log-convexity from Theorem 1.9,
    p. 10; P. Flajolet and R. Sedgewick, Analytic Combinatorics (2009),
    Note B.10, p. 747, state it for complex [p, q] with positive real
    parts, without proof; here [x] and [y] are real.

    Contents:
    1. The integrand as one exponential
    2. [B] is log-convex in [x]
    3. The ratio [B (x, y) Γ (x + y) / Γ y]
    4. The formula

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Exp Ln Rpower Sqrt ImproperLeft GammaReal GammaConvex
  GammaHalf ConvexSet BohrMollerup BetaReal BetaRecurrence Pi.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The integrand as one exponential *)

Lemma beta_integrand_exp_l `{lem : ExcludedMiddle} `{ua : Univalence} (x y t : R)
  : beta_integrand x y t = exp (x * ln t + ((y - 1) * ln (1 - t) - ln t)).
Proof. unfold beta_integrand, Rpower. rewrite <- exp_plus. apply ap. cring_paths. Qed.

Lemma beta_integrand_exp_r `{lem : ExcludedMiddle} `{ua : Univalence} (x y t : R)
  : beta_integrand y x t = exp (x * ln (1 - t) + ((y - 1) * ln t - ln (1 - t))).
Proof. unfold beta_integrand, Rpower. rewrite <- exp_plus. apply ap. cring_paths. Qed.

Section BetaGamma.

  (** * 2. [B] is log-convex in [x] *)

  Theorem beta_log_convex `{lem : ExcludedMiddle} `{ua : Univalence}
    (x1 x2 lam y : R) (hx1 : 0 < x1) (hx2 : 0 < x2) (hy : 0 < y)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hz : 0 < lam * x1 + (1 - lam) * x2)
    : beta (lam * x1 + (1 - lam) * x2) y hz hy
      ≤ Rpower (beta x1 y hx1 hy) lam * Rpower (beta x2 y hx2 hy) (1 - lam).
  Proof.
    pose proof (beta_pos x1 y hx1 hy) as hA. pose proof (beta_pos x2 y hx2 hy) as hB.
    set (A := beta x1 y hx1 hy) in *. set (B := beta x2 y hx2 hy) in *.
    set (C := Rpower A lam * Rpower B (1 - lam)).
    set (z := lam * x1 + (1 - lam) * x2) in *.
    set (a := lam * / A). set (b := (1 - lam) * / B).
    pose proof (Rinv_pos 2 Rlt_0_2) as h2.
    pose proof (improper_left_scal C _ 0 (/ 2) _
                  (improper_left_plus _ _ 0 (/ 2) _ _
                     (improper_left_scal a _ 0 (/ 2) _ (beta_head x1 y hx1).2)
                     (improper_left_scal b _ 0 (/ 2) _ (beta_head x2 y hx2).2))) as gl.
    pose proof (improper_left_scal C _ 0 (/ 2) _
                  (improper_left_plus _ _ 0 (/ 2) _ _
                     (improper_left_scal a _ 0 (/ 2) _ (beta_head y x1 hy).2)
                     (improper_left_scal b _ 0 (/ 2) _ (beta_head y x2 hy).2))) as gr.
    assert (pl : forall t, beta_integrand z y t
                           ≤ C * (a * beta_integrand x1 y t + b * beta_integrand x2 y t))
      by (intro t; rewrite !beta_integrand_exp_l;
          exact (exp_affine_convex _ _ x1 x2 lam A B h0 h1 hA hB)).
    assert (pr : forall t, beta_integrand y z t
                           ≤ C * (a * beta_integrand y x1 t + b * beta_integrand y x2 t))
      by (intro t; rewrite !beta_integrand_exp_r;
          exact (exp_affine_convex _ _ x1 x2 lam A B h0 h1 hA hB)).
    pose proof (improper_left_le _ _ 0 (/ 2) _ _ h2
                  (fun t _ _ => pl t)
                  (beta_head z y hz).2 gl) as il.
    pose proof (improper_left_le _ _ 0 (/ 2) _ _ h2
                  (fun t _ _ => pr t)
                  (beta_head y z hy).2 gr) as ir.
    assert (e : C * (a * (beta_head x1 y hx1).1 + b * (beta_head x2 y hx2).1)
                + C * (a * (beta_head y x1 hy).1 + b * (beta_head y x2 hy).1) = C * (a * A + b * B))
      by (unfold A, B, beta; cring_paths).
    assert (e' : C * (a * A + b * B) = C).
    { unfold a, b. cfield_paths. split; apply Rlt_neq; assumption. }
    unfold beta at 1. rewrite <- e', <- e. clearbody A B C a b z. clear e e'.
    linarith.
  Qed.

  (** * 3. The ratio [B (x, y) Γ (x + y) / Γ y] *)

  (** Made total by [1] at [x ≤ 0], as [gamma_ext] is. *)
  Definition beta_gamma_ratio `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) (hy : 0 < y) (x : R) : R
    := match Rle_lt_dec x 0 with
       | inl _ => 1
       | inr hx => beta x y hx hy * gamma_ext (x + y) / gamma y hy
       end.

  Lemma beta_gamma_ratio_eq `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) (hy : 0 < y) (x : R) (hx : 0 < x)
    : beta_gamma_ratio y hy x = beta x y hx hy * gamma_ext (x + y) / gamma y hy.
  Proof.
    unfold beta_gamma_ratio. destruct (Rle_lt_dec x 0) as [l | h].
    - exact (Empty_rec (Rlt_not_le _ _ hx l)).
    - exact (ap (fun p => beta x y p hy * gamma_ext (x + y) / gamma y hy) (path_ishprop h hx)).
  Qed.

  Example beta_gamma_ratio_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) (hy : 0 < y) : beta_gamma_ratio y hy 0 = 1.
  Proof.
    unfold beta_gamma_ratio. destruct (Rle_lt_dec 0 0) as [l | h].
    - reflexivity.
    - exact (Empty_rec (Rlt_irrefl 0 h)).
  Qed.

  Lemma beta_gamma_ratio_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) (hy : 0 < y) (x : R) (hx : 0 < x)
    : 0 < beta_gamma_ratio y hy x.
  Proof.
    assert (hxy : 0 < x + y) by linarith.
    rewrite (beta_gamma_ratio_eq y hy x hx).
    exact (Rdiv_pos _ _ (Rmult_lt_0_compat _ _ (beta_pos x y hx hy) (gamma_ext_pos _ hxy))
             (gamma_pos y hy)).
  Qed.

  Lemma beta_gamma_ratio_succ `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) (hy : 0 < y) (x : R) (hx : 0 < x)
    : beta_gamma_ratio y hy (x + 1) = x * beta_gamma_ratio y hy x.
  Proof.
    assert (hx1 : 0 < x + 1) by linarith.
    rewrite (beta_gamma_ratio_eq y hy _ hx1), (beta_gamma_ratio_eq y hy x hx).
    rewrite (beta_succ x y hx hy hx1).
    assert (e : x + 1 + y = (x + y) + 1) by cring_paths.
    rewrite e.
    rewrite (gamma_ext_succ (x + y) ltac:(linarith)).
    cfield_paths. split; apply Rlt_neq; [linarith | exact (gamma_pos y hy)].
  Qed.

  Lemma beta_gamma_ratio_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) (hy : 0 < y) : beta_gamma_ratio y hy 1 = 1.
  Proof.
    rewrite (beta_gamma_ratio_eq y hy 1 Rlt_0_1), (beta_one y Rlt_0_1 hy).
    assert (e : 1 + y = y + 1) by cring_paths.
    rewrite e.
    rewrite (gamma_ext_succ y hy), (gamma_ext_eq y hy).
    cfield_paths. split; apply Rlt_neq; [exact hy | exact (gamma_pos y hy)].
  Qed.

  Lemma beta_gamma_ratio_log_convex `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) (hy : 0 < y) (x1 x2 lam : R) (hx1 : 0 < x1)
    (hx2 : 0 < x2) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    : beta_gamma_ratio y hy (lam * x1 + (1 - lam) * x2)
      ≤ Rpower (beta_gamma_ratio y hy x1) lam * Rpower (beta_gamma_ratio y hy x2) (1 - lam).
  Proof.
    assert (hz : 0 < lam * x1 + (1 - lam) * x2) by exact (convex_pos x1 x2 lam hx1 hx2 h0 h1).
    assert (hy1 : 0 < x1 + y) by linarith. assert (hy2 : 0 < x2 + y) by linarith.
    assert (hzy : 0 < lam * x1 + (1 - lam) * x2 + y) by linarith.
    pose proof (gamma_ext_log_convex _ _ lam hy1 hy2 h0 h1) as gc.
    assert (ez : lam * (x1 + y) + (1 - lam) * (x2 + y) = lam * x1 + (1 - lam) * x2 + y)
      by cring_paths.
    rewrite ez in gc.
    pose proof (beta_log_convex x1 x2 lam y hx1 hx2 hy h0 h1 hz) as bc.
    rewrite (beta_gamma_ratio_eq y hy _ hz), (beta_gamma_ratio_eq y hy x1 hx1),
      (beta_gamma_ratio_eq y hy x2 hx2).
    pose proof (Rinv_pos _ (gamma_pos y hy)) as hG.
    pose proof (gamma_ext_pos _ hy1) as hG1. pose proof (gamma_ext_pos _ hy2) as hG2.
    pose proof (gamma_ext_pos _ hzy) as hGz.
    pose proof (beta_pos x1 y hx1 hy) as hB1. pose proof (beta_pos x2 y hx2 hy) as hB2.
    set (G := / gamma y hy) in *. set (G1 := gamma_ext (x1 + y)) in *.
    set (G2 := gamma_ext (x2 + y)) in *. set (B1 := beta x1 y hx1 hy) in *.
    set (B2 := beta x2 y hx2 hy) in *.
    rewrite (Rpower_mult_base _ _ lam (Rmult_lt_0_compat _ _ hB1 hG1) hG).
    rewrite (Rpower_mult_base _ _ (1 - lam) (Rmult_lt_0_compat _ _ hB2 hG2) hG).
    rewrite (Rpower_mult_base _ _ _ hB1 hG1), (Rpower_mult_base _ _ _ hB2 hG2).
    assert (eg : Rpower G lam * Rpower G (1 - lam) = G).
    { rewrite <- Rpower_plus. assert (e1 : lam + (1 - lam) = 1) by cring_paths.
      rewrite e1. exact (Rpower_1 _ hG). }
    assert (er : Rpower B1 lam * Rpower G1 lam * Rpower G lam
                 * (Rpower B2 (1 - lam) * Rpower G2 (1 - lam) * Rpower G (1 - lam))
                 = Rpower B1 lam * Rpower B2 (1 - lam) * (Rpower G1 lam * Rpower G2 (1 - lam))
                   * (Rpower G lam * Rpower G (1 - lam))) by cring_paths.
    rewrite er, eg.
    refine (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hG) _).
    refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hGz) bc) _).
    refine (Rmult_le_compat_l _ _ _ _ gc).
    exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (Rpower_pos _ _) (Rpower_pos _ _))).
  Qed.

  (** * 4. The formula *)

  Theorem beta_gamma `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) (hx : 0 < x) (hy : 0 < y) (hxy : 0 < x + y)
    : beta x y hx hy = gamma x hx * gamma y hy / gamma (x + y) hxy.
  Proof.
    pose proof (bohr_mollerup (beta_gamma_ratio y hy) (beta_gamma_ratio_pos y hy)
                  (fun x1 x2 lam hx1 hx2 h0 h1 => beta_gamma_ratio_log_convex y hy x1 x2 lam
                                                    hx1 hx2 h0 h1)
                  (beta_gamma_ratio_succ y hy) (beta_gamma_ratio_one y hy) x hx) as e.
    rewrite (beta_gamma_ratio_eq y hy x hx), (gamma_ext_eq _ hxy) in e.
    rewrite <- e.
    cfield_paths. split; apply Rlt_neq; [exact (gamma_pos y hy) | exact (gamma_pos _ hxy)].
  Qed.

  (** [B (1/2, 1/2) = Γ (1/2)² / Γ 1 = π]. *)
  Corollary beta_half_half `{lem : ExcludedMiddle} `{ua : Univalence}
    (h : 0 < / 2) : beta (/ 2) (/ 2) h h = pi.
  Proof.
    assert (h1 : 0 < / 2 + / 2) by linarith.
    rewrite (beta_gamma _ _ h h h1), (gamma_half h).
    assert (e : / 2 + / 2 = (1 : R)) by (pose proof one_minus_half; linarith).
    rewrite <- (gamma_ext_eq _ h1), e, gamma_ext_one, (sqrt_sqrt pi (Rlt_le_incl _ _ pi_pos)).
    cfield_paths.
  Qed.

End BetaGamma.
