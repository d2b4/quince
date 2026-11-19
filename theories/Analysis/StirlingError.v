(** Stirling's formula with its error, under [ExcludedMiddle] and
    [Funext]: for real [s > 0] there is [0 < θ < 1] with
    [Γ (s + 1) = sˢ e⁻ˢ √(2πs) e^(θ/(12s))].

    The proof is the textbook one. Let
    [μ s = ln Γ (s + 1) - (s + 1/2) ln s + s]. By [Γ (s + 2) = (s + 1) Γ (s + 1)],
    [μ s - μ (s + 1) = g s] with [g s = (s + 1/2) ln (1 + 1/s) - 1], and
    [LnRatioBounds] gives [0 < g s < 1/(12 s) - 1/(12 (s + 1))]. Summing the steps,
    [g s ≤ μ s - μ (s + n) ≤ g s + 1/(12 (s + 1)) - 1/(12 (s + n))]. At the
    integers [μ] is [StirlingSequence]'s [stirling_log], which tends to
    [ln √(2π)] by Stirling's formula ([Stirling]); and
    [μ (s + n) - μ n] tends to [0] by Gauss's formula ([GaussFormula])
    and [n ln (1 + s/n) → s]. So [g s ≤ μ s - ln √(2π) ≤ g s + 1/(12 (s + 1))
    < 1/(12 s)], and [θ = 12 s (μ s - ln √(2π))].

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book site's
    PDF), p. 747, rendered 2026-11-13: "the following quantitative
    relation [604, p. 253] often proves useful,
    [Γ (s + 1) = sˢ e⁻ˢ (2πs)^(1/2) e^(θ/(12s))], where
    [0 < θ ≡ θ (s) < 1], an equality that holds now for all [s ≥ 1]".
    It is proved here for every real [s > 0], which contains the cited
    [s ≥ 1].

    Contents:
    1. The function μ and its step
    2. The limit along s + n
    3. The theorem

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Exp Ln Rpower Sqrt Continuity LnDerivative Sequences LimitAlgebra LimitOrder GammaReal BohrMollerup RisingProduct GammaChordBounds
  GaussFormula StirlingSequence Stirling LnBounds LnRatioBounds Pi.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** * 1. The function μ and its step *)

Section StirlingError.

(** [μ s = ln Γ (s + 1) - (s + 1/2) ln s + s]. *)
Definition stirling_mu `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : R) : R := ln (gamma_ext (s + 1)) - (s + / 2) * ln s + s.

Example stirling_mu_one `{lem : ExcludedMiddle} `{ua : Univalence} : stirling_mu 1 = 1.
Proof.
  unfold stirling_mu. rewrite gamma_ext_two, ln_1. cring_paths.
Qed.

Lemma stirling_mu_step `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (hx : 0 < x) : stirling_mu x - stirling_mu (x + 1) = stirling_step x.
Proof.
  assert (hx1 : 0 < x + 1) by linarith.
  pose proof (gamma_ext_pos (x + 1) hx1) as hg.
  unfold stirling_mu, stirling_step.
  rewrite (gamma_ext_succ (x + 1) hx1), (ln_mult _ _ hx1 hg).
  assert (e : 1 + / x = (x + 1) * / x) by (cfield_paths; exact (Rlt_neq _ hx)).
  rewrite e, (ln_div _ _ hx1 hx). cring_paths.
Qed.

Lemma stirling_mu_nat `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : stirling_mu (INR (S n)) = stirling_log n.
Proof.
  unfold stirling_mu, stirling_log. rewrite (gamma_ext_nat_succ (S n)). reflexivity.
Qed.

(** [g s ≤ μ s - μ (s + n + 1) ≤ g s + 1/(12 (s + 1)) - 1/(12 (s + n + 1))]. *)
Lemma stirling_mu_partial `{lem : ExcludedMiddle} `{ua : Univalence} (s : R) (hs : 0 < s) (n : nat)
  : (stirling_step s ≤ stirling_mu s - stirling_mu (s + INR (S n)))
    * (stirling_mu s - stirling_mu (s + INR (S n))
       ≤ stirling_step s + / (12 * (s + 1)) - / (12 * (s + INR (S n)))).
Proof.
  induction n as [| n IH].
  - assert (e : s + INR 1 = s + 1) by (cbn; cring_paths).
    rewrite e, (stirling_mu_step s hs). split; [exact (Rle_refl _) | linarith].
  - pose proof (INR_S_pos n) as hn.
    set (x := s + INR (S n)) in *.
    assert (hx : 0 < x) by (unfold x; linarith).
    assert (e : s + INR (S (S n)) = x + 1) by (unfold x; cbn; cring_paths).
    rewrite e.
    pose proof (stirling_mu_step x hx) as k. destruct (stirling_step_bounds x hx) as [g0 g1].
    destruct IH as [i0 i1].
    split; linarith.
Qed.

(** * 2. The limit along s + n *)

Lemma stirling_log_limit `{lem : ExcludedMiddle} `{ua : Univalence}
    : Un_cv stirling_log (ln (sqrt (2 * pi))).
Proof.
  pose proof (sqrt_lt_pos _ (Rmult_lt_0_compat _ _ Rlt_0_2 pi_pos)) as hq.
  refine (Un_cv_ext _ _ _ (fun n => _)
            (continuity_seq ln _ _ (continuity_ln _ hq) stirling_formula)).
  cbn beta. rewrite stirling_ratio_exp. exact (ln_exp _).
Qed.

(** [(s + n + 1/2) ln (1 + s/n) - s → 0], as [0 ≤] it [≤ s (s + 1/2) / n]. *)
Lemma stirling_ln_ratio_cv `{lem : ExcludedMiddle} `{ua : Univalence} (s : R) (hs : 0 < s)
  : Un_cv (fun n => (s + INR (S n) + / 2) * (ln (s + INR (S n)) - ln (INR (S n))) - s) 0.
Proof.
  pose proof (CV_scal (s * (s + / 2)) _ _ Un_cv_inv_INR) as hw.
  assert (e0 : s * (s + / 2) * 0 = 0) by cring_paths. rewrite e0 in hw.
  refine (Un_cv_squeeze (fun _ => 0) _ _ 0 (Un_cv_const 0) hw (fun n => _) (fun n => _)); cbn beta.
  all: pose proof (INR_S_pos n) as hN; set (N := INR (S n)) in *.
  all: assert (hsN : 0 < s + N) by linarith.
  all: assert (hu : 0 < s * / N) by exact (Rmult_lt_0_compat _ _ hs (Rinv_pos _ hN)).
  all: assert (e : ln (s + N) - ln N = ln (1 + s * / N)).
  all: try (rewrite <- (ln_div _ _ hsN hN); apply ap; cfield_paths; exact (Rlt_neq _ hN)).
  all: rewrite e.
  all: assert (hc : 0 < s + N + / 2) by (pose proof (Rinv_pos _ Rlt_0_2); linarith).
  - (* [ln (1 + u) ≥ 2u / (2 + u)] with [u = s / N]. *)
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hc)
                  (ln_one_plus_lower _ (Rlt_le_incl _ _ hu))) as k.
    assert (h2N : 0 < 2 * N + s) by linarith.
    assert (e1 : (s + N + / 2) * (2 * (s / N) / (2 + s / N)) - s = s * (s + 1) / (2 * N + s)).
    { cfield_paths. repeat split; apply Rlt_neq.
      all: first [exact hN | exact h2N | exact Rlt_0_2 | (pose proof Rlt_0_2; linarith)]. }
    assert (hs1 : 0 < s + 1) by linarith.
    pose proof (Rdiv_pos _ _ (Rmult_lt_0_compat _ _ hs hs1) h2N).
    linarith.
  - (* [ln (1 + u) ≤ u]. *)
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hc)
                  (ln_le_sub1 (1 + s / N) ltac:(linarith))) as k.
    assert (e1 : (s + N + / 2) * (1 + s / N - 1) - s = s * (s + / 2) / N).
    { cfield_paths. exact (Rlt_neq _ Rlt_0_2, Rlt_neq _ hN). }
    linarith.
Qed.

(** [ln Γ (s + n + 1) - ln Γ (n + 1) - s ln n → 0], by Gauss's formula. *)
Lemma stirling_gauss_cv `{lem : ExcludedMiddle} `{ua : Univalence}
    `{H : Funext} (s : R) (hs : 0 < s)
  : Un_cv (fun n => ln (gamma_ext (s + INR (S n) + 1)) - ln (gamma_ext (INR (S n) + 1))
                    - s * ln (INR (S n))) 0.
Proof.
  pose proof (gamma_ext_pos s hs) as hG.
  pose proof (Un_cv_shift_S _ _ (gauss_formula s hs)) as hc.
  rewrite <- (gamma_ext_eq s hs) in hc.
  pose proof (CV_minus _ _ _ _ (Un_cv_const (ln (gamma_ext s)))
                (continuity_seq ln _ _ (continuity_ln _ hG) hc)) as hm.
  assert (e0 : ln (gamma_ext s) - ln (gamma_ext s) = 0) by cring_paths. rewrite e0 in hm.
  refine (Un_cv_ext _ _ _ (fun n => _) hm). cbn beta.
  pose proof (INR_S_pos n) as hN.
  pose proof (rising_pos s hs (S (S n))) as hr.
  pose proof (gamma_ext_pos (INR (S n) + 1) ltac:(linarith)) as hf.
  (* [Γ (s + n + 1) = rising s (n + 1) Γ s]. *)
  pose proof (gamma_ext_rising s hs (S (S n))) as er.
  assert (ea : s + INR (S (S n)) = s + INR (S n) + 1) by (cbn; cring_paths).
  rewrite ea in er.
  pose proof (ap ln er) as el. rewrite (ln_mult _ _ hr hG) in el.
  unfold gauss_seq. rewrite <- (gamma_ext_nat_succ (S n)).
  rewrite (ln_div _ _ (Rmult_lt_0_compat _ _ (Rpower_pos _ _) hf) hr),
    (ln_mult _ _ (Rpower_pos _ _) hf), ln_Rpower.
  rewrite el. cring_paths.
Qed.

Lemma stirling_mu_gap_cv `{lem : ExcludedMiddle} `{ua : Univalence}
    `{H : Funext} (s : R) (hs : 0 < s)
  : Un_cv (fun n => stirling_mu (s + INR (S n)) - stirling_mu (INR (S n))) 0.
Proof.
  pose proof (CV_minus _ _ _ _ (stirling_gauss_cv s hs) (stirling_ln_ratio_cv s hs)) as k.
  assert (e0 : 0 - 0 = (0 : R)) by cring_paths. rewrite e0 in k.
  refine (Un_cv_ext _ _ _ (fun n => _) k). cbn beta.
  unfold stirling_mu. cring_paths.
Qed.

Lemma stirling_mu_cv `{lem : ExcludedMiddle} `{ua : Univalence} `{H : Funext} (s : R) (hs : 0 < s)
  : Un_cv (fun n => stirling_mu (s + INR (S n))) (ln (sqrt (2 * pi))).
Proof.
  pose proof (CV_plus _ _ _ _ (stirling_mu_gap_cv s hs)
                (Un_cv_ext _ _ _ (fun n => (stirling_mu_nat n)^) stirling_log_limit)) as k.
  assert (e0 : 0 + ln (sqrt (2 * pi)) = ln (sqrt (2 * pi))) by cring_paths. rewrite e0 in k.
  refine (Un_cv_ext _ _ _ (fun n => _) k). cbn beta. cring_paths.
Qed.

(** * 3. The theorem *)

(** [0 < μ s - ln √(2π) < 1/(12 s)]. *)
Theorem stirling_mu_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
    `{H : Funext} (s : R) (hs : 0 < s)
  : (0 < stirling_mu s - ln (sqrt (2 * pi))) * (stirling_mu s - ln (sqrt (2 * pi)) < / (12 * s)).
Proof.
  pose proof (CV_minus _ _ _ _ (Un_cv_const (stirling_mu s)) (stirling_mu_cv s hs)) as k.
  destruct (stirling_step_bounds s hs) as [g0 g1].
  pose proof (Un_cv_ge_const _ _ (stirling_step s) k (fun n => fst (stirling_mu_partial s hs n)))
    as lo.
  assert (hb : forall n : nat,
             stirling_mu s - stirling_mu (s + INR (S n)) ≤ stirling_step s + / (12 * (s + 1))).
  { intro n. pose proof (snd (stirling_mu_partial s hs n)) as u.
    pose proof (INR_S_pos n) as hN.
    assert (h12 : 0 < 12 * (s + INR (S n))) by (refine (Rmult_lt_0_compat _ _ _ _); linarith).
    pose proof (Rinv_pos _ h12). linarith. }
  pose proof (Un_cv_le_const _ _ _ k hb) as up.
  split; linarith.
Qed.

(** Stirling's formula with its error: [Γ (s + 1) = sˢ e⁻ˢ √(2πs) e^(θ/(12s))]
    for some [0 < θ < 1]. *)
Theorem stirling_error `{lem : ExcludedMiddle} `{ua : Univalence}
    `{H : Funext} (s : R) (hs : 0 < s) (hs1 : 0 < s + 1)
  : {θ : R & prod (prod (0 < θ) (θ < 1))
               (gamma (s + 1) hs1
                = Rpower s s * exp (- s) * sqrt (2 * pi * s) * exp (θ / (12 * s)))}.
Proof.
  destruct (stirling_mu_bounds s hs) as [b0 b1].
  set (d := stirling_mu s - ln (sqrt (2 * pi))) in *.
  assert (h12 : 0 < 12 * s) by (refine (Rmult_lt_0_compat _ _ _ hs); linarith).
  assert (hn : 12 * s <> 0) by (intro e; rewrite e in h12; exact (Rlt_irrefl _ h12)).
  refine (12 * s * d; ((Rmult_lt_0_compat _ _ h12 b0, _), _)).
  - pose proof (Rmult_lt_compat_l _ _ _ h12 b1) as k.
    rewrite (Rinv_l _ hn) in k. exact k.
  - assert (e : 12 * s * d / (12 * s) = d).
    { transitivity (12 * s / (12 * s) * d); [cring_paths |]. rewrite (Rinv_l _ hn). cring_paths. }
    rewrite e, <- (gamma_ext_eq (s + 1) hs1).
    (* Both sides are positive; compare their logarithms. *)
    pose proof (gamma_ext_pos (s + 1) hs1) as hg.
    pose proof (Rmult_lt_0_compat _ _ Rlt_0_2 pi_pos) as h2p.
    pose proof (Rmult_lt_0_compat _ _ h2p hs) as h2ps.
    pose proof (sqrt_lt_pos _ h2ps) as hq.
    pose proof (Rmult_lt_0_compat _ _ (Rpower_pos s s) (exp_pos (- s))) as k1.
    pose proof (Rmult_lt_0_compat _ _ k1 hq) as k2.
    refine (ln_inv _ _ hg (Rmult_lt_0_compat _ _ k2 (exp_pos _)) _).
    rewrite (ln_mult _ _ k2 (exp_pos _)), (ln_mult _ _ k1 hq),
      (ln_mult _ _ (Rpower_pos s s) (exp_pos _)).
    rewrite ln_Rpower, !ln_exp, (ln_sqrt _ h2ps), (ln_mult _ _ h2p hs).
    unfold d, stirling_mu. rewrite (ln_sqrt _ h2p). cfield_paths.
    exact (Rlt_neq _ Rlt_0_2).
Qed.

End StirlingError.
