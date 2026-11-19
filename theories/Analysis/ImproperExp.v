(** The improper integral of [exp (- λ x)] over [[0, ∞)] is [/ λ] for
    [λ > 0]. The function [- / λ * exp (- λ x)] has derivative
    [exp (- λ x)], so under [ExcludedMiddle] the integral over
    [[0, b]] is [/ λ * (1 - exp (- λ b))] by the fundamental theorem;
    and [exp (- λ b) = / exp (λ b)] falls below any positive bound once
    [λ b] passes its reciprocal, since [exp (λ b) ≥ 1 + λ b].

    Original; nothing is copied.

    Contents:
    1. The derivative and the integral over [[0, b]]
    2. The tail
    3. The improper integral

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist Archimedean.
From Quince.Analysis Require Import Exp ExpDerivative Continuity Derivatives ExtremeValue.
From Quince.Analysis Require Import Integral IntegralContinuous FTC Improper.
Local Open Scope hierarchy_scope.

(** * 1. The derivative and the integral over [[0, b]] *)

Definition exp_decay `{lem : ExcludedMiddle} `{ua : Univalence}
  (lam : R) (x : R) : R := exp (- (lam * x)).

Lemma derivable_pt_lim_exp_decay `{lem : ExcludedMiddle} `{ua : Univalence} (lam x : R)
  : derivable_pt_lim (exp_decay lam) x (exp_decay lam x * - (lam * 1)).
Proof.
  exact (derivable_pt_lim_exp_comp _ x _ (derivable_pt_lim_opp _ x _
           (derivable_pt_lim_scal lam _ x 1 (derivable_pt_lim_id x)))).
Qed.

Lemma derivable_pt_lim_exp_decay_primitive `{lem : ExcludedMiddle} `{ua : Univalence}
  (lam x : R) (hl : 0 < lam)
  : derivable_pt_lim (fun y => - / lam * exp_decay lam y) x (exp_decay lam x).
Proof.
  refine (transport (derivable_pt_lim _ x) _
            (derivable_pt_lim_scal (- / lam) _ x _ (derivable_pt_lim_exp_decay lam x))).
  cfield_lra.
Qed.

Example exp_decay_0 `{lem : ExcludedMiddle} `{ua : Univalence} (lam : R) : exp_decay lam 0 = 1.
Proof. unfold exp_decay. refine (ap exp _ @ exp_0). cring_paths. Qed.

Section ExpDecay.

  Lemma exp_decay_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
    (lam a b : R) (ab : a ≤ b) : Riemann_integrable (exp_decay lam) a b.
  Proof.
    exact (continuity_implies_RiemannInt _ a b ab
             (fun x _ _ => derivable_continuous_pt _ x _ (derivable_pt_lim_exp_decay lam x))).
  Qed.

  Lemma RiemannInt_exp_decay `{lem : ExcludedMiddle} `{ua : Univalence}
    (lam b : R) (hl : 0 < lam) (pr : Riemann_integrable (exp_decay lam) 0 b)
    : RiemannInt (exp_decay lam) 0 b pr = / lam * (1 - exp_decay lam b).
  Proof.
    rewrite (FTC_Riemann _ _ 0 b pr (fun x _ _ => derivable_pt_lim_exp_decay_primitive lam x hl)).
    rewrite exp_decay_0. cring_paths.
  Qed.

  (** * 2. The tail *)

  Lemma exp_decay_small `{lem : ExcludedMiddle} `{ua : Univalence}
    (lam d b : R) (hl : 0 < lam) (hd : 0 < d)
    : / d / lam ≤ b -> exp_decay lam b < d.
  Proof.
    intro hb. pose proof Rlt_0_1 as h01.
    pose proof (Rinv_pos d hd) as hid.
    assert (h1 : / d ≤ lam * b).
    { refine (Rle_rewrite_l (x := lam * (/ d / lam)) _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hl) hb)).
      cfield_lra. }
    assert (h2 : / d < exp (lam * b)).
    { refine (Rle_lt_trans _ _ _ h1 (Rlt_le_trans _ _ _ _ (exp_ineq1_le (lam * b)))).
      refine (Rlt_rewrite_r (Rplus_comm _ _) (Rlt_plus_pos _ _ Rlt_0_1)). }
    unfold exp_decay. rewrite exp_Ropp.
    refine (Rlt_rewrite_r _ (Rinv_lt_contravar _ _ hid h2)). cfield_lra.
  Qed.

  (** * 3. The improper integral *)

  Theorem improper_exp_decay `{lem : ExcludedMiddle} `{ua : Univalence} (lam : R) (hl : 0 < lam)
    : is_improper_from (exp_decay lam) 0 (/ lam).
  Proof.
    refine (exp_decay_integrable lam 0, fun eps he => _).
    pose proof (Rmult_lt_0_compat _ _ he hl) as hd.
    pose proof (Rinv_pos _ hl) as hil.
    apply tr. exists (/ (eps * lam) / lam). intros b pr hb.
    rewrite (RiemannInt_exp_decay lam b hl pr).
    pose proof (exp_pos (- (lam * b))) as hpos.
    assert (p : Rdist (/ lam * (1 - exp_decay lam b)) (/ lam) = / lam * exp_decay lam b).
    { unfold Rdist.
      refine (ap Rabs (_ : _ = - (/ lam * exp_decay lam b)) @ Rabs_Ropp _ @ Rabs_pos_eq _ _).
      - cring_paths.
      - exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hil hpos)). }
    rewrite p.
    refine (Rlt_rewrite_r (x := / lam * exp_decay lam b) (y := / lam * (eps * lam)) _ _); [cfield_lra |].
    exact (Rmult_lt_compat_l _ _ _ hil (exp_decay_small lam _ b hl hd hb)).
  Qed.

End ExpDecay.
