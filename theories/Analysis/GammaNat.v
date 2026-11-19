(** The Gamma function at the integers: under [ExcludedMiddle], the
    improper integral of [tⁿ e⁻ᵗ] over [[0, ∞)] is [n!]
    ([gamma_nat]), that is [Γ (n + 1) = n!] for Euler's
    [Γ s = ∫₀^∞ e⁻ᵗ tˢ⁻¹ dt]. Integrating by parts on [[0, b]], with
    [tⁿ⁺¹] differentiated and [- e⁻ᵗ] the primitive of [e⁻ᵗ],
    [∫₀ᵇ tⁿ⁺¹ e⁻ᵗ = - bⁿ⁺¹ e⁻ᵇ + (n + 1) ∫₀ᵇ tⁿ e⁻ᵗ]
    ([RiemannInt_gamma_S]); the first term vanishes at infinity by
    ExpPolyDecay, so [Γ (n + 2) = (n + 1) Γ (n + 1)]
    ([improper_gamma_S]), and [Γ 1 = 1] is ImproperExp's integral of
    [e⁻ᵗ].

    Original; the statement is the remark of Flajolet and Sedgewick,
    Analytic Combinatorics (Cambridge, 2009; the book site's PDF dated
    2008/10/3), appendix B.3, p. 744, after equations (10) and (11),
    that [Γ (n + 1) = n!]. Of (10) only the integrals at the integers
    are here, and of (11) only the case [s = n + 1] for natural [n];
    GammaReal and GammaRecurrence have the real cases.

    Contents:
    1. The integrand
    2. One step by parts
    3. The integral at the integers

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Dist Pow.
From Quince.Analysis Require Import Exp ExpDerivative Continuity Derivatives ChainRule Sequences
  Integral IntegralLinear IntegralContinuous IntegrationRules ExtremeValue Improper ImproperExp
  ExpPolyDecay TaylorPoly.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The integrand *)

(** [tⁿ e⁻ᵗ], the integrand of [Γ (n + 1)]. *)
Definition gamma_integrand `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) (t : R) : R := pow t n * exp_decay 1 t.

Example gamma_integrand_S `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (t : R)
  : gamma_integrand (S n) t = t * pow t n * exp_decay 1 t := idpath.

Lemma continuity_pt_pow `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) (x : R) : continuity_pt (fun y => pow y n) x.
Proof.
  destruct n as [| n].
  - exact (continuity_pt_const 1 x).
  - exact (derivable_continuous_pt _ x _ (derivable_pt_lim_pow x n)).
Qed.

Lemma continuity_gamma_integrand `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) (x : R) : continuity_pt (gamma_integrand n) x.
Proof.
  exact (continuity_pt_mult _ _ x (continuity_pt_pow n x)
           (derivable_continuous_pt _ x _ (derivable_pt_lim_exp_decay 1 x))).
Qed.

Lemma gamma_integrand_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) (t : R) (ht : 0 ≤ t) : 0 ≤ gamma_integrand n t.
Proof. exact (Rmult_le_pos _ _ (pow_le t n ht) (Rlt_le_incl _ _ (exp_pos _))). Qed.

(** [- e⁻ᵗ] is a primitive of [e⁻ᵗ]. *)
Lemma derivable_pt_lim_neg_exp_decay `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
  : derivable_pt_lim (fun y => - exp_decay 1 y) x (exp_decay 1 x).
Proof.
  refine (transport (derivable_pt_lim _ x) _
            (derivable_pt_lim_opp _ x _ (derivable_pt_lim_exp_decay 1 x))).
  cring_paths.
Qed.

Section Gamma.

  Lemma gamma_integrable `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (a b : R) (ab : a ≤ b)
    : Riemann_integrable (gamma_integrand n) a b.
  Proof.
    exact (continuity_implies_RiemannInt _ a b ab
             (fun x _ _ => continuity_gamma_integrand n x)).
  Qed.

  (** * 2. One step by parts *)

  Lemma RiemannInt_gamma_S `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (b : R) (hb : 0 ≤ b)
    (pr : Riemann_integrable (gamma_integrand (S n)) 0 b)
    (pr' : Riemann_integrable (gamma_integrand n) 0 b)
    : RiemannInt (gamma_integrand (S n)) 0 b pr
      = - gamma_integrand (S n) b + INR (S n) * RiemannInt (gamma_integrand n) 0 b pr'.
  Proof.
    destruct (RiemannInt_by_parts_continuous (fun t => pow t (S n))
                (fun t => INR (S n) * pow t n) (fun t => - exp_decay 1 t) (exp_decay 1) 0 b hb
                (fun t _ _ => derivable_pt_lim_pow t n)
                (fun t _ _ => derivable_pt_lim_neg_exp_decay t)
                (fun t _ _ => continuity_pt_mult _ _ t (continuity_pt_const _ t)
                                (continuity_pt_pow n t))
                (fun t _ _ => derivable_continuous_pt _ t _ (derivable_pt_lim_exp_decay 1 t)))
      as [p1 [p2 e]].
    pose proof (Riemann_integrable_scal (- INR (S n)) _ 0 b pr') as q.
    assert (et : forall t, INR (S n) * pow t n * - exp_decay 1 t
                           = - INR (S n) * gamma_integrand n t).
    { intro t. unfold gamma_integrand. cring_paths. }
    refine (RiemannInt_P_indep _ _ _ pr p1 @ e @ _).
    rewrite (RiemannInt_ext _ _ 0 b p2 q et).
    rewrite (RiemannInt_scal _ _ 0 b pr' q), (pow_S 0 n). unfold gamma_integrand. cring_paths.
  Qed.

  (** * 3. The integral at the integers *)

  (** The tail estimate of the step: [g] small and [I] near [l] put [- g + c I] near
      [c l]. *)
  Lemma Rdist_gamma_step `{lem : ExcludedMiddle} `{ua : Univalence}
    (g c I l e : R) (hg0 : 0 ≤ g) (hg : g < e / 2) (hc : 0 < c)
    (hI : Rdist I l < e / 2 / c)
    : Rdist (- g + c * I) (c * l) < e.
  Proof.
    destruct (Rdist_lt_bounds _ _ _ hI) as [lo hi].
    pose proof (Rmult_lt_compat_l _ _ _ hc lo) as lo'.
    pose proof (Rmult_lt_compat_l _ _ _ hc hi) as hi'.
    assert (x1 : c * (l - e / 2 / c) = c * l - e / 2).
    { cfield_paths. split; [exact (Rlt_neq _ Rlt_0_2) | exact (Rlt_neq _ hc)]. }
    assert (x2 : c * (l + e / 2 / c) = c * l + e / 2).
    { cfield_paths. split; [exact (Rlt_neq _ Rlt_0_2) | exact (Rlt_neq _ hc)]. }
    rewrite x1 in lo'. rewrite x2 in hi'.
    apply Rdist_lt_of_bounds; clear -lo' hi' hg hg0; linarith.
  Qed.

  Lemma improper_gamma_S `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (l : R) (h : is_improper_from (gamma_integrand n) 0 l)
    : is_improper_from (gamma_integrand (S n)) 0 (INR (S n) * l).
  Proof.
    refine (gamma_integrable (S n) 0, fun eps he => _).
    pose proof (INR_S_pos n) as hc.
    refine (Trunc_functor (-1) (fun t => _) (snd h _ (Rdiv_pos _ _ (Rhalf_pos _ he) hc))).
    destruct t as [B1 t].
    destruct (poly_exp_decay 1 Rlt_0_1 (S n) (eps / 2) (Rhalf_pos _ he)) as [B2 [_ t2]].
    refine (past 0 B1 B2; fun b pr hb => _).
    pose proof (Rle_trans _ _ _ (past_a 0 B1 B2) hb) as hb0.
    rewrite (RiemannInt_gamma_S n b hb0 pr (gamma_integrable n 0 b hb0)).
    exact (Rdist_gamma_step _ _ _ _ _ (gamma_integrand_nonneg (S n) b hb0)
             (t2 b (Rle_trans _ _ _ (past_2 0 B1 B2) hb)) hc
             (t b _ (Rle_trans _ _ _ (past_1 0 B1 B2) hb))).
  Qed.

  (** [Γ (n + 1) = n!]. *)
  Theorem gamma_nat `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : is_improper_from (gamma_integrand n) 0 (Rfact n).
  Proof.
    induction n as [| n IH].
    - refine (transport (is_improper_from _ 0) _
                (improper_from_scal 1 _ 0 _ (improper_exp_decay 1 Rlt_0_1))).
      rewrite Rfact_O. cfield_paths.
    - rewrite Rfact_S. exact (improper_gamma_S n _ IH).
  Qed.

  Corollary gamma_nat_unique `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (l : R) (h : is_improper_from (gamma_integrand n) 0 l)
    : l = Rfact n.
  Proof. exact (improper_from_unique _ 0 _ _ h (gamma_nat n)). Qed.

End Gamma.
