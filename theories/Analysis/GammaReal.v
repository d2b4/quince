(** The Gamma function for real [s > 0]: under [ExcludedMiddle],
    [Γ s = ∫₀^∞ tˢ⁻¹ e⁻ᵗ dt] as the sum of two improper integrals,
    over [(0, 1]] and over [[1, ∞)] ([gamma]). On [(0, 1]] the
    integrand is at most [tˢ⁻¹], whose improper integral is [1 / s]
    (ImproperPower). On [[1, ∞)] it is at most [tⁿ e⁻ᵗ] once
    [s - 1 ≤ n], so its integrals are below [n!] (GammaNat); such an
    [n] exists only merely, so the integral comes from
    ImproperComparison's [improper_from_bounded]. At [s = n + 1] the
    integrand is GammaNat's [tⁿ e⁻ᵗ] on [t > 0], and [Γ (n + 1) = n!]
    ([gamma_nat_succ]) follows from GammaNat's [gamma_nat] with
    ImproperShift.

    Original; the definition and the convergence for [s > 0] are
    Flajolet and Sedgewick, Analytic Combinatorics (Cambridge, 2009;
    the book site's PDF dated 2008/10/3), appendix B.3, p. 744,
    equation (10), with the remark after (11) that [Γ (n + 1) = n!].
    They take complex [s] with positive real part; here [s] is real.

    Contents:
    1. The integrand
    2. The two halves
    3. The Gamma function

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Pow.
From Quince.Analysis Require Import Exp Ln Rpower Continuity Derivatives TaylorPoly Integral
  IntegralLinear
  IntegralContinuous Improper ImproperComparison ImproperLeft ImproperShift ImproperExp
  ImproperPower GammaNat.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The integrand *)

(** [tˢ⁻¹ e⁻ᵗ], the integrand of [Γ s]. *)
Definition euler_integrand `{lem : ExcludedMiddle} `{ua : Univalence}
  (s t : R) : R := Rpower t (s - 1) * exp_decay 1 t.

Example euler_integrand_at `{lem : ExcludedMiddle} `{ua : Univalence} (s t : R)
  : euler_integrand s t = exp ((s - 1) * ln t) * exp (- (1 * t)) := idpath.

Lemma continuity_euler_integrand `{lem : ExcludedMiddle} `{ua : Univalence}
  (s x : R) (hx : 0 < x) : continuity_pt (euler_integrand s) x.
Proof.
  exact (continuity_pt_mult _ _ x (continuity_Rpower (s - 1) x hx)
           (derivable_continuous_pt _ x _ (derivable_pt_lim_exp_decay 1 x))).
Qed.

Lemma euler_integrand_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
  (s t : R) : 0 ≤ euler_integrand s t.
Proof. exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (Rpower_pos t (s - 1)) (exp_pos _))). Qed.

(** [e⁻ᵗ ≤ 1], so the integrand is at most [tˢ⁻¹]. *)
Lemma exp_decay_le_1 `{lem : ExcludedMiddle} `{ua : Univalence}
  (t : R) (ht : 0 ≤ t) : exp_decay 1 t ≤ 1.
Proof. refine (Rle_rewrite_r exp_0 (exp_le _ _ _)). linarith. Qed.

Lemma euler_integrand_le_Rpower `{lem : ExcludedMiddle} `{ua : Univalence} (s t : R) (ht : 0 ≤ t)
  : euler_integrand s t ≤ Rpower t (s - 1).
Proof.
  refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rpower_pos t (s - 1)))
                             (exp_decay_le_1 t ht))).
  cring_paths.
Qed.

Lemma euler_integrand_le_gamma `{lem : ExcludedMiddle} `{ua : Univalence}
  (s t : R) (n : nat) (hn : s - 1 ≤ INR n) (ht : 1 ≤ t)
  : euler_integrand s t ≤ gamma_integrand n t.
Proof.
  unfold gamma_integrand. rewrite <- (Rpower_pow n t ltac:(linarith)).
  exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (exp_pos _)) (Rpower_le_exponent t _ _ ht hn)).
Qed.

(** At [s = n + 1] the integrand is [tⁿ e⁻ᵗ] on [t > 0]. *)
Lemma euler_integrand_nat `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (t : R) (ht : 0 < t)
  : gamma_integrand n t = euler_integrand (INR n + 1) t.
Proof.
  unfold euler_integrand, gamma_integrand. rewrite <- (Rpower_pow n t ht).
  assert (e : INR n + 1 - 1 = INR n) by cring_paths. rewrite e. reflexivity.
Qed.

Section Gamma.

  Lemma euler_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
    (s c b : R) (hc : 0 < c) (cb : c ≤ b)
    : Riemann_integrable (euler_integrand s) c b.
  Proof.
    refine (continuity_implies_RiemannInt _ c b cb (fun x h _ => _)).
    exact (continuity_euler_integrand s x (Rlt_le_trans _ _ _ hc h)).
  Qed.

  (** * 2. The two halves *)

  Definition euler_head `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : R) (hs : 0 < s) : {l : R & is_improper_left (euler_integrand s) 0 1 l}
    := improper_left_comparison (euler_integrand s) (fun t => Rpower t (s - 1)) 0 1 (/ s) Rlt_0_1
         (fun y _ _ => euler_integrand_nonneg s y)
         (fun y h _ => euler_integrand_le_Rpower s y (Rlt_le_incl _ _ h))
         (fun c h1 h2 => euler_integrable s c 1 h1 h2) (improper_left_Rpower s hs).

  (** Once [s - 1 ≤ n], the integrals over [[1, b]] are below [n!]. *)
  Lemma euler_tail_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : R) (n : nat) (hn : s - 1 ≤ INR n) (b : R)
    (pr : Riemann_integrable (euler_integrand s) 1 b)
    : RiemannInt (euler_integrand s) 1 b pr ≤ Rfact n.
  Proof.
    pose proof (integrable_le _ 1 b pr) as hb.
    pose proof (gamma_integrable n 0 b ltac:(linarith)) as p0.
    refine (Rle_trans _ _ _ (RiemannInt_le _ _ 1 b pr (gamma_integrable n 1 b hb)
                               (fun y h _ => euler_integrand_le_gamma s y n hn h)) _).
    refine (Rle_trans _ _ _ (RiemannInt_grows_left _ 0 1 b _ (Rlt_le_incl _ _ Rlt_0_1) _ p0) _).
    - intros y h _. exact (gamma_integrand_nonneg n y h).
    - exact (integral_le_improper _ 0 _ b (gamma_integrand_nonneg n) (gamma_nat n) p0).
  Qed.

  Definition euler_tail `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : R) : {l : R & is_improper_from (euler_integrand s) 1 l}
    := improper_from_bounded (euler_integrand s) 1 (fun y _ => euler_integrand_nonneg s y)
         (fun b h => euler_integrable s 1 b Rlt_0_1 h)
         (Trunc_functor (-1) (fun w => (Rfact w.1; euler_tail_bound s w.1 (Rlt_le_incl _ _ w.2)))
            (archimedes (s - 1))).

  (** * 3. The Gamma function *)

  Definition gamma `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : R) (hs : 0 < s) : R := (euler_head s hs).1 + (euler_tail s).1.

  Example gamma_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (s : R) (hs : 0 < s)
    : gamma s hs = (euler_head s hs).1 + (euler_tail s).1 := idpath.

  (** [Γ s] is the sum of any improper integrals over [(0, 1]] and [[1, ∞)]. *)
  Theorem gamma_eq `{lem : ExcludedMiddle} `{ua : Univalence} (s : R) (hs : 0 < s) (l m : R)
    (hl : is_improper_left (euler_integrand s) 0 1 l) (hm : is_improper_from (euler_integrand s) 1 m)
    : gamma s hs = l + m.
  Proof.
    unfold gamma.
    rewrite (improper_left_unique _ 0 1 _ l Rlt_0_1 (euler_head s hs).2 hl).
    rewrite (improper_from_unique _ 1 _ m (euler_tail s).2 hm).
    reflexivity.
  Qed.

  (** [Γ (n + 1) = n!]. *)
  Theorem gamma_nat_succ `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (hs : 0 < INR n + 1) : gamma (INR n + 1) hs = Rfact n.
  Proof.
    pose proof (gamma_integrable n 0 1 (Rlt_le_incl _ _ Rlt_0_1)) as p01.
    refine (concat (gamma_eq _ hs (RiemannInt _ 0 1 p01) (Rfact n - RiemannInt _ 0 1 p01) _ _) _).
    - refine (improper_left_ext_on _ _ 0 1 _ (fun c h1 h2 => euler_integrable _ c 1 h1 h2)
                (fun y h _ => euler_integrand_nat n y h) _).
      refine (improper_left_of_integrable _ 0 1 1 p01 (Rlt_le_incl _ _ Rlt_0_1) (fun y h1 h2 => _)).
      pose proof (gamma_integrand_nonneg n y h1).
      pose proof (Rmult_le_compat_l _ _ _ (pow_le y n h1) (exp_decay_le_1 y h1)).
      pose proof (pow_le_one y n h1 h2).
      unfold gamma_integrand in *. split; linarith.
    - refine (improper_from_ext_on _ _ 1 _ (fun b h => euler_integrable _ 1 b Rlt_0_1 h)
                (fun y h => euler_integrand_nat n y ltac:(linarith)) _).
      exact (improper_from_shift _ 0 1 _ (Rlt_le_incl _ _ Rlt_0_1) p01 (gamma_nat n)).
    - cring_paths.
  Qed.

End Gamma.
