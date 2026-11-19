(** Legendre's duplication formula: under [ExcludedMiddle],
    [2^(2s - 1) Γ s Γ (s + 1/2) = √π Γ (2s)] for real [s > 0]
    ([gamma_duplication]). The function
    [f x = 2^(x - 1) Γ (x/2) Γ ((x + 1)/2) / √π] ([dup]) is positive on
    [(0, ∞)]; its logarithm is an affine function plus [ln Γ] at
    [x/2] and at [(x + 1)/2], so it is convex ([ln_dup_convex]);
    [f (x + 1) = x f x] ([dup_succ]), since [Γ (x/2 + 1) = (x/2) Γ (x/2)];
    and [f 1 = Γ (1/2) Γ 1 / √π = 1] by [Γ (1/2) = √π] ([dup_one]).
    LogConvexUnique's uniqueness, as in BohrMollerup, makes [f = Γ];
    at [x = 2s] that is the formula.

    Original; the statement is P. Flajolet and R. Sedgewick, Analytic
    Combinatorics (Cambridge, 2009; the book site's PDF dated
    2008/10/3), Note B.9, p. 747,
    [2^(2s-1) Γ(s) Γ(s + 1/2) = π^(1/2) Γ(2s)], stated there without
    proof or domain, beside the complex [Γ] of appendix B.3; here [s]
    is real and positive. The proof through the Bohr–Mollerup theorem
    is the standard one; no source for it was read.

    Contents:
    1. The function [dup]
    2. Its logarithm is convex
    3. The recurrence and the value at one
    4. The formula

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Ln Rpower Sqrt Pi ConvexSet ConvexFunction GammaReal
  GammaConvex GammaHalf LogConvexUnique BohrMollerup.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

Section Duplication.

  (** * 1. The function [dup] *)

  Definition dup `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : R
    := Rpower 2 (x - 1) * gamma_ext (/ 2 * x) * gamma_ext (/ 2 * (x + 1)) * / sqrt pi.

  Lemma sqrt_pi_pos_dup `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < sqrt pi.
  Proof. exact (sqrt_lt_pos _ pi_pos). Qed.

  Lemma half_mul_pos `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : 0 < x) : 0 < / 2 * x.
  Proof.
    exact (Rmult_lt_0_compat _ _ (Rinv_pos _ Rlt_0_2) hx).
  Qed.

  Lemma dup_pos `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : 0 < x) : 0 < dup x.
  Proof.
    unfold dup.
    refine (Rmult_lt_0_compat _ _ _ (Rinv_pos _ sqrt_pi_pos_dup)).
    refine (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ (Rpower_pos _ _) _) _).
    - exact (gamma_ext_pos _ (half_mul_pos x hx)).
    - exact (gamma_ext_pos _ (half_mul_pos (x + 1) ltac:(linarith))).
  Qed.

  (** * 2. Its logarithm is convex *)

  Lemma ln_dup `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : 0 < x)
    : ln (dup x) = (x - 1) * ln 2 + ln (gamma_ext (/ 2 * x))
                   + ln (gamma_ext (/ 2 * (x + 1))) - ln (sqrt pi).
  Proof.
    pose proof (gamma_ext_pos _ (half_mul_pos x hx)) as h1.
    pose proof (gamma_ext_pos _ (half_mul_pos (x + 1) ltac:(linarith))) as h2.
    unfold dup.
    rewrite (ln_mult _ _ (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ (Rpower_pos _ _) h1) h2)
               (Rinv_pos _ sqrt_pi_pos_dup)).
    rewrite (ln_mult _ _ (Rmult_lt_0_compat _ _ (Rpower_pos _ _) h1) h2).
    rewrite (ln_mult _ _ (Rpower_pos _ _) h1).
    rewrite ln_Rpower, (ln_Rinv _ sqrt_pi_pos_dup). cring_paths.
  Qed.

  Lemma ln_dup_convex `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsConvexOn (fun x => Build_HProp (0 < x)) (fun x => ln (dup x)).
  Proof.
    pose proof (ln_log_convex gamma_ext gamma_ext_pos gamma_ext_log_convex) as G.
    refine (convex_on_intro (fun x y t hx hy h0 h1 => _)).
    cbn in hx, hy.
    pose proof (convex_pos x y t hx hy h0 h1 : 0 < _) as hz.
    rewrite (ln_dup _ hz), (ln_dup _ hx), (ln_dup _ hy).
    pose proof (convex_on_at G (/ 2 * x) (/ 2 * y) t (half_mul_pos x hx) (half_mul_pos y hy) h0 h1)
      as g1.
    pose proof (convex_on_at G (/ 2 * (x + 1)) (/ 2 * (y + 1)) t
                  (half_mul_pos (x + 1) ltac:(linarith)) (half_mul_pos (y + 1) ltac:(linarith)) h0 h1) as g2.
    assert (e1 : t * (/ 2 * x) + (1 - t) * (/ 2 * y) = / 2 * (t * x + (1 - t) * y))
      by cring_paths.
    assert (e2 : t * (/ 2 * (x + 1)) + (1 - t) * (/ 2 * (y + 1))
                 = / 2 * (t * x + (1 - t) * y + 1))
      by cring_paths.
    rewrite e1 in g1. rewrite e2 in g2.
    change (Module.scalar t x + Module.scalar (1 - t) y) with (t * x + (1 - t) * y).
    linarith.
  Qed.

  (** * 3. The recurrence and the value at one *)

  Lemma half_two `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : / 2 * (x + 1 + 1) = / 2 * x + 1.
  Proof. cfield_paths. exact (Rlt_neq _ Rlt_0_2). Qed.

  Lemma dup_succ `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (hx : 0 < x) : dup (x + 1) = x * dup x.
  Proof.
    unfold dup.
    assert (e : x + 1 - 1 = (x - 1) + 1) by cring_paths.
    rewrite e, Rpower_plus, (Rpower_1 _ Rlt_0_2), half_two, (gamma_ext_succ _ (half_mul_pos x hx)).
    cfield_paths. exact (Rlt_neq _ Rlt_0_2, Rlt_neq _ sqrt_pi_pos_dup).
  Qed.

  Example dup_one `{lem : ExcludedMiddle} `{ua : Univalence} : dup 1 = 1.
  Proof.
    unfold dup.
    assert (e0 : (1 : R) - 1 = 0) by cring_paths.
    assert (e1 : / 2 * (1 : R) = / 2) by cring_paths.
    assert (e2 : / 2 * ((1 : R) + 1) = 1)
      by (cfield_paths; exact (Rlt_neq _ Rlt_0_2)).
    pose proof (Rinv_pos _ Rlt_0_2) as hh.
    rewrite e0, Rpower_O, e1, e2, gamma_ext_one, (gamma_ext_eq _ hh), (gamma_half hh).
    cfield_paths. exact (Rlt_neq _ sqrt_pi_pos_dup).
  Qed.

  (** * 4. The formula *)

  Theorem dup_gamma `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (hx : 0 < x) : dup x = gamma x hx.
  Proof.
    refine (ln_inv _ _ (dup_pos x hx) (gamma_pos x hx) _).
    refine (_ @ ap ln (gamma_ext_eq x hx)).
    refine (log_convex_unique (fun y => ln (dup y)) (fun y => ln (gamma_ext y))
              ln_dup_convex (ln_recurrence dup dup_pos dup_succ)
              (ln_log_convex gamma_ext gamma_ext_pos gamma_ext_log_convex)
              (ln_recurrence gamma_ext gamma_ext_pos gamma_ext_succ) _ x hx).
    exact (ap ln (dup_one @ gamma_ext_one^)).
  Qed.

  Theorem gamma_duplication `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : R) (hs : 0 < s) (hs' : 0 < s + / 2) (h2s : 0 < 2 * s)
    : Rpower 2 (2 * s - 1) * gamma s hs * gamma (s + / 2) hs' = sqrt pi * gamma (2 * s) h2s.
  Proof.
    pose proof (dup_gamma (2 * s) h2s) as e. unfold dup in e.
    assert (e1 : / 2 * (2 * s) = s) by (cfield_paths; exact (Rlt_neq _ Rlt_0_2)).
    assert (e2 : / 2 * (2 * s + 1) = s + / 2)
      by (cfield_paths; exact (Rlt_neq _ Rlt_0_2)).
    rewrite e1, e2, (gamma_ext_eq _ hs), (gamma_ext_eq _ hs') in e.
    rewrite <- e. cfield_paths. exact (Rlt_neq _ sqrt_pi_pos_dup).
  Qed.

  (** At [s = 1]: [2 Γ (3/2) = √π], since [Γ 1 = Γ 2 = 1]; GammaHalfInt's
      [gamma_three_halves] has it from the recurrence. *)
  Example duplication_at_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (h : 0 < 1 + / 2) : gamma (1 + / 2) h = sqrt pi / 2.
  Proof.
    assert (h2 : 0 < 2 * (1 : R)) by linarith.
    pose proof (gamma_duplication 1 Rlt_0_1 h h2) as e.
    assert (a : 2 * (1 : R) - 1 = 1) by cring_paths.
    assert (b : 2 * (1 : R) = 1 + 1) by cring_paths.
    rewrite a, (Rpower_1 _ Rlt_0_2), <- (gamma_ext_eq _ Rlt_0_1), <- (gamma_ext_eq _ h2), b,
      (gamma_ext_succ _ Rlt_0_1), gamma_ext_one in e.
    refine ((_ : gamma (1 + / 2) h = / 2 * (2 * 1 * gamma (1 + / 2) h))
            @ ap (fun u => / 2 * u) e @ _);
      cfield_paths; exact (Rlt_neq _ Rlt_0_2).
  Qed.

End Duplication.
