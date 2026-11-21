(** Liouville's theorem: a bounded entire function is constant ([liouville]);
    and an entire function with [|f| ≤ ε] outside some disc, for every
    [ε > 0], vanishes at [0] ([entire_vanishing_zero]).

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), Corollary 5.3.4 (p. 86), read in
    the authors' PDF on the rendered page. Beck bounds [f'] by [M / R] for every
    [R] and concludes from [f' = 0]. Here the expansion on a circle of any radius
    has the same coefficients, by [C_ps_unique], and Cauchy's estimate bounds each
    coefficient after the first by [M / R], so the power series about [0] is its
    first term; no statement about [f'] and constancy is needed.
    [entire_vanishing_zero] is this file's: Cauchy's estimate for the
    coefficient [f 0] on one circle outside the disc gives [|f 0| ≤ ε].
    It is the form in which Shapiro, MAT520 Lecture Notes (typeset
    2025-12-10), proof of Theorem 6.23, pp. 52–53, uses Liouville: there
    the resolvent is bounded and tends to [0] at infinity.

    Contents:
    1. The expansion of an entire function
    2. The coefficients after the first
    3. Liouville's theorem
    4. Vanishing at infinity

    Layer: Complex/ (above Analysis/).

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations Field Power CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Pi Complex ComplexModulus ComplexSeries ComplexPowerSeries.
From Quince.Complex Require Import CDerivative.
From Quince.Complex Require Import CSeriesAlgebra.
From Quince.Complex Require Import CPathIntegral.
From Quince.Complex Require Import CCircle.
From Quince.Complex Require Import CPath.
From Quince.Complex Require Import CCoefficient.
From Quince.Complex Require Import CAnalytic.
From Quince.Complex Require Import CPsIdentity.
From Quince.Complex Require Import CWinding.
Local Open Scope hierarchy_scope.

Section Liouville.

  (** * 1. The expansion of an entire function *)

  Lemma entire_expansion `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (hf : forall z, C_derivable_pt_lim f z (f' z)) (r : R)
    (hr : 0 < r)
    : {a : nat -> C
       & ((forall k, has_path_integral (fun z => f z / npow (z - 0) (S k)) (Ccircle 0 r)
             (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * a k))
          * (forall z, Cmod (z - 0) < r -> C_infinite_sum (C_ps_term a (z - 0)) (f z)))%type}.
  Proof.
    pose (cont := fun t (_ : 0 ≤ t) (_ : t ≤ 2 * pi)
                  => C_derivable_continuous _ _ _ (hf (Ccircle 0 r t))).
    exists (fun k => (Ccircle_coef f 0 r hr cont k).1).
    assert (ha : forall k, has_path_integral (fun z => f z / npow (z - 0) (S k)) (Ccircle 0 r)
                   (Ccircle' r) 0 (2 * pi)
                   (C_of_R (2 * pi) * Ci * (Ccircle_coef f 0 r hr cont k).1))
      by exact (fun k => (Ccircle_coef f 0 r hr cont k).2).
    refine (ha, fun z hz => _).
    assert (hl : r < r + 1) by (pose proof Rlt_0_1; linarith).
    exact (holomorphic_analytic f f' 0 (r + 1) r hr hl (fun w _ => hf w) _ ha z hz).
  Qed.

  (** * 2. The coefficients after the first *)

  Lemma entire_coef_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (hf : forall z, C_derivable_pt_lim f z (f' z)) (M : R)
    (hM : forall z, Cmod (f z) ≤ M) (r1 : R) (hr1 : 1 ≤ r1) (a : nat -> C)
    (ha : forall z, Cmod (z - 0) < r1 -> C_infinite_sum (C_ps_term a (z - 0)) (f z))
    (k : nat) (r : R) (hr : r1 ≤ r)
    : Cmod (a (S k)) * r ≤ M.
  Proof.
    pose proof Rlt_0_1 as P1.
    assert (r0 : 0 < r) by linarith.
    assert (r11 : 1 ≤ r) by linarith.
    assert (r10 : 0 < r1) by linarith.
    destruct (entire_expansion f f' hf r r0) as [b [hb hb']].
    assert (e : a (S k) = b (S k)).
    { refine (C_ps_unique a b r1 r10 0 f ha (fun z hz => hb' z _) (S k)). linarith. }
    pose proof (cauchy_estimate f 0 r M r0 (S k) _ (hb (S k)) (fun t _ _ => hM _)) as E.
    pose proof (pow_lt r (S k) r0) as Pk.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ Pk) E) as Q.
    assert (e2 : M / pow r (S k) * pow r (S k) = M) by cfield_lra.
    rewrite e2, <- e in Q.
    refine (Rle_trans _ _ _ _ Q).
    refine (Rmult_le_compat_l _ _ _ (Cmod_nonneg _) _).
    change (pow r (S k)) with (r * pow r k).
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ r0) (pow_R1_Rle r k r11)) as W.
    refine (Rle_rewrite_l _ W). cring_paths.
  Qed.

  Lemma entire_coef_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (hf : forall z, C_derivable_pt_lim f z (f' z)) (M : R)
    (hM : forall z, Cmod (f z) ≤ M) (r1 : R) (hr1 : 1 ≤ r1) (a : nat -> C)
    (ha : forall z, Cmod (z - 0) < r1 -> C_infinite_sum (C_ps_term a (z - 0)) (f z))
    (k : nat)
    : a (S k) = 0.
  Proof.
    pose proof Rlt_0_1 as P1.
    assert (r10 : 0 < r1) by linarith.
    pose proof (Rle_trans _ _ _ (Cmod_nonneg (f 0)) (hM 0)) as M0.
    apply Cmod_lt_all_zero. intros eps he.
    assert (Q : 0 ≤ M / eps) by exact (Rmult_le_pos _ _ M0 (Rlt_le_incl _ _ (Rinv_pos _ he))).
    assert (Hr : r1 ≤ r1 + M / eps) by linarith.
    pose proof (entire_coef_bound f f' hf M hM r1 hr1 a ha k _ Hr) as B.
    assert (r0 : 0 < r1 + M / eps) by linarith.
    refine (Rmult_lt_reg_l _ _ _ r0 _).
    assert (e : (r1 + M / eps) * eps = eps * r1 + M) by cfield_lra.
    assert (e' : (r1 + M / eps) * Cmod (a (S k)) = Cmod (a (S k)) * (r1 + M / eps)) by cring_paths.
    rewrite e, e'. pose proof (Rmult_lt_0_compat _ _ he r10). linarith.
  Qed.

  (** * 3. Liouville's theorem *)

  (** Beck, Corollary 5.3.4. *)
  Theorem liouville `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (hf : forall z, C_derivable_pt_lim f z (f' z)) (M : R)
    (hM : forall z, Cmod (f z) ≤ M) (z : C)
    : f z = f 0.
  Proof.
    pose proof Rlt_0_1 as P1. pose proof (Cmod_nonneg z) as Nz.
    assert (hr1 : 1 ≤ Cmod z + 1) by linarith.
    assert (r0 : 0 < Cmod z + 1) by linarith.
    destruct (entire_expansion f f' hf _ r0) as [a [_ ha]].
    pose proof (entire_coef_zero f f' hf M hM _ hr1 a ha) as Z.
    assert (T : forall w k, C_ps_term a w (S k) = 0).
    { intros w k. unfold C_ps_term. rewrite Z. cring_paths. }
    assert (ez : z - 0 = z) by cring_paths.
    assert (Lz : Cmod (z - 0) < Cmod z + 1) by (rewrite ez; linarith).
    assert (L0 : Cmod (0 - 0) < Cmod z + 1) by (rewrite Cmod_sub_self; exact r0).
    refine (C_infinite_sum_tail_zero _ _ (T _) (ha z Lz) @ _
              @ (C_infinite_sum_tail_zero _ _ (T _) (ha 0 L0))^).
    rewrite !C_ps_term_0. reflexivity.
  Qed.

  (** * 4. Vanishing at infinity *)

  (** If for every [ε > 0] the entire map [f] has [|f| ≤ ε] outside some
      disc, then [f 0 = 0]: on a circle outside that disc, Cauchy's
      estimate bounds the coefficient [f 0] by [ε / 2]. *)
  Theorem entire_vanishing_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (hf : forall z, C_derivable_pt_lim f z (f' z))
    (hv : forall eps : R, 0 < eps -> merely {r : R & forall z, r < Cmod z -> Cmod (f z) ≤ eps})
    : f 0 = 0.
  Proof.
    apply Cmod_lt_all_zero. intros eps he.
    assert (he2 : 0 < eps / 2) by linarith.
    pose proof (hv _ he2) as m. strip_truncations. destruct m as [r hr].
    pose proof (Rle_abs r) as ar. pose proof (Rabs_pos r) as ap0.
    set (s := Rabs r + 1).
    assert (s0 : 0 < s) by (unfold s; linarith).
    destruct (entire_expansion f f' hf s s0) as [a [hb hb']].
    assert (hM : forall t, 0 ≤ t -> t ≤ 2 * pi -> Cmod (f (Ccircle 0 s t)) ≤ eps / 2).
    { intros t _ _. apply hr.
      assert (e : Ccircle 0 s t = Ccircle 0 s t - 0) by cring_paths.
      rewrite e, (Ccircle_dist 0 s t (Rlt_le_incl _ _ s0)). unfold s; linarith. }
    pose proof (cauchy_estimate f 0 s (eps / 2) s0 0 _ (hb 0%nat) hM) as E.
    assert (L0 : Cmod (0 - 0) < s) by (rewrite Cmod_sub_self; exact s0).
    assert (T : forall k, C_ps_term a (0 - 0) (S k) = 0).
    { intro k. unfold C_ps_term. cbn [npow]. cring_paths. }
    pose proof (C_infinite_sum_tail_zero _ _ T (hb' 0 L0)) as e0.
    rewrite e0, C_ps_term_0.
    rewrite pow_0 in E.
    assert (e1 : eps / 2 / 1 = eps / 2) by (pose proof Rlt_0_2; cfield_lra).
    rewrite e1 in E. assert (e2 : a 0%nat * 1 = a 0%nat) by cring_paths. rewrite e2. linarith.
  Qed.
End Liouville.

Example liouville_const `{lem : ExcludedMiddle} `{ua : Univalence} (c z : C)
  : (fun _ : C => c) z = (fun _ : C => c) 0.
Proof.
  exact (liouville _ (fun _ => 0) (C_derivable_pt_lim_const c) (Cmod c)
           (fun _ => Rle_refl _) z).
Qed.
