(** The derivative of a holomorphic function is holomorphic: if [f'] is the
    derivative of [f] on a disc, then [f'] has a derivative at every point of it
    ([holomorphic_deriv_holomorphic]).

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), Theorem 8.1.2 (p. 121, read in
    the PDF's text) and Theorem 8.1.8 (p. 123, on the rendered page). About a
    point of the disc, [f] is the sum of a power series on a smaller circle, by
    CAnalytic; [f'] is then the
    sum of the derived series, by uniqueness of derivatives, and that series is
    differentiable in its turn, by CPowerDerivative.

    Contents:
    1. A choice of value on a disc
    2. The derived series has a sum
    3. The derivative of a holomorphic function

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations Field Power CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences RatioTest Radius Pi Complex ComplexModulus ComplexSeries
  ComplexPowerSeries.
From Quince.Complex Require Import CLimit CDerivative CPath CPathIntegral CCircle CWinding
  CPowerDerivative CCoefficient CIntegralFormula CAnalytic.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. A choice of value on a disc *)

(** The order of [R] is decided, so values given at the points of a disc form one
    map, with any value off the disc. *)
Lemma C_disc_values `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) (r : R) (P : C -> C -> Type)
  (h : forall z, Cmod (z - c) < r -> {l : C & P z l})
  : {D : C -> C & forall z, Cmod (z - c) < r -> P z (D z)}.
Proof.
  exists (fun z => match Rle_lt_dec r (Cmod (z - c)) with
                   | inl _ => 0
                   | inr hz => (h z hz).1
                   end).
  intros z hz. cbn.
  destruct (Rle_lt_dec r (Cmod (z - c))) as [l | l].
  - destruct (Rlt_irrefl _ (Rle_lt_trans _ _ _ l hz)).
  - exact (h z l).2.
Qed.

(** * 2. The derived series has a sum *)

Lemma C_ps_deriv_sum `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (r : R) (hb : ps_bounded (fun k => Cmod (a k)) r) (c : C)
  : {D : C -> C & forall z, Cmod (z - c) < r
       -> C_infinite_sum (C_ps_term (C_ps_deriv_coef a) (z - c)) (D z)}.
Proof.
  refine (C_disc_values c r (fun z l => C_infinite_sum (C_ps_term (C_ps_deriv_coef a) (z - c)) l)
            (fun z hz => _)).
  pose proof (Cmod_nonneg (z - c)) as N.
  pose proof (Rmid_gt _ _ hz) as m1. pose proof (Rmid_lt _ _ hz) as m2.
  assert (pm : 0 < (Cmod (z - c) + r) / 2) by linarith.
  pose proof (C_ps_deriv_bounded a r _ hb pm m2) as hb'.
  destruct (C_abel_abs _ _ (z - c) hb' m1) as [s hs].
  exact (C_sum_cv_abs _ s hs).
Qed.

(** * 3. The derivative of a holomorphic function *)

Section Deriv.

  (** The coefficients on a circle are bounded at its radius, by Cauchy's estimate. *)
  Lemma analytic_coef_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (c : C) (r : R) (hr : 0 < r) (a : nat -> C)
    (hf : forall t, 0 ≤ t -> t ≤ 2 * pi -> C_continuous_at f (Ccircle c r t))
    (ha : forall k, has_path_integral (fun z => f z / npow (z - c) (S k)) (Ccircle c r)
            (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * a k))
    : ps_bounded (fun k => Cmod (a k)) r.
  Proof.
    refine (Trunc_functor _ _ (Ccircle_bounded f c r hr hf)). intros [M [_ HM]].
    exists M. intro k.
    rewrite (Rabs_right _ (Cmod_nonneg _)).
    pose proof (cauchy_estimate f c r M hr k _ (ha k) HM) as E.
    pose proof (pow_lt _ k hr) as Pk.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ Pk) E) as Q.
    refine (Rle_rewrite_r _ Q). cfield_lra.
  Qed.

  Lemma holomorphic_deriv_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (c : C) (R0 : R)
    (hf : holomorphic_on (Cdisc c R0) f f') (z0 : C) (hz0 : Cmod (z0 - c) < R0)
    : {l : C & C_derivable_pt_lim f' z0 l}.
  Proof.
    pose proof (Cmod_nonneg (z0 - c)) as N.
    pose proof (Rmid_gt _ _ hz0) as r1. pose proof (Rmid_lt _ _ hz0) as r2.
    set (r := (Cmod (z0 - c) + R0) / 2) in *.
    assert (hr : 0 < r) by linarith.
    pose proof (Rlt_le_incl _ _ hr) as hr0.
    pose proof (Rmid_gt _ _ r1) as p1. pose proof (Rmid_lt _ _ r1) as p2.
    set (rho := (Cmod (z0 - c) + r) / 2) in *.
    assert (hrho : 0 < rho) by linarith.
    assert (din : forall t, 0 ≤ t -> t ≤ 2 * pi -> Cdisc c R0 (Ccircle c r t)).
    { intros t _ _. unfold Cdisc. rewrite (Ccircle_dist c r t hr0). exact r2. }
    pose (cont := fun t t1 t2 => C_derivable_continuous _ _ _ (hf _ (din t t1 t2))).
    pose (a := fun k => (Ccircle_coef f c r hr cont k).1).
    pose (ha := fun k => (Ccircle_coef f c r hr cont k).2).
    pose proof (analytic_coef_bounded f c r hr a cont ha) as hb.
    destruct (C_ps_deriv_sum a r hb c) as [D hD].
    pose proof (C_ps_derivable a r hb c f D
                  (fun z hz => holomorphic_analytic f f' c R0 r hr r2 hf a ha z hz) hD) as HD.
    pose proof (C_ps_deriv_bounded a r rho hb hrho p2) as hb'.
    destruct (C_ps_deriv_sum (C_ps_deriv_coef a) rho hb' c) as [E hE].
    pose proof (C_ps_derivable (C_ps_deriv_coef a) rho hb' c D E
                  (fun z hz => hD z (Rlt_trans _ _ _ hz p2)) hE) as HE.
    exists (E z0).
    assert (pd : 0 < r - Cmod (z0 - c)) by linarith.
    refine (C_derivable_pt_lim_ball D f' z0 _ _ pd (fun u Hu => _) (HE z0 p1)).
    pose proof (Cmod_triangle (u - z0) (z0 - c)) as T.
    assert (e : u - z0 + (z0 - c) = u - c) by cring_paths.
    rewrite e in T.
    assert (Lu : Cmod (u - c) < r) by linarith.
    exact (C_derivable_pt_lim_unique f u _ _ (HD u Lu) (hf u (Rlt_trans _ _ _ Lu r2))).
  Qed.

  Corollary holomorphic_deriv_holomorphic `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (c : C) (R0 : R)
    (hf : holomorphic_on (Cdisc c R0) f f')
    : {f'' : C -> C & holomorphic_on (Cdisc c R0) f' f''}.
  Proof.
    exact (C_disc_values c R0 (fun z l => C_derivable_pt_lim f' z l)
             (fun z hz => holomorphic_deriv_at f f' c R0 hf z hz)).
  Qed.
End Deriv.

Example holomorphic_deriv_id `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) (R0 : R)
  : {f'' : C -> C & holomorphic_on (Cdisc c R0) (fun _ => 1) f''}.
Proof.
  exact (holomorphic_deriv_holomorphic _ _ c R0 (fun z _ => C_derivable_pt_lim_id z)).
Qed.
