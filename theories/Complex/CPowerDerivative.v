(** A power series is differentiable inside its radius, termwise: if the
    coefficients are bounded at [r], and [f] and [f'] sum the series and its
    derived series on the disc of radius [r] about [c], then [f'] is the
    complex derivative of [f] on that disc. Each derived series is bounded
    at any smaller radius. [Cexp], whose derived coefficients are its own,
    is its own derivative at every point.

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course
    in Complex Analysis, edition 1.6 (August 2025), Theorem 8.1.2 (p. 121),
    read in the authors' PDF. The proof is this file's: the difference from
    the first-order approximation is the series of the remainders of
    CPowerRemainder, bounded by [|h|²] times the twice-derived series at a
    smaller radius, which converges by Abel's lemma. The book's radius is
    the least upper bound; here [r] is any radius at which the coefficients
    are bounded, so no excluded middle enters. The sum [f'] of the derived
    series is a hypothesis, not constructed, and of the theorem's last
    claim, that the derived series has the same radius, only the bound at
    every smaller radius is here.

    Contents:
    1. The derived coefficients; bounded at a smaller radius
    2. A quadratic bound gives a derivative
    3. Partial sums and remainders
    4. The theorem
    5. The exponential

    Layer: Complex.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field
  Power RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Pow MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Series AbsoluteSeries Radius PowerSeriesTerms ExpSeries
  TrigDerivative Complex ComplexModulus ComplexCauchy ComplexSeries ComplexPowerSeries ComplexExp.
From Quince.Complex Require Import CLimit CDerivative CSeriesAlgebra CPowerRemainder.
Local Open Scope hierarchy_scope.

(** * 1. The derived coefficients; bounded at a smaller radius *)

Definition C_ps_deriv_coef (a : nat -> C) (k : nat) : C := C_of_R (INR (S k)) * a (S k).

Example C_ps_deriv_coef_0 (a : nat -> C) : C_ps_deriv_coef a 0 = C_of_R (INR 1) * a 1%nat := idpath.

Lemma Cmod_ps_deriv_coef `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C) (k : nat)
  : Cmod (C_ps_deriv_coef a k) = INR (S k) * Cmod (a (S k)).
Proof.
  unfold C_ps_deriv_coef.
  rewrite Cmod_mult, Cmod_C_of_R, (Rabs_pos_eq _ (Rlt_le_incl _ _ (INR_S_pos k))). reflexivity.
Qed.

Lemma C_ps_deriv_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (r rho : R) (hb : ps_bounded (fun k => Cmod (a k)) r)
  (h0 : 0 < rho) (hr : rho < r)
  : ps_bounded (fun k => Cmod (C_ps_deriv_coef a k)) rho.
Proof.
  assert (r0 : 0 < r) by linarith.
  assert (q0 : 0 < rho / r) by exact (Rdiv_pos _ _ h0 r0).
  assert (q1 : rho / r < 1).
  { assert (e : r / r = 1) by cfield_lra.
    refine (Rlt_rewrite_r e (Rmult_lt_compat_r _ _ _ (Rinv_pos _ r0) hr)). }
  destruct (sum_n_geometric _ q0 q1) as [s hs].
  refine (Trunc_rec _ (ps_cv_bounded (fun k => INR (S k)) _ s hs)). intros [B hB].
  refine (Trunc_functor (-1) _ hb). intros [M hM].
  exists (M / r * B). intro n.
  assert (M0 : 0 ≤ M).
  { refine (Rle_trans _ _ _ _ (hM 0%nat)).
    exact (Rmult_le_pos _ _ (Rabs_pos _) (pow_le _ _ (Rlt_le_incl _ _ r0))). }
  assert (hy : Rabs rho ≤ rho) by (right; exact (Rabs_pos_eq _ (Rlt_le_incl _ _ h0))).
  pose proof (deriv_term_bound (fun k => Cmod (a k)) r M rho rho r0 hM hy n) as T.
  pose proof (hB n) as Bn.
  rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ q0)), (Rabs_pos_eq _ (Rlt_le_incl _ _ (INR_S_pos n))) in Bn.
  refine (Rle_trans _ _ _ _ (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ M0 (Rlt_le_incl _ _ (Rinv_pos _ r0))) Bn)).
  refine (Rle_trans _ _ _ _ T). right.
  rewrite Rabs_mult, (Rabs_pos_eq (pow rho n) (pow_le _ _ (Rlt_le_incl _ _ h0))).
  unfold ps_deriv. rewrite Cmod_ps_deriv_coef. reflexivity.
Qed.

(** * 2. A quadratic bound gives a derivative *)

Lemma C_derivable_of_quadratic `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : C -> C) (z l : C) (K t : R) (hK : 0 < K) (ht : 0 < t)
  (H : forall h, Cmod h < t -> Cmod (f (z + h) - f z - h * l) ≤ K * (Cmod h * Cmod h))
  : C_derivable_pt_lim f z l.
Proof.
  intros eps heps.
  pose proof (Rdiv_pos _ _ heps hK) as He.
  apply tr. exists (Rmin t (eps / K)).
  refine (Rmin_pos _ _ ht He, fun h n Hh => _).
  assert (e0 : h - 0 = h) by cring_paths.
  rewrite e0 in Hh.
  pose proof (Rmin_l t (eps / K)) as m1. pose proof (Rmin_r t (eps / K)) as m2.
  pose proof (Cmod_pos h n) as Pm.
  pose proof (H h ltac:(linarith)) as B.
  assert (eq : (f (z + h) - f z) / h - l = (f (z + h) - f z - h * l) / h).
  { transitivity ((f (z + h) - f z) / h - l * (h / h)).
    - rewrite (decfield_mult_inv h n). cring_paths.
    - cring_paths. }
  rewrite eq, Cmod_mult, (Cmod_inv h n).
  assert (e1 : forall k m : R, 0 < m -> k * (m * m) * / m = k * m) by (intros k m pm; cfield_lra).
  refine (Rle_lt_trans _ (K * Cmod h) _ _ _).
  - refine (Rle_rewrite_r (e1 _ _ Pm) _).
    exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ Pm)) B).
  - assert (e2 : forall k e : R, 0 < k -> k * (e / k) = e) by (intros k e' pk; cfield_lra).
    assert (lt : Cmod h < eps / K) by linarith.
    exact (Rlt_rewrite_r (e2 _ _ hK) (Rmult_lt_compat_l _ _ _ hK lt)).
Qed.

(** * 3. Partial sums and remainders *)

(** The partial sums of the difference, the [k = 0] term cancelling. *)
Lemma C_ps_partial_rem `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C) (w h : C) (N : nat)
  : Csum (C_ps_term a (w + h)) (S N) - Csum (C_ps_term a w) (S N)
      - h * Csum (C_ps_term (C_ps_deriv_coef a) w) N
    = Csum (fun n => a (S n) * C_pow_rem w h n) N.
Proof.
  induction N as [| N IH].
  - rewrite !Csum_S, !Csum_0. cbn beta.
    unfold C_ps_term, C_ps_deriv_coef, C_pow_rem. cbn [npow]. cring_paths.
  - rewrite (Csum_S (C_ps_term a (w + h)) (S N)), (Csum_S (C_ps_term a w) (S N)),
      (Csum_S (C_ps_term (C_ps_deriv_coef a) w) N),
      (Csum_S (fun n => a (S n) * C_pow_rem w h n) N), <- IH.
    cbn beta. unfold C_ps_term, C_ps_deriv_coef, C_pow_rem. cring_paths.
Qed.

(** The twice-derived series at [rho] bounds the sum of the remainders. *)
Lemma C_ps_partial_bound `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (w h : C) (rho : R) (hw : Cmod w ≤ rho)
  (hwh : Cmod (w + h) ≤ rho) (N : nat)
  : Cmod (Csum (fun n => a (S n) * C_pow_rem w h n) N)
    ≤ Cmod h * Cmod h
      * sum_range (fun n => Cmod (C_ps_term (C_ps_deriv_coef (C_ps_deriv_coef a)) (C_of_R rho) n)) N.
Proof.
  pose proof (Rle_trans _ _ _ (Cmod_nonneg w) hw) as rho0.
  assert (hh : 0 ≤ Cmod h * Cmod h) by exact (Rmult_le_pos _ _ (Cmod_nonneg h) (Cmod_nonneg h)).
  induction N as [| N IH].
  - rewrite Csum_0, C_pow_rem_0.
    assert (e : 0 + a 1%nat * 0 = (0 : C)) by cring_paths.
    rewrite e, Cmod_0. right. cbn [sum_range fold_range]. cring_paths.
  - rewrite Csum_S. cbn beta.
    refine (Rle_trans _ _ _ (Cmod_triangle _ _) _).
    rewrite Cmod_mult.
    set (G := fun n => Cmod (C_ps_term (C_ps_deriv_coef (C_ps_deriv_coef a)) (C_of_R rho) n)) in *.
    assert (eG : G N = INR (S N) * ((1 + INR (S N)) * Cmod (a (S (S N)))) * pow rho N).
    { unfold G, C_ps_term.
      rewrite Cmod_mult, Cmod_npow, Cmod_C_of_R, (Rabs_pos_eq _ rho0), Cmod_ps_deriv_coef,
        Cmod_ps_deriv_coef.
      reflexivity. }
    rewrite sum_range_succ, eG.
    pose proof (Rmult_le_compat_l _ _ _ (Cmod_nonneg (a (S (S N))))
                  (C_pow_rem_bound w h rho hw hwh N)) as A.
    pose proof (Rlt_le_incl _ _ (INR_S_pos N)) as m0.
    assert (X0 : 0 ≤ INR (S N) * (Cmod (a (S (S N))) * ((Cmod h * Cmod h) * pow rho N))).
    { exact (Rmult_le_pos _ _ m0 (Rmult_le_pos _ _ (Cmod_nonneg _)
               (Rmult_le_pos _ _ hh (pow_le _ _ rho0)))). }
    assert (e : Cmod h * Cmod h
                * (sum_range G N + INR (S N) * ((1 + INR (S N)) * Cmod (a (S (S N)))) * pow rho N)
                = Cmod h * Cmod h * sum_range G N
                  + Cmod (a (S (S N))) * (INR (S N) * INR (S N) * (Cmod h * Cmod h) * pow rho N)
                  + INR (S N) * (Cmod (a (S (S N))) * ((Cmod h * Cmod h) * pow rho N)))
      by cring_paths.
    rewrite e. linarith.
Qed.

(** * 4. The theorem *)

(** Near [z] the first-order error is quadratic in [h], with a constant from
    the twice-derived series at a radius between [|z - c|] and [r]. *)
Lemma C_ps_quadratic `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (r : R) (hb : ps_bounded (fun k => Cmod (a k)) r)
  (c : C) (f f' : C -> C)
  (hf : forall z, Cmod (z - c) < r -> C_infinite_sum (C_ps_term a (z - c)) (f z))
  (hf' : forall z, Cmod (z - c) < r -> C_infinite_sum (C_ps_term (C_ps_deriv_coef a) (z - c)) (f' z))
  (z : C) (hz : Cmod (z - c) < r)
  : merely {K : R & {t : R & prod (0 < K) (prod (0 < t) (forall h, Cmod h < t ->
      Cmod (f (z + h) - f z - h * f' z) ≤ K * (Cmod h * Cmod h)))}}.
Proof.
  pose proof (Cmod_nonneg (z - c)) as w0.
  assert (t2 : 0 < r - Cmod (z - c)) by linarith.
  pose proof (Rhalf_pos _ t2) as t1. pose proof (Rhalf_pos _ t1) as t0.
  pose proof (Rhalf_sum (r - Cmod (z - c))) as s1. pose proof (Rhalf_sum ((r - Cmod (z - c)) / 2)) as s2.
  set (t := (r - Cmod (z - c)) / 2 / 2) in *.
  set (rho := Cmod (z - c) + t).
  assert (r2 : 0 < rho + t + t) by (unfold rho; linarith).
  assert (r3 : 0 < rho + t) by (unfold rho; linarith).
  assert (r1 : 0 < rho) by (unfold rho; linarith).
  assert (l2 : rho + t + t < r) by (unfold rho; linarith).
  pose proof (C_ps_deriv_bounded a r _ hb r2 l2) as b2.
  assert (l3 : rho + t < rho + t + t) by linarith.
  pose proof (C_ps_deriv_bounded _ _ _ b2 r3 l3) as b3.
  assert (l4 : Cmod (C_of_R rho) < rho + t).
  { rewrite Cmod_C_of_R, (Rabs_pos_eq _ (Rlt_le_incl _ _ r1)). linarith. }
  destruct (C_abel_abs _ _ _ b3 l4) as [s hs].
  pose proof (Rabs_pos s) as s0. pose proof (Rle_abs s) as s3.
  assert (K0 : 0 < Rabs s + 1) by (pose proof Rlt_0_1; linarith).
  apply tr. exists (Rabs s + 1), t.
  refine (K0, (t0, fun h hh => _)).
  assert (hw : Cmod (z - c) ≤ rho) by (unfold rho; linarith).
  assert (hwh : Cmod (z - c + h) ≤ rho).
  { pose proof (Cmod_triangle (z - c) h). unfold rho. linarith. }
  assert (ez : z + h - c = z - c + h) by cring_paths.
  assert (hzh : Cmod (z + h - c) < r).
  { rewrite ez. unfold rho in hwh. linarith. }
  pose proof (hf (z + h) hzh) as h1. rewrite ez in h1.
  pose proof (hf z hz) as h2. pose proof (hf' z hz) as h3.
  pose proof (C_cv_plus _ _ _ _ (C_cv_plus _ _ _ _ (C_cv_S _ _ h1) (C_cv_neg _ _ (C_cv_S _ _ h2)))
                (C_cv_neg _ _ (C_cv_scal h _ _ h3))) as L.
  refine (C_cv_Cmod_le _ _ _ L (fun N => _)).
  rewrite C_ps_partial_rem.
  refine (Rle_trans _ _ _ (C_ps_partial_bound a _ h rho hw hwh N) _).
  assert (hh2 : 0 ≤ Cmod h * Cmod h) by exact (Rmult_le_pos _ _ (Cmod_nonneg h) (Cmod_nonneg h)).
  assert (es : sum_range (fun n => Cmod (C_ps_term (C_ps_deriv_coef (C_ps_deriv_coef a)) (C_of_R rho) n)) N ≤ Rabs s + 1).
  { pose proof (sum_range_le_lim _ (fun k => Cmod_nonneg _) s hs N). pose proof Rlt_0_1. linarith. }
  pose proof (Rmult_le_compat_l _ _ _ hh2 es) as Q.
  refine (Rle_trans _ _ _ Q (Rle_rewrite_l _ (Rle_refl _))).
  cring_paths.
Qed.

Theorem C_ps_derivable `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (r : R) (hb : ps_bounded (fun k => Cmod (a k)) r)
  (c : C) (f f' : C -> C)
  (hf : forall z, Cmod (z - c) < r -> C_infinite_sum (C_ps_term a (z - c)) (f z))
  (hf' : forall z, Cmod (z - c) < r -> C_infinite_sum (C_ps_term (C_ps_deriv_coef a) (z - c)) (f' z))
  : holomorphic_on (Cdisc c r) f f'.
Proof.
  intros z hz eps heps.
  refine (Trunc_rec _ (C_ps_quadratic a r hb c f f' hf hf' z hz)).
  intros [K [t [hK [ht H]]]].
  exact (C_derivable_of_quadratic f z (f' z) K t hK ht H eps heps).
Qed.

(** * 5. The exponential *)

Lemma Cexp_deriv_coef `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) : C_ps_deriv_coef Cexp_coef k = Cexp_coef k.
Proof.
  unfold C_ps_deriv_coef, Cexp_coef. rewrite <- C_of_R_mult, exp_coef_deriv. reflexivity.
Qed.

Theorem C_derivable_pt_lim_Cexp `{lem : ExcludedMiddle} `{ua : Univalence}
  (z : C) : C_derivable_pt_lim Cexp z (Cexp z).
Proof.
  assert (e0 : forall w : C, w - 0 = w) by (intro w; cring_paths).
  assert (r0 : 0 < Cmod z + 1) by exact (Cmod_plus_1_pos z).
  refine (C_ps_derivable Cexp_coef (Cmod z + 1) (Cexp_bounded _ r0) 0 Cexp Cexp _ _ z _).
  - intros w _. rewrite e0. exact (Cexp_sum w).
  - intros w _. rewrite e0.
    refine (C_infinite_sum_ext _ _ _ (fun k => _) (Cexp_sum w)).
    unfold Cexp_term, C_ps_term. rewrite Cexp_deriv_coef. reflexivity.
  - unfold Cdisc. rewrite e0. pose proof Rlt_0_1. linarith.
Qed.

Corollary Cexp_entire `{lem : ExcludedMiddle} `{ua : Univalence}
  : holomorphic_on (fun _ => Unit) Cexp Cexp.
Proof. intros z _. exact (C_derivable_pt_lim_Cexp z). Qed.
