(** The identity theorem for a power series: if a power series about [c] vanishes
    at points [u n <> c] converging to [c], every coefficient is zero
    ([C_ps_identity]); so two power series with the same sum on a disc have the
    same coefficients ([C_ps_unique]).

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), proof of Theorem 8.2.1 (p. 126),
    read in the authors' PDF on the rendered page. Beck takes the first nonzero
    coefficient [c_m], so a case split on whether there is one, and divides by
    [(z - a)ᵐ]. Here one coefficient at a time: the first is zero by continuity of
    the sum at the centre, then the series is divided by [z - c] once and the
    argument repeats, so nothing is decided.

    Contents:
    1. A series with its first coefficient removed
    2. The first coefficient
    3. Every coefficient
    4. Uniqueness of the coefficients

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Notations Field DecField Power
  CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences PowLimit Radius Complex ComplexModulus ComplexCauchy
  ComplexSeries ComplexPowerSeries.
From Quince.Complex Require Import CLimit CDerivative CSeriesAlgebra CPowerDerivative CAnalyticDeriv.
Local Open Scope hierarchy_scope.

(** * 1. A series with its first coefficient removed *)

Lemma Csum_ps_shift `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C) (w : C) (n : nat)
  : Csum (C_ps_term a w) (S n) = a 0%nat + w * Csum (C_ps_term (fun j => a (S j)) w) n.
Proof.
  induction n as [| n IH].
  - rewrite Csum_S, !Csum_0. unfold C_ps_term. cbn [npow]. cring_paths.
  - rewrite Csum_S, IH, Csum_S. unfold C_ps_term. cbn [npow]. cring_paths.
Qed.

Lemma C_ps_shift_sum `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (w : C) (h0 : a 0%nat = 0) (hw : w <> 0)
  (h : C_infinite_sum (C_ps_term a w) 0)
  : C_infinite_sum (C_ps_term (fun j => a (S j)) w) 0.
Proof.
  intros eps he.
  pose proof (Cmod_pos w hw) as Pw.
  refine (Trunc_functor (-1) _ (h (Cmod w * eps) (Rmult_lt_0_compat _ _ Pw he))).
  intros [N HN]. exists N. intros n Hn.
  pose proof (HN (S n) (leq_succ_r Hn)) as K.
  rewrite Csum_ps_shift, h0 in K.
  assert (e : 0 + w * Csum (C_ps_term (fun j => a (S j)) w) n - 0
              = w * (Csum (C_ps_term (fun j => a (S j)) w) n - 0)) by cring_paths.
  rewrite e, Cmod_mult in K.
  exact (Rmult_lt_reg_l _ _ _ Pw K).
Qed.

Lemma C_ps_shift_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (r : R) (hr : 0 < r)
  (hb : ps_bounded (fun k => Cmod (a k)) r)
  : ps_bounded (fun k => Cmod (a (S k))) r.
Proof.
  refine (Trunc_functor (-1) _ hb). intros [M HM].
  exists (M / r). intro k.
  refine (Rmult_le_reg_l _ _ _ hr _).
  assert (e : r * (M / r) = M) by cfield_lra.
  rewrite e.
  refine (Rle_rewrite_l _ (HM (S k))).
  change (pow r (S k)) with (r * pow r k). cring_paths.
Qed.

(** * 2. The first coefficient *)

(** At the centre, a power series sums to its first coefficient. *)
Lemma C_ps_center `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (l : C) (h : C_infinite_sum (C_ps_term a 0) l) : l = a 0%nat.
Proof.
  refine (C_infinite_sum_tail_zero _ _ (fun k => _) h @ _).
  - unfold C_ps_term. cbn [npow]. cring_paths.
  - rewrite C_ps_term_0. cring_paths.
Qed.

Lemma C_ps_sum `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (r : R) (hb : ps_bounded (fun k => Cmod (a k)) r) (c : C)
  : {S : C -> C & forall z, Cmod (z - c) < r -> C_infinite_sum (C_ps_term a (z - c)) (S z)}.
Proof.
  exact (C_disc_values c r (fun z l => C_infinite_sum (C_ps_term a (z - c)) l)
           (fun z hz => C_abel a r (z - c) hb hz)).
Qed.

Lemma C_ps_first_coef `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C) (r : R) (hr : 0 < r)
  (hb : ps_bounded (fun k => Cmod (a k)) r) (c : C) (u : nat -> C) (hu : C_cv u c)
  (hne : forall n, u n <> c) (hz : forall n, C_infinite_sum (C_ps_term a (u n - c)) 0)
  : a 0%nat = 0.
Proof.
  destruct (C_ps_sum a r hb c) as [S hS].
  destruct (C_ps_deriv_sum a r hb c) as [D hD].
  assert (hc : Cmod (c - c) < r) by (rewrite Cmod_sub_self; exact hr).
  pose proof (C_derivable_continuous _ _ _ (C_ps_derivable a r hb c S D hS hD c hc)) as K.
  assert (e0 : c - c = (0 : C)) by cring_paths.
  assert (e : S c = a 0%nat).
  { pose proof (hS c hc) as Sc. rewrite e0 in Sc. exact (C_ps_center a _ Sc). }
  rewrite <- e. apply Cmod_lt_all_zero. intros eps he.
  refine (Trunc_rec _ (K eps he)). intros [d [d0 Hd]].
  refine (Trunc_rec _ (hu (Rmin d r) (Rmin_glb_lt _ _ _ d0 hr))). intros [N HN].
  pose proof (HN N (Nat.Core.leq_refl N)) as L.
  pose proof (Rmin_l d r) as L1. pose proof (Rmin_r d r) as L2.
  assert (Lr : Cmod (u N - c) < r) by linarith.
  assert (Ld : Cmod (u N - c) < d) by linarith.
  pose proof (C_infinite_sum_unique _ _ _ (hS _ Lr) (hz N)) as E.
  pose proof (Hd _ (hne N) Ld) as Q.
  rewrite E in Q.
  assert (e1 : 0 - S c = - S c) by cring_paths.
  rewrite e1, Cmod_neg in Q. exact Q.
Qed.

(** * 3. Every coefficient *)

Lemma C_ps_all_coef `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : C) (u : nat -> C) (hu : C_cv u c) (hne : forall n, u n <> c)
  (r : R) (hr : 0 < r) (k : nat)
  : forall a : nat -> C, ps_bounded (fun k => Cmod (a k)) r
    -> (forall n, C_infinite_sum (C_ps_term a (u n - c)) 0) -> a k = 0.
Proof.
  induction k as [| k IH]; intros a hb hz.
  - exact (C_ps_first_coef a r hr hb c u hu hne hz).
  - pose proof (C_ps_first_coef a r hr hb c u hu hne hz) as h0.
    exact (IH (fun j => a (S j)) (C_ps_shift_bounded a r hr hb)
             (fun n => C_ps_shift_sum a _ h0 (C_sub_neq _ _ (hne n)) (hz n))).
Qed.

Theorem C_ps_identity `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (r : R) (c : C) (f : C -> C)
  (hf : forall z, Cmod (z - c) < r -> C_infinite_sum (C_ps_term a (z - c)) (f z))
  (u : nat -> C) (hu : C_cv u c) (hne : forall n, u n <> c)
  (hin : forall n, Cmod (u n - c) < r) (hz : forall n, f (u n) = 0) (k : nat)
  : a k = 0.
Proof.
  refine (C_ps_all_coef c u hu hne _ (Cmod_pos _ (C_sub_neq _ _ (hne 0%nat))) k a
            (C_ps_cv_bounded a _ _ (hf _ (hin 0%nat))) (fun n => _)).
  rewrite <- (hz n). exact (hf _ (hin n)).
Qed.

(** * 4. Uniqueness of the coefficients *)

(** Positive radii converging to [0]: the points [c + s n] of a disc, off its
    centre, converge to the centre. *)
Lemma C_radial_seq `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) (r : R) (hr : 0 < r)
  : {s : nat -> R & prod (forall n, 0 < s n)
      (prod (forall n, s n < r) (C_cv (fun n => c + C_of_R (s n)) c))}.
Proof.
  pose proof Rlt_0_2 as P2. pose proof Rlt_0_1 as P1.
  assert (x0 : 0 < (1 / 2 : R)) by exact (Rdiv_pos _ _ P1 P2).
  assert (x1 : (1 / 2 : R) < 1) by (pose proof (Rhalf_sum 1); linarith).
  assert (P : forall n, 0 < pow (1 / 2) n) by (intro n; exact (pow_lt _ n x0)).
  assert (L : forall n, pow (1 / 2) (S n) < 1).
  { induction n as [| n IH].
    - change (pow (1 / 2) 1) with ((1 / 2 : R) * 1). pose proof (Rhalf_sum 1); linarith.
    - change (pow (1 / 2) (S (S n))) with ((1 / 2 : R) * pow (1 / 2) (S n)).
      pose proof (Rmult_lt_compat_l _ _ _ x0 IH) as K. refine (Rlt_trans _ _ _ K _).
      pose proof (Rhalf_sum 1); linarith. }
  exists (fun n => r * pow (1 / 2) (S n)). refine (_, (_, _)).
  - intro n. exact (Rmult_lt_0_compat _ _ hr (P (S n))).
  - intro n.
    pose proof (Rmult_lt_compat_l _ _ _ hr (L n)) as K.
    refine (Rlt_rewrite_r _ K). cring_paths.
  - intros eps he.
    refine (Trunc_functor (-1) _ (pow_lt_1_zero_pos _ x0 x1 (eps / r) (Rdiv_pos _ _ he hr))).
    intros [N HN]. exists N. intros n Hn.
    pose proof (HN (S n) (leq_succ_r Hn)) as K. unfold Rdist in K.
    pose proof (Rle_abs (pow (1 / 2) (S n) - 0)) as Q.
    pose proof (Rmult_lt_0_compat _ _ hr (P (S n))) as Q0.
    assert (e1 : c + C_of_R (r * pow (1 / 2) (S n)) - c = C_of_R (r * pow (1 / 2) (S n)))
      by cring_paths.
    rewrite e1, Cmod_C_of_R, (Rabs_right _ (Rlt_le_incl _ _ Q0)).
    assert (K' : pow (1 / 2) (S n) < eps / r) by linarith.
    pose proof (Rmult_lt_compat_l _ _ _ hr K') as K2.
    refine (Rlt_rewrite_r _ K2). cfield_lra.
Qed.

Lemma Cmod_radial `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : C) (s : R) (hs : 0 < s) : Cmod (c + C_of_R s - c) = s.
Proof.
  assert (e : c + C_of_R s - c = C_of_R s) by cring_paths.
  rewrite e, Cmod_C_of_R. exact (Rabs_right _ (Rlt_le_incl _ _ hs)).
Qed.

Lemma C_radial_neq `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : C) (s : R) (hs : 0 < s) : c + C_of_R s <> c.
Proof.
  intro p. pose proof (Cmod_radial c s hs) as Q.
  rewrite p, Cmod_sub_self in Q. rewrite <- Q in hs. exact (Rlt_irrefl _ hs).
Qed.

Lemma C_ps_term_sub `{lem : ExcludedMiddle} `{ua : Univalence} (a b : nat -> C) (z l m : C)
  (ha : C_infinite_sum (C_ps_term a z) l) (hb : C_infinite_sum (C_ps_term b z) m)
  : C_infinite_sum (C_ps_term (fun k => a k - b k) z) (l - m).
Proof.
  assert (E : forall n, Csum (C_ps_term a z) n + - Csum (C_ps_term b z) n
                        = Csum (C_ps_term (fun k => a k - b k) z) n).
  { induction n as [| n IH].
    - rewrite !Csum_0. unfold C_ps_term. cring_paths.
    - rewrite !Csum_S, <- IH. unfold C_ps_term. cring_paths. }
  exact (C_cv_ext _ _ _ E (C_cv_plus _ _ _ _ ha (C_cv_neg _ _ hb))).
Qed.

Theorem C_ps_unique `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : nat -> C) (r : R) (hr : 0 < r) (c : C) (f : C -> C)
  (ha : forall z, Cmod (z - c) < r -> C_infinite_sum (C_ps_term a (z - c)) (f z))
  (hb : forall z, Cmod (z - c) < r -> C_infinite_sum (C_ps_term b (z - c)) (f z))
  (k : nat)
  : a k = b k.
Proof.
  destruct (C_radial_seq c r hr) as [s [s0 [s1 hu]]].
  assert (H : forall z, Cmod (z - c) < r
              -> C_infinite_sum (C_ps_term (fun j => a j - b j) (z - c)) ((fun _ => 0) z)).
  { intros z hz.
    assert (e : (0 : C) = f z - f z) by cring_paths.
    cbn beta. rewrite e. exact (C_ps_term_sub a b _ _ _ (ha z hz) (hb z hz)). }
  assert (hin : forall n, Cmod (c + C_of_R (s n) - c) < r).
  { intro n. rewrite (Cmod_radial c _ (s0 n)). exact (s1 n). }
  pose proof (C_ps_identity (fun j => a j - b j) r c (fun _ => 0) H _ hu
                (fun n => C_radial_neq c _ (s0 n)) hin (fun _ => idpath) k) as Z.
  transitivity (a k - b k + b k); [cring_paths |].
  cbn beta in Z. rewrite Z. cring_paths.
Qed.

(** A series about [0] sums at [0] to its first coefficient. *)
Example C_ps_center_const `{lem : ExcludedMiddle} `{ua : Univalence} (a : C) (l : C)
  (h : C_infinite_sum (C_ps_term (fun _ => a) 0) l) : l = a.
Proof. exact (C_ps_center _ l h). Qed.
