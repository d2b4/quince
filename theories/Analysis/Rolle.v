(** Rolle's theorem. The derivative vanishes at an interior local
    maximum or minimum: near 0 the difference quotient is at most 0 on
    one side and at least 0 on the other. A function constant near a
    point has derivative 0 there. On [a, b], a function continuous on
    the interval, derivable inside it and equal at the ends has a point
    inside where its derivative is 0: its maximum or minimum is attained
    inside, or both are attained at the ends and it is constant.

    Original. The statements follow Rocq Stdlib's Rolle.v and
    Ranalysis1.v ([deriv_maximum], [deriv_minimum], [Rolle]) with the
    truncated existential in place of Stdlib's [exists]; nothing is
    copied.

    Contents:
    1. Points near an interior point
    2. Local extrema
    3. Rolle's theorem

    Layer: Analysis.
    Dependencies: Reals Axioms, Ring, Order, Inequalities, MinMax, Abs,
    Dist; Analysis Sequences, FunctionLimits, Continuity, Derivatives,
    IntervalCover, ExtremeValue; Hierarchy Operations, Notations,
    OrderedRing; Numbers Linarith; HoTT Basics, Types, Truncations,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities MinMax Abs Dist.
From Quince.Analysis Require Import Sequences FunctionLimits Continuity Derivatives IntervalCover
  ExtremeValue.
From Quince.Numbers Require Import Linarith.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. Points near an interior point *)

Lemma Rhalf_lt (m : R) : 0 < m -> m / 2 < m.
Proof. intro. linarith. Qed.

Lemma dist_interior (a b x y : R) : Rdist y x < Rmin (x - a) (b - x) -> prod (a < y) (y < b).
Proof.
  intro h. destruct (Rdist_lt_bounds _ _ _ h) as [l u]. split.
  - refine (Rle_lt_trans _ _ _ _ l).
    refine (Rle_rewrite_l _ (Rplus_le_compat_l x _ _ (Ropp_le_contravar _ _ (Rmin_l _ _)))).
    ring_paths.
  - refine (Rlt_le_trans _ _ _ u _).
    refine (Rle_rewrite_r _ (Rplus_le_compat_l x _ _ (Rmin_r _ _))). ring_paths.
Qed.

Lemma Rdist_shift (c h : R) : Rdist (c + h) c = Rdist h 0.
Proof. unfold Rdist. apply ap. ring_paths. Qed.

(** * 2. Local extrema *)

Lemma deriv_local_max (f : R -> R) (c l d : R) (Hd : derivable_pt_lim f c l) (pd : 0 < d)
  (hm : forall y, Rdist y c < d -> f y ≤ f c) : l = 0.
Proof.
  apply Rle_antisym.
  - destruct (Rle_lt_dec l 0) as [h | h]; [exact h |].
    refine (Trunc_rec _ (Hd l h)). intros [d1 [pd1 H1]].
    set (m := Rmin d1 d). pose proof (Rmin_pos _ _ pd1 pd) as pm. pose proof (Rhalf_pos m pm) as pk.
    pose proof (Rlt_rewrite_l (Rabs_pos_eq _ (Rlt_le_incl _ _ pk))^ (Rhalf_lt m pm)) as km.
    pose proof (Rlt_rewrite_l (Rdist_0_r (m / 2))^ km) as km'.
    destruct (Rdist_lt_bounds _ _ _ (H1 (m / 2) (Rlt_neq _ pk) (Rlt_le_trans _ _ _ km' (Rmin_l _ _))))
      as [q _].
    pose proof (hm (c + m / 2) (Rlt_rewrite_l (Rdist_shift c _)^ (Rlt_le_trans _ _ _ km' (Rmin_r _ _))))
      as fm.
    refine (Empty_rec (Rlt_not_le _ _ (Rlt_rewrite_l (_ : l - l = 0) q) _)); [ring_paths |].
    refine (Rle_rewrite_r (_ : 0 * / (m / 2) = 0)
              (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ pk)) _)); [ring_paths |].
    refine (Rle_rewrite_r _ (Rplus_le_compat_r _ _ (- f c) fm)). ring_paths.
  - destruct (Rle_lt_dec 0 l) as [h | h]; [exact h |].
    pose proof (Rlt_rewrite_l Ropp_0 (Ropp_lt_contravar _ _ h)) as nl.
    refine (Trunc_rec _ (Hd (- l) nl)). intros [d1 [pd1 H1]].
    set (m := Rmin d1 d). pose proof (Rmin_pos _ _ pd1 pd) as pm. pose proof (Rhalf_pos m pm) as pk.
    pose proof (Rlt_rewrite_l (Rabs_Ropp (m / 2) @ Rabs_pos_eq _ (Rlt_le_incl _ _ pk))^ (Rhalf_lt m pm))
      as km.
    pose proof (Rlt_rewrite_l (Rdist_0_r (- (m / 2)))^ km) as km'.
    assert (nz : - (m / 2) <> 0).
    { intro e. exact (Rlt_neq _ pk ((Ropp_involutive _)^ @ ap neg e @ Ropp_0)). }
    destruct (Rdist_lt_bounds _ _ _ (H1 (- (m / 2)) nz (Rlt_le_trans _ _ _ km' (Rmin_l _ _))))
      as [_ q].
    pose proof (hm (c + - (m / 2)) (Rlt_rewrite_l (Rdist_shift c _)^ (Rlt_le_trans _ _ _ km' (Rmin_r _ _))))
      as fm.
    refine (Empty_rec (Rlt_not_le _ _ (Rlt_rewrite_r (_ : l + - l = 0) q) _)); [ring_paths |].
    assert (e : (f (c + - (m / 2)) - f c) / - (m / 2) = (f c - f (c + - (m / 2))) * / (m / 2)).
    { field_paths. split; [exact (Rlt_Req_neq' _ Rlt_0_2) | split].
      - exact (Rlt_Req_neq' _ pm).
      - intro k. apply (Rlt_Req_neq' _ pm). apply paths_Req. exact (Ropp_eq_0 _ (Req_paths _ _ k)). }
    rewrite e. refine (Rmult_le_pos _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ pk))).
    refine (Rle_rewrite_l _ (Rplus_le_compat_r _ _ (- f (c + - (m / 2))) fm)). ring_paths.
Qed.

Lemma deriv_local_min (f : R -> R) (c l d : R) (Hd : derivable_pt_lim f c l) (pd : 0 < d)
  (hm : forall y, Rdist y c < d -> f c ≤ f y) : l = 0.
Proof.
  pose proof (deriv_local_max (fun x => - f x) c (- l) d (derivable_pt_lim_opp f c l Hd) pd
                (fun y hy => Ropp_le_contravar _ _ (hm y hy))) as e.
  exact ((Ropp_involutive l)^ @ ap neg e @ Ropp_0).
Qed.

Lemma deriv_locally_const (f : R -> R) (c d : R) (pd : 0 < d)
  (hk : forall y, Rdist y c < d -> f y = f c) : derivable_pt_lim f c 0.
Proof.
  intros eps he. apply tr. exists d. refine (pd, fun h _ hh => _).
  rewrite (hk (c + h) (Rlt_rewrite_l (Rdist_shift c h)^ hh)).
  refine (Rlt_rewrite_l ((Rdist_eq 0)^ @ ap (fun w => Rdist w 0) _) he). ring_paths.
Qed.

(** * 3. Rolle's theorem *)

Lemma interval_cases (a b x : R) : a ≤ x -> x ≤ b -> (prod (a < x) (x < b)) + ((x = a) + (x = b)).
Proof.
  intros h1 h2. destruct (Rle_lt_dec x a) as [l | l]; [exact (inr (inl (Rle_antisym _ _ l h1))) |].
  destruct (Rle_lt_dec b x) as [g | g]; [exact (inr (inr (Rle_antisym _ _ h2 g))) |].
  exact (inl (l, g)).
Qed.

Theorem Rolle `{ExcludedMiddle} (f : R -> R) (a b : R) (hab : a < b) (hc : continuous_on f a b)
  (pr : forall x, a < x -> x < b -> {l : R & derivable_pt_lim f x l}) (e : f a = f b)
  : merely {c : R & prod (prod (a < c) (c < b)) (derivable_pt_lim f c 0)}.
Proof.
  pose proof (Rlt_le_incl _ _ hab) as hab'.
  refine (Trunc_rec _ (continuity_ab_maj f a b hab' hc)). intros [xM [[h1 h2] hM]].
  refine (Trunc_rec _ (continuity_ab_min f a b hab' hc)). intros [xm [[g1 g2] hm]].
  assert (local : forall x, a < x -> x < b
                  -> prod (0 < Rmin (x - a) (b - x))
                       (forall y, Rdist y x < Rmin (x - a) (b - x) -> prod (a ≤ y) (y ≤ b))).
  { intros x p q. refine (Rmin_pos _ _ (Rlt_minus_pos _ _ p) (Rlt_minus_pos _ _ q), fun y hy => _).
    destruct (dist_interior a b x y hy) as [u v]. exact (Rlt_le_incl _ _ u, Rlt_le_incl _ _ v). }
  destruct (interval_cases a b xM h1 h2) as [[p q] | eM].
  { destruct (local xM p q) as [pd hy]. destruct (pr xM p q) as [l Hd].
    apply tr. exists xM. refine ((p, q), transport (derivable_pt_lim f xM)
                                      (deriv_local_max f xM l _ Hd pd _) Hd).
    intros y d. exact (hM y (fst (hy y d)) (snd (hy y d))). }
  destruct (interval_cases a b xm g1 g2) as [[p q] | em].
  { destruct (local xm p q) as [pd hy]. destruct (pr xm p q) as [l Hd].
    apply tr. exists xm. refine ((p, q), transport (derivable_pt_lim f xm)
                                      (deriv_local_min f xm l _ Hd pd _) Hd).
    intros y d. exact (hm y (fst (hy y d)) (snd (hy y d))). }
  assert (endval : forall x, (x = a) + (x = b) -> f x = f a).
  { intros x [k | k]; destruct k^; [reflexivity | exact e^]. }
  assert (const : forall y, a ≤ y -> y ≤ b -> f y = f a).
  { intros y k1 k2. apply Rle_antisym.
    - exact (Rle_rewrite_r (endval xM eM) (hM y k1 k2)).
    - exact (Rle_rewrite_l (endval xm em) (hm y k1 k2)). }
  set (c := a + (b - a) / 2).
  pose proof (Rhalf_pos _ (Rlt_minus_pos _ _ hab)) as ph.
  assert (ac : a < c) by exact (Rlt_plus_pos a _ ph).
  assert (cb : c < b).
  { refine (Rlt_rewrite_l (Rhalf_mid b a)^ _).
    refine (Rlt_rewrite_r _ (Rlt_plus_pos (b - (b - a) / 2) _ ph)). ring_paths. }
  destruct (local c ac cb) as [pd hy].
  apply tr. exists c. refine ((ac, cb), deriv_locally_const f c _ pd (fun y d => _)).
  exact (const y (fst (hy y d)) (snd (hy y d)) @ (const c (Rlt_le_incl _ _ ac) (Rlt_le_incl _ _ cb))^).
Qed.
