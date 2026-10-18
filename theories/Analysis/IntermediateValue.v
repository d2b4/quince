(** The intermediate value theorem: a function continuous on [a, b]
    takes every value between [f a] and [f b] at some point of
    [a, b]. The point is the least upper bound of the points of [a, b]
    where [f] is at most the value; continuity there rules out both
    strict inequalities. Completeness gives the point itself, not a
    mere existence, and no excluded middle is needed: the order of the
    axiomatic reals is decidable.

    Original; the supremum argument is the textbook proof, written
    fresh against Reals/Completeness. Rocq Stdlib's Rsqrt_def ([IVT],
    [IVT_cor]) gave the statement list only.

    Contents:
    1. Inequalities near a point
    2. The theorem at zero
    3. Any intermediate value; decreasing functions
    4. Examples

    Layer: Analysis.
    Dependencies: Reals Axioms, Ring, Order, Inequalities, Dist,
    Completeness; Analysis Sequences, Continuity, ExtremeValue;
    Hierarchy Operations, Notations; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order Inequalities MinMax Dist Completeness.
From Quince.Analysis Require Import Sequences FunctionLimits Continuity ExtremeValue.
Local Open Scope hierarchy_scope.

(** * 1. Inequalities near a point *)

Lemma Rdist_lt_of_le_left (x c d : R) : c - d < x -> x ≤ c -> 0 < d -> Rdist x c < d.
Proof.
  intros h1 h2 pd. apply (Rdist_lt_of_bounds _ _ _ h1).
  exact (Rle_lt_trans _ _ _ h2 (Rlt_plus_pos c d pd)).
Qed.

Lemma Rminus_half_lt (c d : R) : 0 < d -> c - d < c - d / 2.
Proof.
  intro pd. refine (Rlt_rewrite_r _ (Rlt_plus_pos (c - d) (d / 2) (Rhalf_pos d pd))).
  refine (ap (fun w => (c - w) + d / 2) (Rhalf_sum d)^ @ _). ring_paths.
Qed.

Lemma Rhalf_lt_self (d : R) : 0 < d -> d / 2 < d.
Proof. intro pd. exact (Rlt_rewrite_r (Rhalf_sum d) (Rlt_plus_pos _ _ (Rhalf_pos d pd))). Qed.

Lemma Rminus_self (x : R) : x - x = 0.
Proof. exact (Rplus_opp_r x). Qed.

Lemma Rminus_lt_self (c d : R) : 0 < d -> c - d < c.
Proof. intro pd. refine (Rlt_rewrite_r _ (Rlt_plus_pos (c - d) d pd)). ring_paths. Qed.

(** * 2. The theorem at zero *)

Theorem ivt_zero (f : R -> R) (a b : R) (hab : a ≤ b) (hc : continuous_on f a b)
  (fa : f a ≤ 0) (fb : 0 ≤ f b)
  : {c : R & ((a ≤ c) * (c ≤ b) * (f c = 0))%type}.
Proof.
  set (S := fun x => Build_HProp ((a ≤ x) * (x ≤ b) * (f x ≤ 0))%type).
  assert (Sa : S a) by exact ((Rle_refl a, hab), fa).
  assert (hb : bound S) by exact (tr (b; fun x sx => snd (fst sx))).
  destruct (completeness S hb (tr (a; Sa))) as [c [ub least]].
  pose proof (ub a Sa) as ac.
  pose proof (least b (fun x sx => snd (fst sx))) as cb.
  exists c. refine ((ac, cb), _).
  pose proof (continuity_pt_full f c (hc c ac cb)) as cc.
  destruct (Rlt_trichotomy (f c) 0) as [[neg | e] | pos]; [| exact e |].
  - refine (Empty_rec (Trunc_rec _ (cc (- f c) (Ropp_lt_0 _ neg)))).
    intros [d [pd hd]].
    assert (lcb : c < b).
    { destruct cb as [l | e]; [exact l |].
      destruct e. elim (Rlt_not_le _ _ neg fb). }
    set (t := Rmin b (c + d / 2)).
    assert (ct : c < t).
    { exact (Rmin_glb_lt _ _ _ lcb (Rlt_plus_pos c _ (Rhalf_pos d pd))). }
    refine (Rlt_not_le _ _ ct (ub t _)).
    refine ((Rle_trans _ _ _ ac (Rlt_le_incl _ _ ct), Rmin_l _ _), _).
    apply Rlt_le_incl.
    refine (Rlt_rewrite_r (Rplus_opp_r (f c)) (snd (Rdist_lt_bounds _ _ _ (hd t _)))).
    apply Rdist_lt_of_bounds.
    + exact (Rlt_trans _ _ _ (Rminus_lt_self c d pd) ct).
    + exact (Rle_lt_trans _ _ _ (Rmin_r _ _) (Rplus_lt_compat_l c _ _ (Rhalf_lt_self d pd))).
  - refine (Empty_rec (Trunc_rec _ (cc (f c) pos))). intros [d [pd hd]].
    refine (Rlt_not_le _ _ (Rminus_lt_self c (d / 2) (Rhalf_pos d pd)) (least _ _)).
    intros x [[ax xb] fx].
    destruct (Rle_lt_dec x (c - d / 2)) as [h | h]; [exact h |].
    refine (Empty_rec (Rlt_not_le _ _ _ fx)).
    refine (Rlt_rewrite_l (Rminus_self (f c)) (fst (Rdist_lt_bounds _ _ _ (hd x _)))).
    exact (Rdist_lt_of_le_left x c d (Rlt_trans _ _ _ (Rminus_half_lt c d pd) h)
             (ub x ((ax, xb), fx)) pd).
Qed.

(** * 3. Any intermediate value; decreasing functions *)

Lemma Rle_minus_0 (x y : R) : x ≤ y -> x - y ≤ 0.
Proof. intro h. exact (Rle_rewrite_r (Rminus_self y) (Rplus_le_compat_r _ _ (- y) h)). Qed.

Lemma Rminus_0_le (x y : R) : y ≤ x -> 0 ≤ x - y.
Proof. intro h. exact (Rle_rewrite_l (Rminus_self y) (Rplus_le_compat_r _ _ (- y) h)). Qed.

Lemma Rminus_eq_0 (x y : R) : x - y = 0 -> x = y.
Proof.
  intro e. refine (_ @ ap (fun w => w + y) e @ Rplus_0_l y). ring_paths.
Qed.

Theorem ivt_value (f : R -> R) (a b y : R) (hab : a ≤ b) (hc : continuous_on f a b)
  (fa : f a ≤ y) (fb : y ≤ f b)
  : {c : R & ((a ≤ c) * (c ≤ b) * (f c = y))%type}.
Proof.
  destruct (ivt_zero (fun x => f x - y) a b hab
              (fun x h1 h2 => continuity_pt_minus _ _ x (hc x h1 h2) (continuity_pt_const y x))
              (Rle_minus_0 _ _ fa) (Rminus_0_le _ _ fb)) as [c [hcab e]].
  exact (c; (hcab, Rminus_eq_0 _ _ e)).
Qed.

(** A decreasing crossing: [f a ≥ y ≥ f b]. *)
Theorem ivt_value_rev (f : R -> R) (a b y : R) (hab : a ≤ b) (hc : continuous_on f a b)
  (fa : y ≤ f a) (fb : f b ≤ y)
  : {c : R & ((a ≤ c) * (c ≤ b) * (f c = y))%type}.
Proof.
  destruct (ivt_value (fun x => - f x) a b (- y) hab
              (fun x h1 h2 => continuity_pt_opp _ x (hc x h1 h2))
              (Ropp_le_contravar _ _ fa) (Ropp_le_contravar _ _ fb)) as [c [hcab e]].
  exact (c; (hcab, (Ropp_involutive _)^ @ ap neg e @ Ropp_involutive y)).
Qed.

(** * 4. Examples *)

(** The identity crosses zero on [-1, 1] at zero. *)
Example ivt_zero_identity
  : (ivt_zero (fun x => x) (neg 1) 1
       (Rlt_le_incl _ _ (Rlt_trans _ _ _ (Ropp_0_lt _ Rlt_0_1) Rlt_0_1))
       (fun x _ _ => continuity_pt_id x)
       (Rlt_le_incl _ _ (Ropp_0_lt _ Rlt_0_1)) (Rlt_le_incl _ _ Rlt_0_1)).1 = 0 :> R.
Proof. lazymatch goal with |- (?r).1 = _ => exact (snd r.2) end. Qed.
