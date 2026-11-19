(** Power series at any centre, uniformly convergent on closed discs.
    The power series [Σ a k (z - z0)ᵏ] at the centre [z0] is the series of
    Analysis/ComplexPowerSeries at [z - z0] ([C_ps_term_at]), so Abel's
    lemma and the radius of convergence carry over unchanged
    ([C_abel_abs_at], [C_radius_outside_at], [C_radius_inside_at]). On a
    closed disc [Cmod (z - z0) ≤ r] whose radius has
    [Σ Cmod (a k) rᵏ] convergent, the partial sums converge to the sum
    uniformly ([C_cvu], [C_ps_cvu_of_sum]), each term being at most
    [Cmod (a k) rᵏ] there (the Weierstrass M-test); so they do on the
    closed disc of each radius [r < ρ] when the terms [Cmod (a k) ρᵏ] are
    bounded ([C_ps_cvu]), and of each [r] below the radius of convergence
    under excluded middle ([C_radius_cvu]). When the terms are bounded at
    every radius, the radius of convergence being [∞], the series
    converges absolutely everywhere and uniformly on every closed disc
    ([C_ps_entire_abs], [C_ps_entire_cvu]), as the exponential series does.

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First
    Course in Complex Analysis, edition 1.6 (August 2025), Definition 7.4.1
    and Theorem 7.4.3 (p. 111), read in the authors' PDF on the rendered
    page: with Analysis/ComplexPowerSeries' (a) and (c) at the centre [0],
    this file gives (a) and (c) at any centre, (b), and the case
    [R = ∞]. As there, the radius is a real least upper bound of the
    [r ≥ 0] at which [Cmod (a k) rᵏ] is bounded, and (a) and (b) for it
    hold under excluded middle; without it they are stated for a radius
    [ρ] at which the terms are bounded. In (b) the radius [r] is taken
    [≥ 0], the disc being empty otherwise, and the series' sum is any
    function [f] that is its sum at each point of the disc. Beck et al.
    prove (b) by their Proposition 7.3.7, the M-test (p. 110); here its
    estimate is made in the proof.

    Contents:
    1. Power series at a centre
    2. Uniform convergence on closed discs
    3. Radius of convergence [∞]

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Dist Pow Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Series AbsoluteSeries Radius Complex ComplexModulus
  ComplexSeries ComplexPowerSeries ComplexExp.
Local Open Scope hierarchy_scope.

(** * 1. Power series at a centre *)

(** The [k]-th term [a k (z - z0)ᵏ] of the power series at [z0]. *)
Definition C_ps_term_at (a : nat -> C) (z0 z : C) (k : nat) : C := C_ps_term a (z - z0) k.

Example C_ps_term_at_zero (a : nat -> C) (z0 z : C) : C_ps_term_at a z0 z 0 = a 0%nat * 1.
Proof. reflexivity. Qed.

Theorem C_abel_abs_at `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C) (r : R) (z0 z : C)
  (hb : ps_bounded (fun k => Cmod (a k)) r) (hz : Cmod (z - z0) < r)
  : {s : R & infinite_sum (fun k => Cmod (C_ps_term_at a z0 z k)) s}.
Proof. exact (C_abel_abs a r (z - z0) hb hz). Qed.

Theorem C_radius_outside_at `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (rho : R) (h : is_radius (fun k => Cmod (a k)) rho)
  (z0 z : C) (hz : rho < Cmod (z - z0)) (l : C)
  : C_infinite_sum (C_ps_term_at a z0 z) l -> Empty.
Proof. exact (C_radius_outside a rho h (z - z0) hz l). Qed.

Theorem C_radius_inside_at `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C) (rho : R)
  (h : is_radius (fun k => Cmod (a k)) rho) (z0 z : C) (hz : Cmod (z - z0) < rho)
  : {s : R & infinite_sum (fun k => Cmod (C_ps_term_at a z0 z k)) s}.
Proof. exact (C_radius_inside a rho h (z - z0) hz). Qed.

(** * 2. Uniform convergence on closed discs *)

(** [fn n] converges to [f] uniformly on the points [z] with [D z]. *)
Definition C_cvu `{lem : ExcludedMiddle} `{ua : Univalence}
  (fn : nat -> C -> C) (f : C -> C) (D : C -> Type) : Type
  := forall eps : R, 0 < eps
     -> merely {N : nat & forall n z, (N <= n)%nat -> D z -> Cmod (fn n z - f z) < eps}.

Example C_cvu_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : C -> C) (D : C -> Type) : C_cvu (fun _ => f) f D.
Proof.
  intros eps he. apply tr. exists O. intros n z _ _.
  rewrite Cmod_sub_self. exact he.
Qed.

(** On the disc, each term is at most the term of the real series at [r]. *)
Lemma Cmod_ps_term_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (r : R) (w : C) (hw : Cmod w ≤ r) (k : nat)
  : Cmod (C_ps_term a w k) ≤ Rabs (Cmod (a k) * pow r k).
Proof.
  rewrite Cmod_ps_term. pose proof (Cmod_nonneg w) as h0. pose proof (Cmod_nonneg (a k)) as ha.
  rewrite (Rabs_pos_eq (Cmod (a k) * pow (Cmod w) k))
    by exact (Rmult_le_pos _ _ ha (pow_le _ _ h0)).
  rewrite (Rabs_pos_eq (Cmod (a k) * pow r k))
    by exact (Rmult_le_pos _ _ ha (pow_le _ _ (Rle_trans _ _ _ h0 hw))).
  exact (Rmult_le_compat_l _ _ _ ha (pow_incr _ _ k h0 hw)).
Qed.

(** A block of the complex partial sums is bounded by the same block of the
    real ones. *)
Lemma C_ps_block_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (r : R) (w : C) (hw : Cmod w ≤ r) (n d : nat)
  : Cmod (sum_range (C_ps_term a w) (d + n) - sum_range (C_ps_term a w) n)
    ≤ sum_range (fun k => Rabs (Cmod (a k) * pow r k)) (d + n)
      - sum_range (fun k => Rabs (Cmod (a k) * pow r k)) n.
Proof.
  induction d as [|d IH].
  - cbn [nat_add]. rewrite Cmod_sub_self. linarith.
  - change (Cmod (sum_range (C_ps_term a w) (d + n) + C_ps_term a w (d + n)%nat
                  - sum_range (C_ps_term a w) n)
      ≤ sum_range (fun k => Rabs (Cmod (a k) * pow r k)) (d + n)
        + Rabs (Cmod (a (d + n)%nat) * pow r (d + n)%nat)
        - sum_range (fun k => Rabs (Cmod (a k) * pow r k)) n).
    assert (e : forall x y z : C, x + y - z = (x - z) + y) by (intros; cring_paths).
    rewrite e.
    refine (Rle_trans _ _ _ (Cmod_triangle _ _) _).
    pose proof (Cmod_ps_term_le a r w hw (d + n)%nat). linarith.
Qed.

Theorem C_ps_cvu_of_sum `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C) (r s : R)
  (hs : infinite_sum (fun k => Rabs (Cmod (a k) * pow r k)) s) (z0 : C) (f : C -> C)
  (hf : forall z, Cmod (z - z0) ≤ r -> C_infinite_sum (C_ps_term_at a z0 z) (f z))
  : C_cvu (fun n z => Csum (C_ps_term_at a z0 z) n) f (fun z => Cmod (z - z0) ≤ r).
Proof.
  intros eps he.
  assert (he2 : 0 < eps / 2) by linarith.
  refine (Trunc_functor (-1) _ (hs (eps / 2) he2)). intros [N hN].
  exists N. intros n z hn hz.
  pose proof (hf z hz (eps / 2) he2) as hc. strip_truncations.
  destruct hc as [N' hN'].
  (* The partial sum at [N' + n] is near [f z]; the block from [n] to it is
     bounded by the real tail beyond [n], itself near [0]. *)
  pose proof (hN' (N' + n)%nat (leq_add_r N' n)) as H1.
  pose proof (hN n hn) as H2. unfold Rdist, sum_f_R0 in H2. rewrite Rabs_minus_sym in H2.
  pose proof (Rle_abs (s - sum_range (fun k => Rabs (Cmod (a k) * pow r k)) (S n))) as H3.
  pose proof (C_ps_block_le a r (z - z0) hz (S n) N') as H4.
  rewrite nat_add_succ_r in H4.
  pose proof (sum_range_le_lim _ (fun k => Rabs_pos _) s hs (S (N' + n))) as H5.
  unfold Csum, C_ps_term_at in H1 |- *.
  assert (e : forall x y w : C, x - w = - (y - x) + (y - w)) by (intros; cring_paths).
  rewrite (e _ (sum_range (C_ps_term a (z - z0)) (S (N' + n)))).
  refine (Rle_lt_trans _ _ _ (Cmod_triangle _ _) _). rewrite Cmod_neg.
  change (fun k => C_ps_term a (z - z0) k) with (C_ps_term a (z - z0)) in *.
  linarith.
Qed.

Theorem C_ps_cvu `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (rho r : R) (hb : ps_bounded (fun k => Cmod (a k)) rho)
  (hr0 : 0 ≤ r) (hr : r < rho) (z0 : C) (f : C -> C)
  (hf : forall z, Cmod (z - z0) ≤ r -> C_infinite_sum (C_ps_term_at a z0 z) (f z))
  : C_cvu (fun n z => Csum (C_ps_term_at a z0 z) n) f (fun z => Cmod (z - z0) ≤ r).
Proof.
  assert (h : Rabs r < rho) by (rewrite (Rabs_pos_eq r hr0); exact hr).
  destruct (abel_lemma _ rho r hb h) as [s hs].
  exact (C_ps_cvu_of_sum a r s hs z0 f hf).
Qed.

Theorem C_radius_cvu `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C) (rho : R)
  (h : is_radius (fun k => Cmod (a k)) rho) (r : R) (hr0 : 0 ≤ r) (hr : r < rho)
  (z0 : C) (f : C -> C)
  (hf : forall z, Cmod (z - z0) ≤ r -> C_infinite_sum (C_ps_term_at a z0 z) (f z))
  : C_cvu (fun n z => Csum (C_ps_term_at a z0 z) n) f (fun z => Cmod (z - z0) ≤ r).
Proof.
  assert (h' : Rabs r < rho) by (rewrite (Rabs_pos_eq r hr0); exact hr).
  destruct (radius_inside _ rho h r h') as [s hs].
  exact (C_ps_cvu_of_sum a r s hs z0 f hf).
Qed.

(** * 3. Radius of convergence [∞] *)

Theorem C_ps_entire_abs `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C)
  (hb : forall r, 0 < r -> ps_bounded (fun k => Cmod (a k)) r) (z0 z : C)
  : {s : R & infinite_sum (fun k => Cmod (C_ps_term_at a z0 z k)) s}.
Proof.
  pose proof (Cmod_nonneg (z - z0)).
  refine (C_abel_abs_at a (Cmod (z - z0) + 1) z0 z (hb _ _) _); linarith.
Qed.

Theorem C_ps_entire_cvu `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C)
  (hb : forall r, 0 < r -> ps_bounded (fun k => Cmod (a k)) r) (r : R) (hr0 : 0 ≤ r)
  (z0 : C) (f : C -> C)
  (hf : forall z, Cmod (z - z0) ≤ r -> C_infinite_sum (C_ps_term_at a z0 z) (f z))
  : C_cvu (fun n z => Csum (C_ps_term_at a z0 z) n) f (fun z => Cmod (z - z0) ≤ r).
Proof.
  refine (C_ps_cvu a (r + 1) r (hb _ _) hr0 _ z0 f hf); linarith.
Qed.

(** The exponential series, centred anywhere, converges uniformly on every
    closed disc. *)
Example Cexp_series_cvu `{lem : ExcludedMiddle} `{ua : Univalence}
  (r : R) (hr0 : 0 ≤ r) (z0 : C) (f : C -> C)
  (hf : forall z, Cmod (z - z0) ≤ r -> C_infinite_sum (C_ps_term_at Cexp_coef z0 z) (f z))
  : C_cvu (fun n z => Csum (C_ps_term_at Cexp_coef z0 z) n) f (fun z => Cmod (z - z0) ≤ r)
  := C_ps_entire_cvu Cexp_coef Cexp_bounded r hr0 z0 f hf.
