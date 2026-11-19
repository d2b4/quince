(** The identity theorem on a disc: if [f] is holomorphic on a disc and vanishes at
    points [u n <> p] converging to a point [p] of the disc, then [f] is zero on the
    disc ([identity_disc]).

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), Theorem 8.2.2 (pp. 126-127), read in
    the authors' PDF on the rendered pages. Beck's is on a region: the points with
    [f] zero on a disc about them, and the points with [f] nonzero on a punctured disc
    about them, are disjoint open sets covering it, so connectedness finishes. Quince
    has no connectedness for subsets of [C], so this is on a disc only. Here a finite chain of balls of one radius runs
    along the segment from [p] to [z]; each ball's centre lies in the last ball, so
    zeros accumulate there and [C_ps_identity] gives the next ball. The radius is
    uniform since the segment stays at distance at most [m] from the centre.

    Contents:
    1. The segment stays in a smaller disc
    2. Zero on a ball about a limit of zeros
    3. A chain of balls along the segment
    4. The identity theorem

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Notations Field Power CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Pi Complex ComplexModulus ComplexCauchy ComplexSeries
  ComplexPowerSeries.
From Quince.Complex Require Import CDerivative CSeriesAlgebra CCircle CWinding CSegment CCoefficient
  CAnalytic CPsIdentity.
Local Open Scope hierarchy_scope.

(** * 1. The segment stays in a smaller disc *)

Lemma Csegment_dist `{lem : ExcludedMiddle} `{ua : Univalence}
  (p z c : C) (m s : R) (hp : Cmod (p - c) ≤ m) (hz : Cmod (z - c) ≤ m)
  (s0 : 0 ≤ s) (s1 : s ≤ 1)
  : Cmod (Csegment p z s - c) ≤ m.
Proof.
  assert (e : Csegment p z s - c = C_of_R (1 - s) * (p - c) + C_of_R s * (z - c)).
  { unfold Csegment. apply path_C; cbn; cring_paths. }
  assert (s2 : 0 ≤ 1 - s) by linarith.
  rewrite e.
  refine (Rle_trans _ _ _ (Cmod_triangle _ _) _).
  rewrite !Cmod_mult, !Cmod_C_of_R, (Rabs_right _ s0), (Rabs_right _ s2).
  pose proof (Rmult_le_compat_l _ _ _ s2 hp) as A.
  pose proof (Rmult_le_compat_l _ _ _ s0 hz) as B.
  assert (e2 : (1 - s) * m + s * m = m) by cring_paths.
  linarith.
Qed.

Lemma Csegment_step `{lem : ExcludedMiddle} `{ua : Univalence} (p z : C) (s t : R) (h : 0 ≤ s - t)
  : Cmod (Csegment p z s - Csegment p z t) = (s - t) * Cmod (z - p).
Proof.
  assert (e : Csegment p z s - Csegment p z t = C_of_R (s - t) * (z - p)).
  { unfold Csegment. apply path_C; cbn; cring_paths. }
  rewrite e, Cmod_mult, Cmod_C_of_R, (Rabs_right _ h). reflexivity.
Qed.

Section IdentityDisc.

  (** * 2. Zero on a ball about a limit of zeros *)

  Lemma identity_local `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (c : C) (R0 : R) (hf : holomorphic_on (Cdisc c R0) f f')
    (q : C) (rho : R) (hrho : 0 < rho) (hq : Cmod (q - c) + rho < R0) (v : nat -> C)
    (hv : C_cv v q) (hne : forall n, v n <> q) (hz : forall n, f (v n) = 0)
    (w : C) (hw : Cmod (w - q) < rho)
    : f w = 0.
  Proof.
    assert (hlt : rho < R0 - Cmod (q - c)) by linarith.
    assert (hf1 : holomorphic_on (Cdisc q (R0 - Cmod (q - c))) f f').
    { intros u hu. refine (hf u _). unfold Cdisc in *.
      pose proof (Cmod_triangle (u - q) (q - c)) as T.
      assert (e : u - q + (q - c) = u - c) by cring_paths.
      rewrite e in T. linarith. }
    assert (din : forall t, Cdisc q (R0 - Cmod (q - c)) (Ccircle q rho t)).
    { intro t. unfold Cdisc. rewrite (Ccircle_dist q rho t (Rlt_le_incl _ _ hrho)). exact hlt. }
    pose (cont := fun t (_ : 0 ≤ t) (_ : t ≤ 2 * pi)
                  => C_derivable_continuous _ _ _ (hf1 _ (din t))).
    pose (a := fun k => (Ccircle_coef f q rho hrho cont k).1).
    pose (ha := fun k => (Ccircle_coef f q rho hrho cont k).2).
    pose proof (holomorphic_analytic f f' q _ rho hrho hlt hf1 a ha) as Ha.
    refine (Trunc_rec _ (hv rho hrho)). intros [N HN].
    pose proof (C_ps_identity a rho q f Ha _ (C_cv_tail v q N hv) (fun n => hne _)
                  (fun n => HN _ (leq_add_l N n)) (fun n => hz _)) as Z.
    assert (T : forall k, C_ps_term a (w - q) (S k) = 0).
    { intro k. unfold C_ps_term. rewrite Z. cring_paths. }
    refine (C_infinite_sum_tail_zero _ _ T (Ha w hw) @ _).
    rewrite C_ps_term_0, Z. cring_paths.
  Qed.

  (** If [f] vanishes on the ball of radius [d] about [x], and [q] lies in that ball,
      then [f] vanishes on the ball of radius [d] about [q]. *)
  Lemma identity_next `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (c : C) (R0 : R) (hf : holomorphic_on (Cdisc c R0) f f')
    (d : R) (hd : 0 < d) (x q : C) (hq : Cmod (q - c) + d < R0) (hx : Cmod (q - x) < d)
    (B : forall w, Cmod (w - x) < d -> f w = 0)
    (w : C) (hw : Cmod (w - q) < d)
    : f w = 0.
  Proof.
    assert (he : 0 < d - Cmod (q - x)) by linarith.
    destruct (C_radial_seq q _ he) as [s [s0 [s1 hs]]].
    refine (identity_local f f' c R0 hf q d hd hq _ hs (fun n => C_radial_neq q _ (s0 n))
              (fun n => _) w hw).
    apply B.
    pose proof (Cmod_triangle (q + C_of_R (s n) - q) (q - x)) as T.
    assert (e : q + C_of_R (s n) - q + (q - x) = q + C_of_R (s n) - x) by cring_paths.
    rewrite e, (Cmod_radial q _ (s0 n)) in T.
    pose proof (s1 n). linarith.
  Qed.

  (** * 3. A chain of balls along the segment *)

  Lemma identity_chain `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (c : C) (R0 : R) (hf : holomorphic_on (Cdisc c R0) f f')
    (p z : C) (m d eta : R) (hp : Cmod (p - c) ≤ m) (hz : Cmod (z - c) ≤ m) (hd : 0 < d)
    (hm : m + d < R0) (he : 0 < eta) (hs : eta * Cmod (z - p) < d)
    (B : forall w, Cmod (w - p) < d -> f w = 0) (k : nat)
    : forall s, 0 ≤ s -> s ≤ 1 -> s ≤ INR k * eta
      -> forall w, Cmod (w - Csegment p z s) < d -> f w = 0.
  Proof.
    induction k as [| k IH]; intros s s0 s1 sk w hw.
    - assert (e : s = 0).
      { refine (Rle_antisym _ _ _ s0). refine (Rle_trans _ _ _ sk (Rle_of_eq _ _ _)).
        change (INR 0) with (0 : R). cring_paths. }
      apply B. rewrite e in hw.
      assert (e0 : Csegment p z 0 = p) by (unfold Csegment; apply path_C; cbn; cring_paths).
      rewrite e0 in hw. exact hw.
    - pose proof Rlt_0_1 as P1.
      pose proof (Rmax_l 0 (s - eta)) as M1. pose proof (Rmax_r 0 (s - eta)) as M2.
      pose proof (INR_nonneg k) as Nk.
      pose proof (Rmult_le_pos _ _ Nk (Rlt_le_incl _ _ he)) as Nk'.
      assert (t1 : Rmax 0 (s - eta) ≤ 1) by (apply Rmax_lub; linarith).
      assert (e : INR (S k) * eta = eta + INR k * eta).
      { change (INR (S k)) with (1 + INR k). cring_paths. }
      rewrite e in sk.
      assert (t2 : Rmax 0 (s - eta) ≤ INR k * eta) by (apply Rmax_lub; linarith).
      assert (t3 : Rmax 0 (s - eta) ≤ s) by (apply Rmax_lub; linarith).
      assert (d0 : 0 ≤ s - Rmax 0 (s - eta)) by linarith.
      assert (d1 : s - Rmax 0 (s - eta) ≤ eta) by linarith.
      pose proof (Cmod_nonneg (z - p)) as Nz.
      pose proof (Rmult_le_compat_r _ _ _ Nz d1) as K.
      assert (hx : Cmod (Csegment p z s - Csegment p z (Rmax 0 (s - eta))) < d).
      { rewrite (Csegment_step p z _ _ d0). linarith. }
      pose proof (Csegment_dist p z c m s hp hz s0 s1) as Dq.
      assert (hq : Cmod (Csegment p z s - c) + d < R0) by linarith.
      exact (identity_next f f' c R0 hf d hd _ _ hq hx (IH _ M1 t1 t2) w hw).
  Qed.

  (** * 4. The identity theorem *)

  (** Beck, Theorem 8.2.2, on a disc. *)
  Theorem identity_disc `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (c : C) (R0 : R) (hf : holomorphic_on (Cdisc c R0) f f')
    (p : C) (hp : Cdisc c R0 p) (u : nat -> C) (hu : C_cv u p) (hne : forall n, u n <> p)
    (hz : forall n, f (u n) = 0) (z : C) (hzd : Cdisc c R0 z)
    : f z = 0.
  Proof.
    unfold Cdisc in hp, hzd.
    pose proof (Rmax_l (Cmod (p - c)) (Cmod (z - c))) as M1.
    pose proof (Rmax_r (Cmod (p - c)) (Cmod (z - c))) as M2.
    pose proof (Rmax_lub_lt _ _ _ hp hzd) as Lm.
    set (m := Rmax (Cmod (p - c)) (Cmod (z - c))) in *.
    assert (P : 0 < R0 - m) by linarith.
    pose proof (Rhalf_pos _ P) as hd. pose proof (Rhalf_sum (R0 - m)) as hs.
    set (d := (R0 - m) / 2) in *.
    assert (hm : m + d < R0) by linarith.
    pose proof Rlt_0_1 as P1. pose proof (Cmod_nonneg (z - p)) as Nz.
    assert (Pz : 0 < Cmod (z - p) + 1) by linarith.
    assert (he : 0 < d / (Cmod (z - p) + 1)) by exact (Rdiv_pos _ _ hd Pz).
    assert (hs' : d / (Cmod (z - p) + 1) * Cmod (z - p) < d).
    { refine (Rmult_lt_reg_l _ _ _ Pz _).
      assert (e : (Cmod (z - p) + 1) * (d / (Cmod (z - p) + 1) * Cmod (z - p)) = d * Cmod (z - p))
        by cfield_lra.
      assert (e' : (Cmod (z - p) + 1) * d = d * Cmod (z - p) + d) by cring_paths.
      rewrite e, e'. linarith. }
    assert (B : forall w, Cmod (w - p) < d -> f w = 0).
    { intros w hw. refine (identity_local f f' c R0 hf p d hd _ u hu hne hz w hw). linarith. }
    refine (Trunc_rec _ (archimedes (1 / (d / (Cmod (z - p) + 1))))). intros [n Hn].
    pose proof (Rmult_lt_compat_r _ _ _ he Hn) as K.
    assert (e : 1 / (d / (Cmod (z - p) + 1)) * (d / (Cmod (z - p) + 1)) = 1) by cfield_lra.
    rewrite e in K.
    refine (identity_chain f f' c R0 hf p z m d _ M1 M2 hd hm he hs' B n 1 _ _ _ z _).
    - exact (Rlt_le_incl _ _ P1).
    - exact (Rle_refl 1).
    - exact (Rlt_le_incl _ _ K).
    - assert (e1 : Csegment p z 1 = z) by (unfold Csegment; apply path_C; cbn; cring_paths).
      rewrite e1, Cmod_sub_self. exact hd.
  Qed.
End IdentityDisc.

(** The zero map is zero, from zeros on any sequence. *)
Example identity_disc_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (c z : C) (R0 : R) (hz : Cdisc c R0 z)
  (u : nat -> C) (hu : C_cv u c) (hne : forall n, u n <> c)
  (hc : Cdisc c R0 c)
  : (fun _ : C => 0 : C) z = 0.
Proof.
  exact (identity_disc _ (fun _ => 0) c R0 (fun w _ => C_derivable_pt_lim_const 0 w) c hc u hu hne
           (fun _ => idpath) z hz).
Qed.
