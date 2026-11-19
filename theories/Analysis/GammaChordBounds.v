(** Two bounds on [Γ] from its log-convexity, the first step of
    Gauss's formula ([Analysis/GaussFormula]). Artin's (2.3),
    [Γ (x + n) = rising x n · Γ x] ([gamma_ext_rising]), and
    [Γ (n + 1) = n!]. For [N > 0] and [x > 0], the chord of [log Γ] on
    [[N, N + 1 + x]] lies above [N + 1], so
    [Nˣ Γ (N + 1) ≤ Γ (N + 1 + x)] ([gamma_ext_lower]); for [x ≤ 1]
    the chord on [[N, N + 1]] lies above [N + x], so
    [Γ (N + x) ≤ Nˣ Γ N] ([gamma_ext_upper]).

    Original. E. Artin, The Gamma Function (transl. M. Butler, 1964):
    (2.3), p. 12, and the bounds of the proof of (2.7), pp. 14–15,
    taken about [N + 1] where Artin takes them about [n].

    Contents:
    1. Artin's (2.3) for [Γ]
    2. Two bounds from log-convexity

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Exp Ln Rpower TaylorPoly GammaReal LogConvexUnique
  ConvexFunction BohrMollerup RisingProduct.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

Section ChordBounds.

  (** * 1. Artin's (2.3) for [Γ] *)

  (** Artin's (2.3): [Γ (x + n) = x (x + 1) ⋯ (x + n - 1) Γ x]. *)
  Lemma gamma_ext_rising `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (hx : 0 < x) (n : nat)
    : gamma_ext (x + INR n) = rising x n * gamma_ext x.
  Proof.
    refine (rising_recurrence_on (fun y => 0 < y) _ gamma_ext gamma_ext_succ x hx n).
    intros y hy. cbn in hy |- *. linarith.
  Qed.

  Lemma gamma_ext_nat_succ `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : gamma_ext (INR n + 1) = Rfact n.
  Proof.
    pose proof (INR_nonneg n) as h.
    assert (hs : 0 < INR n + 1) by linarith.
    exact (gamma_ext_eq _ hs @ gamma_nat_succ n hs).
  Qed.

  (** * 2. Two bounds from log-convexity *)

  (** The chord on [[N, N + 1 + x]] lies above [N + 1]. *)
  Lemma gamma_ext_lower `{lem : ExcludedMiddle} `{ua : Univalence}
    (N x : R) (hN : 0 < N) (hx : 0 < x)
    : Rpower N x * gamma_ext (N + 1) ≤ gamma_ext (N + 1 + x).
  Proof.
    pose (lg := fun y => ln (gamma_ext y)).
    assert (conv : IsConvexOn (fun x => Build_HProp (0 < x)) lg)
      by exact (ln_log_convex gamma_ext gamma_ext_pos gamma_ext_log_convex).
    assert (rec : forall x : R, 0 < x -> lg (x + 1) = ln x + lg x)
      by exact (ln_recurrence gamma_ext gamma_ext_pos gamma_ext_succ).
    assert (hx1 : 0 < 1 + x) by linarith.
    assert (hb : 0 < N + 1 + x) by linarith.
    assert (ha : 0 < N + 1) by linarith.
    apply ln_le_inv;
      [exact (Rmult_lt_0_compat _ _ (Rpower_pos _ _) (gamma_ext_pos _ ha))
      | exact (gamma_ext_pos _ hb) |].
    rewrite (ln_mult _ _ (Rpower_pos _ _) (gamma_ext_pos _ ha)), ln_Rpower.
    set (y := / (1 + x)).
    assert (ey : (1 + x) * y = 1) by (unfold y; cfield_paths; exact (Rlt_neq _ hx1)).
    assert (hy : 0 < y) by exact (Rinv_pos _ hx1).
    assert (hl0 : 0 ≤ x * y) by exact (Rmult_le_pos x y (Rlt_le_incl _ _ hx) (Rlt_le_incl _ _ hy)).
    assert (hl1 : x * y ≤ 1)
      by (assert (e : x * y = 1 - y) by (rewrite <- ey; cring_paths); linarith).
    pose proof (conv N (N + 1 + x) (x * y) hN hb hl0 hl1) as c.
    assert (e1 : x * y * N + (1 - x * y) * (N + 1 + x) = N + 1)
      by (assert (e : x * y * N + (1 - x * y) * (N + 1 + x)
                       = N + 1 + x - (1 + x) * y * x) by cring_paths;
          rewrite e, ey; cring_paths).
    cbn in c. rewrite e1 in c. change (lg (N + 1) ≤ x * y * lg N + (1 - x * y) * lg (N + 1 + x)) in c.
    rewrite (rec N hN) in c.
    pose proof (Rmult_le_compat_l (1 + x) _ _ ltac:(linarith) c) as c'.
    assert (e2 : (1 + x) * (x * y * lg N + (1 - x * y) * lg (N + 1 + x))
                 = x * lg N + lg (N + 1 + x))
      by (assert (e : (1 + x) * (x * y * lg N + (1 - x * y) * lg (N + 1 + x))
                      = ((1 + x) * y) * (x * lg N - x * lg (N + 1 + x)) + (1 + x) * lg (N + 1 + x))
            by cring_paths;
          rewrite e, ey; cring_paths).
    rewrite e2 in c'.
    assert (e3 : (1 + x) * (ln N + lg N) = ln N + lg N + x * ln N + x * lg N) by cring_paths.
    rewrite e3 in c'. pose proof (rec N hN) as r. unfold lg in c', r. rewrite r. linarith.
  Qed.

  (** The chord on [[N, N + 1]] lies above [N + x]. *)
  Lemma gamma_ext_upper `{lem : ExcludedMiddle} `{ua : Univalence}
    (N x : R) (hN : 0 < N) (hx : 0 < x) (hx1 : x ≤ 1)
    : gamma_ext (N + x) ≤ Rpower N x * gamma_ext N.
  Proof.
    pose (lg := fun y => ln (gamma_ext y)).
    assert (conv : IsConvexOn (fun x => Build_HProp (0 < x)) lg)
      by exact (ln_log_convex gamma_ext gamma_ext_pos gamma_ext_log_convex).
    assert (rec : forall x : R, 0 < x -> lg (x + 1) = ln x + lg x)
      by exact (ln_recurrence gamma_ext gamma_ext_pos gamma_ext_succ).
    assert (ha : 0 < N + x) by linarith.
    apply ln_le_inv;
      [exact (gamma_ext_pos _ ha)
      | exact (Rmult_lt_0_compat _ _ (Rpower_pos _ _) (gamma_ext_pos _ hN)) |].
    rewrite (ln_mult _ _ (Rpower_pos _ _) (gamma_ext_pos _ hN)), ln_Rpower.
    pose proof (log_convex_upper lg conv rec N x hN hx hx1) as u. unfold lg in u. linarith.
  Qed.
End ChordBounds.
