(** Square roots in [C], by the explicit formula ([C_sqrt_exists]), with no
    [ExcludedMiddle] while [R] is [Reals/Axioms]: the sign of [Im w] is decidable
    there. On the cuts that decision, through [R_archimedean_field], takes
    [ExcludedMiddle].

    Original, following the formula the Kneser route in the concept map's hint
    names: [sqrt ((|w| + Re w) / 2)] and [sqrt ((|w| - Re w) / 2)], with the sign
    of [Im w] on the second.

    Contents:
    1. The two real parts
    2. The square root

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List Notations Monoid Ring Field CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt Complex ComplexModulus.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The two real parts *)

Lemma sqrt_parts_mult (a b r : R) (e : r * r = a * a + b * b) (h1 : 0 ≤ r + a) (h2 : 0 ≤ r - a)
    (hb : 0 ≤ b)
  : sqrt ((r + a) / 2) * sqrt ((r - a) / 2) = b / 2.
Proof.
  pose proof (Rinv_pos _ Rlt_0_2) as h.
  pose proof (Rmult_le_pos _ _ h1 (Rlt_le_incl _ _ h)) as p1.
  pose proof (Rmult_le_pos _ _ h2 (Rlt_le_incl _ _ h)) as p2.
  pose proof (Rmult_le_pos _ _ hb (Rlt_le_incl _ _ h)) as p3.
  rewrite <- (sqrt_mult_nonneg _ _ p1 p2).
  assert (X : (r + a) / 2 * ((r - a) / 2) = b / 2 * (b / 2)).
  { assert (Y : (r + a) / 2 * ((r - a) / 2) = (r * r - a * a) / 2 / 2) by cring_paths.
    rewrite Y, e. cring_paths. }
  rewrite X. exact (sqrt_square _ p3).
Qed.

Lemma sqrt_parts_diff (a r : R) (h1 : 0 ≤ r + a) (h2 : 0 ≤ r - a)
  : sqrt ((r + a) / 2) * sqrt ((r + a) / 2) - sqrt ((r - a) / 2) * sqrt ((r - a) / 2) = a.
Proof.
  pose proof (Rinv_pos _ Rlt_0_2) as h.
  rewrite (sqrt_sqrt _ (Rmult_le_pos _ _ h1 (Rlt_le_incl _ _ h))),
    (sqrt_sqrt _ (Rmult_le_pos _ _ h2 (Rlt_le_incl _ _ h))).
  cfield_paths. exact (Rlt_neq _ Rlt_0_2).
Qed.

Lemma sq_build (u v a b : R) (D : u * u - v * v = a) (M : u * v = b / 2)
  : Build_C u v * Build_C u v = Build_C a b.
Proof.
  apply path_C; cbn.
  - exact D.
  - assert (E : u * v + v * u = u * v + u * v) by cring_paths.
    rewrite E, M. cfield_paths. exact (Rlt_neq _ Rlt_0_2).
Qed.

(** * 2. The square root *)

Theorem C_sqrt_exists (w : C) : {z : C & z * z = w}.
Proof.
  pose proof (Rabs_le_bounds _ _ (Rabs_Re_le w)) as [b1 b2].
  assert (h1 : 0 ≤ Cmod w + Re w) by linarith.
  assert (h2 : 0 ≤ Cmod w - Re w) by linarith.
  assert (e : Cmod w * Cmod w = Re w * Re w + Im w * Im w)
    by exact (sqrt_sqrt _ (C_norm_sq_nonneg w)).
  pose proof (sqrt_parts_diff _ _ h1 h2) as D.
  assert (ew : Build_C (Re w) (Im w) = w) by (apply path_C; reflexivity).
  assert (pos : 0 ≤ Im w -> {z : C & z * z = w}).
  { intro m.
    pose proof (sqrt_parts_mult _ _ _ e h1 h2 m) as M.
    exact (_; sq_build _ _ _ _ D M @ ew). }
  destruct (Rlt_trichotomy (Im w) 0) as [[n | z] | p].
  - assert (m : 0 ≤ - Im w) by linarith.
    assert (e' : Cmod w * Cmod w = Re w * Re w + (- Im w) * (- Im w)) by (rewrite e; cring_paths).
    pose proof (sqrt_parts_mult _ _ _ e' h1 h2 m) as M.
    set (u := sqrt ((Cmod w + Re w) / 2)) in *.
    set (v := sqrt ((Cmod w - Re w) / 2)) in *.
    assert (D' : u * u - (- v) * (- v) = Re w) by (rewrite <- D; cring_paths).
    assert (M' : u * (- v) = Im w / 2).
    { assert (F : u * (- v) = - (u * v)) by cring_paths.
      rewrite F, M. cring_paths. }
    exact (_; sq_build _ _ _ _ D' M' @ ew).
  - exact (pos (inr z^)).
  - exact (pos (inl p)).
Qed.

End Classical.
