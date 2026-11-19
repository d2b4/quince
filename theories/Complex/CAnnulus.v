(** The open annulus around a centre: a ball around each of its points stays in
    it, the circles of radius between its bounds lie in it, and a map holomorphic
    on it has a continuous derivative there.

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), Theorem 8.3.5 (p. 129), read in
    the authors' PDF on the rendered page, for the annulus; the rest is
    this file's.

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Complex ComplexModulus.
From Quince.Complex Require Import CLimit CDerivative CCircle CWinding CAnalyticDeriv.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Definition Cannulus (c : C) (r1 r2 : R) (z : C) : Type
  := (r1 < Cmod (z - c)) * (Cmod (z - c) < r2).

Lemma Cannulus_ball (c z : C) (r1 r2 : R) (hz : Cannulus c r1 r2 z)
  : {rho : R & ((0 < rho) * (forall w, Cdisc z rho w -> Cannulus c r1 r2 w))%type}.
Proof.
  destruct hz as [z1 z2].
  assert (p1 : 0 < Cmod (z - c) - r1) by linarith.
  assert (p2 : 0 < r2 - Cmod (z - c)) by linarith.
  exists (Rmin (Cmod (z - c) - r1) (r2 - Cmod (z - c))).
  refine (Rmin_pos _ _ p1 p2, fun w hw => _).
  unfold Cdisc in hw.
  pose proof (Rmin_l (Cmod (z - c) - r1) (r2 - Cmod (z - c))) as m1.
  pose proof (Rmin_r (Cmod (z - c) - r1) (r2 - Cmod (z - c))) as m2.
  pose proof (Cmod_triang_inv (w - c) (z - c)) as t1.
  pose proof (Cmod_triang_inv (z - c) (w - c)) as t2.
  assert (e1 : w - c - (z - c) = w - z) by cring_paths.
  assert (e2 : z - c - (w - c) = - (w - z)) by cring_paths.
  rewrite e1 in t1. rewrite e2, Cmod_neg in t2.
  split; linarith.
Qed.

Section Annulus.


  Lemma Cannulus_circle (c : C) (r1 r2 r t : R) (h0 : 0 ≤ r) (h1 : r1 < r) (h2 : r < r2)
    : Cannulus c r1 r2 (Ccircle c r t).
  Proof.
    unfold Cannulus. rewrite (Ccircle_dist c r t h0). exact (h1, h2).
  Qed.

  (** A derivative on the annulus is continuous there. *)
  Lemma Cannulus_deriv_continuous (G G' : C -> C) (c : C) (R1 R2 : R)
    (hG : holomorphic_on (Cannulus c R1 R2) G G') (z : C) (hz : Cannulus c R1 R2 z)
    : C_continuous_at G' z.
  Proof.
    destruct (Cannulus_ball c z R1 R2 hz) as [rho [prho hb]].
    assert (e : z - z = 0) by cring_paths.
    assert (l : Cmod (z - z) < rho) by (rewrite e, Cmod_0; exact prho).
    destruct (holomorphic_deriv_at G G' z rho (fun w hw => hG w (hb w hw)) z l) as [m hm].
    exact (C_derivable_continuous _ _ _ hm).
  Qed.

End Annulus.

Example Cannulus_Ccircle_at_0 (c : C) (r : R) (hr : 0 < r)
  : Cannulus c 0 (r + 1) (c + C_of_R r).
Proof.
  rewrite <- Ccircle_at_0.
  refine (Cannulus_circle c 0 (r + 1) r 0 (Rlt_le_incl _ _ hr) hr _).
  pose proof Rlt_0_1. linarith.
Qed.

End Classical.
