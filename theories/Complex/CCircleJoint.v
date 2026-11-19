(** The circle [c + s (cos t + i sin t)] as a map of its radius [s] and its
    parameter [t]: its derivative in [s], and the joint continuity of a
    continuous map after it, which differentiating under the integral asks.

    Original; no source, as a step of Complex/CCircleRadius.

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived MinMax Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Derivatives ParamContinuity JointContinuity
  TrigSeries TrigDerivative Complex ComplexModulus.
From Quince.Complex Require Import CLimit CPath CSegment CCircle.
Local Open Scope hierarchy_scope.

Lemma Ccircle_radius_deriv `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) (s t : R)
  : path_deriv (fun r => Ccircle c r t) s (Build_C (cos t) (sin t)).
Proof. exact (path_deriv_line c _ s). Qed.

Lemma Ccircle'_unit `{lem : ExcludedMiddle} `{ua : Univalence} (r t : R)
  : Ccircle' r t = C_of_R r * Ci * Build_C (cos t) (sin t).
Proof. apply path_C; cbn; cring_paths. Qed.

(** A map continuous at the value of a jointly continuous [k] is jointly
    continuous after it. *)
Lemma cont2_C_comp `{lem : ExcludedMiddle} `{ua : Univalence}
  (H : C -> C) (k : R -> R -> C) (t0 x0 : R)
  (hre : cont2_at (fun t x => Re (k t x)) t0 x0)
  (him : cont2_at (fun t x => Im (k t x)) t0 x0)
  (hH : C_continuous_at H (k t0 x0)) (eps : R) (he : 0 < eps)
  : merely {r : R & prod (0 < r) (forall t x, Rdist t t0 < r -> Rdist x x0 < r
      -> Cmod (H (k t x) - H (k t0 x0)) < eps)}.
Proof.
  refine (Trunc_rec _ (hH eps he)). intros [d [pd hd]].
  pose proof (Rhalf_pos _ pd) as pd2.
  refine (Trunc_rec _ (hre _ pd2)). intros [r1 [p1 h1]].
  refine (Trunc_rec _ (him _ pd2)). intros [r2 [p2 h2]].
  apply tr. exists (Rmin r1 r2). refine (Rmin_pos _ _ p1 p2, fun t x ht hx => _).
  pose proof (Rmin_l r1 r2) as m1. pose proof (Rmin_r r1 r2) as m2.
  destruct (C_decpaths (k t x) (k t0 x0)) as [e | n].
  - rewrite e.
    assert (z : H (k t0 x0) - H (k t0 x0) = 0) by cring_paths.
    rewrite z, Cmod_0. exact he.
  - refine (hd _ n _).
    pose proof (Cmod_le_parts (k t x - k t0 x0)) as P.
    pose proof (h1 t x (Rlt_le_trans _ _ _ ht m1) (Rlt_le_trans _ _ _ hx m1)) as Q1.
    pose proof (h2 t x (Rlt_le_trans _ _ _ ht m2) (Rlt_le_trans _ _ _ hx m2)) as Q2.
    unfold Rdist in Q1, Q2.
    change (Rabs (Re (k t x) - Re (k t0 x0)) < d / 2) in Q1.
    change (Rabs (Im (k t x) - Im (k t0 x0)) < d / 2) in Q2.
    change (Cmod (k t x - k t0 x0) ≤ Rabs (Re (k t x) - Re (k t0 x0))
                                      + Rabs (Im (k t x) - Im (k t0 x0))) in P.
    linarith.
Qed.

Section Joint.

  Lemma cont2_sin `{lem : ExcludedMiddle} `{ua : Univalence}
    (t0 x0 : R) : cont2_at (fun _ x => sin x) t0 x0.
  Proof.
    refine (cont2_comp sin (fun _ x => x) t0 x0 (cont2_snd t0 x0) _).
    exact (derivable_continuous_pt _ _ _ (derivable_pt_lim_sin x0)).
  Qed.

  Lemma cont2_cos `{lem : ExcludedMiddle} `{ua : Univalence}
    (t0 x0 : R) : cont2_at (fun _ x => cos x) t0 x0.
  Proof.
    refine (cont2_comp cos (fun _ x => x) t0 x0 (cont2_snd t0 x0) _).
    exact (derivable_continuous_pt _ _ _ (derivable_pt_lim_cos x0)).
  Qed.

  Lemma cont2_Ccircle_Re `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) (t0 x0 : R)
    : cont2_at (fun s x => Re (Ccircle c s x)) t0 x0.
  Proof.
    refine (cont2_plus _ _ t0 x0 (cont2_const _ t0 x0) _).
    refine (cont2_plus _ _ t0 x0 (cont2_mult _ _ t0 x0 (cont2_fst t0 x0) (cont2_cos t0 x0)) _).
    refine (cont2_opp _ t0 x0 (cont2_mult _ _ t0 x0 (cont2_const _ t0 x0) (cont2_sin t0 x0))).
  Qed.

  Lemma cont2_Ccircle_Im `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) (t0 x0 : R)
    : cont2_at (fun s x => Im (Ccircle c s x)) t0 x0.
  Proof.
    refine (cont2_plus _ _ t0 x0 (cont2_const _ t0 x0) _).
    refine (cont2_plus _ _ t0 x0 (cont2_mult _ _ t0 x0 (cont2_fst t0 x0) (cont2_sin t0 x0)) _).
    exact (cont2_mult _ _ t0 x0 (cont2_const _ t0 x0) (cont2_cos t0 x0)).
  Qed.

  (** The real part of [K (c + s u x) * u x] is jointly continuous. *)
  Lemma cont2_radial_Re `{lem : ExcludedMiddle} `{ua : Univalence} (K : C -> C) (c : C) (s0 x0 : R)
    (hK : C_continuous_at K (Ccircle c s0 x0))
    : cont2_at (fun s x => Re (K (Ccircle c s x) * Build_C (cos x) (sin x))) s0 x0.
  Proof.
    assert (hre : cont2_at (fun s x => Re (K (Ccircle c s x))) s0 x0).
    { intros eps he.
      refine (Trunc_functor (-1) _ (cont2_C_comp K (Ccircle c) s0 x0 (cont2_Ccircle_Re c s0 x0)
                (cont2_Ccircle_Im c s0 x0) hK eps he)).
      intros [r [p h]]. exists r. refine (p, fun t x ht hx => _).
      exact (Rle_lt_trans _ _ _ (Rabs_Re_le _) (h t x ht hx)). }
    assert (him : cont2_at (fun s x => Im (K (Ccircle c s x))) s0 x0).
    { intros eps he.
      refine (Trunc_functor (-1) _ (cont2_C_comp K (Ccircle c) s0 x0 (cont2_Ccircle_Re c s0 x0)
                (cont2_Ccircle_Im c s0 x0) hK eps he)).
      intros [r [p h]]. exists r. refine (p, fun t x ht hx => _).
      exact (Rle_lt_trans _ _ _ (Rabs_Im_le _) (h t x ht hx)). }
    refine (cont2_plus _ _ s0 x0 (cont2_mult _ _ s0 x0 hre (cont2_cos s0 x0)) _).
    exact (cont2_opp _ s0 x0 (cont2_mult _ _ s0 x0 him (cont2_sin s0 x0))).
  Qed.

End Joint.
