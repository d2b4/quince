(** Functions of period [2π] on [R]. Every point is moved into [[-π, π]] by a multiple
    of the period, so a continuous periodic function is bounded and uniformly continuous
    on [R].

    Original over [Analysis/UniformContinuity]. These
    are the first steps of the proof of Theorem 174 in C. Rodriguez's MIT 18.102 lecture
    notes by A. Lin (Spring 2021), p. 85, read on the rendered page.

    Contents:
    1. Periodic functions
    2. Bounded and uniformly continuous
    3. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import NatRound Continuity Pi ExtremeValue UniformContinuity.

Local Open Scope hierarchy_scope.

(** * 1. Periodic functions *)

Definition periodic `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) : Type := forall x, f (x + 2 * pi) = f x.

Lemma periodic_INR `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : R -> R) (hp : periodic g) (k : nat) (w : R)
  : g (w + INR k * (2 * pi)) = g w.
Proof.
  induction k as [| k IH].
  - apply ap. cbn. cring_paths.
  - assert (e : w + INR (S k) * (2 * pi) = w + INR k * (2 * pi) + 2 * pi) by (cbn; cring_paths).
    rewrite e, (hp _). exact IH.
Qed.

Lemma periodic_neg_INR `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : R -> R) (hp : periodic g) (k : nat) (w : R)
  : g (w + - (INR k * (2 * pi))) = g w.
Proof.
  refine ((periodic_INR g hp k _)^ @ ap g _). cring_paths.
Qed.

Lemma periodic_reflect `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : R -> R) (hp : periodic g) (x : R) : periodic (fun t => g (x - t)).
Proof.
  intros t. refine ((hp _)^ @ ap g _). cring_paths.
Qed.

Lemma periodic_mult `{lem : ExcludedMiddle} `{ua : Univalence}
    (g h : R -> R) (hg : periodic g) (hh : periodic h)
  : periodic (fun t => g t * h t).
Proof.
  intros t. cbn beta. rewrite (hg t), (hh t). reflexivity.
Qed.

(** Every point is moved into [[-π, π]] by a multiple of the period. *)
Lemma period_reduce_nat `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
  : {m : nat & {n : nat & prod (- pi ≤ x + INR m * (2 * pi) - INR n * (2 * pi))
       (x + INR m * (2 * pi) - INR n * (2 * pi) ≤ pi)}}.
Proof.
  pose proof two_pi_pos as h2.
  pose proof pi_pos as hpi.
  pose (y := (x + pi) / (2 * pi)).
  assert (ey : y * (2 * pi) = x + pi).
  { unfold y. pose proof Rlt_0_2. cfield_lra. }
  assert (e0 : INR 0 * (2 * pi) = 0) by (cbn; cring_paths).
  destruct (Rle_lt_dec 0 y) as [l | l].
  - pose proof (floor_nat_le y l) as a.
    pose proof (floor_nat_lt y) as b.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ h2) a) as a'.
    pose proof (Rmult_lt_compat_r _ _ _ h2 b) as b'.
    rewrite ey in a', b'.
    refine (0%nat; (floor_nat y; (_, _))); rewrite e0; linarith.
  - pose (z := - y).
    assert (lz : 0 ≤ z) by (unfold z; linarith).
    pose proof (floor_nat_le z lz) as a.
    pose proof (floor_nat_lt z) as b.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ h2) a) as a'.
    pose proof (Rmult_lt_compat_r _ _ _ h2 b) as b'.
    assert (ez : z * (2 * pi) = - (x + pi)) by (unfold z; rewrite <- ey; cring_paths).
    rewrite ez in a', b'.
    assert (eS : INR (S (floor_nat z)) = INR (floor_nat z) + 1) by (cbn; cring_paths).
    refine (S (floor_nat z); (0%nat; (_, _))); rewrite e0, eS; linarith.
Qed.

Lemma period_reduce `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
  : {s : R & prod (prod (- pi ≤ x + s) (x + s ≤ pi))
       (forall g : R -> R, periodic g -> forall w, g (w + s) = g w)}.
Proof.
  destruct (period_reduce_nat x) as [m [n [l1 l2]]].
  refine (INR m * (2 * pi) - INR n * (2 * pi); ((_, _), fun g hp w => _)).
  - linarith.
  - linarith.
  - assert (e : w + (INR m * (2 * pi) - INR n * (2 * pi))
                = w + INR m * (2 * pi) + - (INR n * (2 * pi))) by cring_paths.
    rewrite e, (periodic_neg_INR g hp n), (periodic_INR g hp m). reflexivity.
Qed.

(** * 2. Bounded and uniformly continuous *)

Section Bounded.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (hf : forall x, continuity_pt f x) (hp : periodic f).

  Lemma periodic_bounded : merely {B : R & prod (0 < B) (forall x, Rabs (f x) ≤ B)}.
  Proof.
    pose proof pi_pos.
    assert (l : - pi ≤ pi) by linarith.
    pose proof (continuity_ab_bound f _ _ l (fun t _ _ => hf t)) as t1.
    pose proof (continuity_ab_bound (fun y => - f y) _ _ l
                  (fun t _ _ => continuity_pt_opp _ t (hf t))) as t2.
    strip_truncations. destruct t1 as [b1 h1], t2 as [b2 h2].
    pose proof (Rabs_pos b1). pose proof (Rabs_pos b2).
    pose proof (Rle_abs b1). pose proof (Rle_abs b2).
    refine (tr (Rabs b1 + Rabs b2 + 1; (_, fun x => _))).
    - linarith.
    - destruct (period_reduce x) as [s [[l1 l2] e]].
      rewrite <- (e f hp x).
      pose proof (h1 _ l1 l2). pose proof (h2 _ l1 l2).
      apply Rabs_le; linarith.
  Qed.

  Lemma periodic_uniform (e : R) (he : 0 < e)
    : merely {d : R & prod (0 < d) (prod (d ≤ pi)
        (forall y z, Rdist y z < d -> Rdist (f y) (f z) < e))}.
  Proof.
    pose proof pi_pos as hpi.
    pose proof (Heine_cor2 f (- (2 * pi)) (2 * pi) (fun t _ _ => hf t) e he) as t.
    strip_truncations. destruct t as [d0 [h0 hm]].
    assert (sel : {d : R & prod (0 < d) (prod (d ≤ pi) (d ≤ d0))}).
    { destruct (Rle_lt_dec d0 pi) as [l | l].
      - exact (d0; (h0, (l, Rle_refl _))).
      - exact (pi; (hpi, (Rle_refl _, Rlt_le_incl _ _ l))). }
    destruct sel as [d [hd [hdp hdd]]].
    refine (tr (d; (hd, (hdp, fun y z hyz => _)))).
    destruct (period_reduce y) as [s [[l1 l2] es]].
    rewrite <- (es f hp y), <- (es f hp z).
    destruct (Rdist_lt_bounds _ _ _ hyz) as [b1 b2].
    refine (hm (y + s) (z + s) _ _ _ _ _); [linarith | linarith | linarith | linarith |].
    rewrite Rdist_plus_same. linarith.
  Qed.

End Bounded.

(** * 3. Examples *)

Example periodic_const `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : R) : periodic (fun _ => c) := fun _ => idpath.
