(** The quotient of the Dirichlet kernel's split, dominated. For [g] of period [2π] with a linear
    rate at [0], [dirichlet_quotient g] is at most a constant plus a multiple of [|g|] everywhere
    ([dirichlet_quotient_dominated]), so it is integrable when [g] is
    ([integrable_dirichlet_quotient]).

    Original over [Fourier/DirichletQuotient]. No text is followed.

    Contents:
    1. The quotient dominated

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity TrigSeries TrigDerivative.
From Quince.Measure Require Import Borel Integrable MeasurableReal MeasurableInverse.
From Quince.Fourier Require Import Periodic CircleMeasure DirichletQuotient.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section QuotientBound.

  Context `{HasTrChoice 0 nat}.

  (** * 1. The quotient dominated *)

  (** The quotient is periodic, as its bound is, so the bound on [[-π, π]] holds everywhere: by
      the rate near [0], by [g] elsewhere, and at [0] the quotient is [0]. *)
  Lemma dirichlet_quotient_dominated `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (hp : periodic g) (d M : R) (hd : 0 < d)
    (hL : forall t, t <> 0 -> Rabs t < d -> Rabs (g t) ≤ M * Rabs t) (t : R)
    : Rabs (dirichlet_quotient g t) ≤ 6 * Rabs M + 6 * / d * Rabs (g t).
  Proof.
    destruct (period_reduce t) as [s [[l u] r]].
    rewrite <- (r _ (dirichlet_quotient_periodic g hp) t), <- (r g hp t).
    generalize dependent (t + s). clear t s r. intros w l u.
    pose proof (Rabs_pos M) as pM.
    pose proof (Rinv_pos _ hd) as vd.
    pose proof (Rabs_pos (g w)) as pg.
    assert (n1 : 0 ≤ 6 * Rabs M) by linarith.
    assert (n2 : 0 ≤ 6 * / d * Rabs (g w)).
    { apply Rmult_le_pos; [linarith | exact pg]. }
    destruct (dec (w = 0)) as [z | nz].
    - assert (e0 : dirichlet_quotient g 0 = 0).
      { unfold dirichlet_quotient. assert (e : (0 : R) / 2 = 0) by cring_paths.
        rewrite e, sin_0, Rinv_0. cring_paths. }
      rewrite z in n2 |- *. rewrite e0, Rabs_R0. linarith.
    - pose proof (dirichlet_quotient_le g w l u nz) as q.
      pose proof (Rabs_pos_lt _ nz) as pw.
      pose proof (Rinv_l_left _ (Rlt_neq _ pw)) as iw.
      pose proof (Rinv_pos _ pw) as vw.
      assert (s6 : 0 ≤ 6 * / Rabs w) by linarith.
      destruct (Rle_lt_dec d (Rabs w)) as [far | near].
      + pose proof (Rinv_le_contravar _ _ hd far) as iv.
        assert (a2 : Rabs (g w) * (6 * / Rabs w) ≤ Rabs (g w) * (6 * / d)).
        { apply Rmult_le_compat_l; [exact pg | linarith]. }
        assert (e : Rabs (g w) * (6 * / d) = 6 * / d * Rabs (g w)) by cring_paths.
        linarith.
      + pose proof (hL w nz near) as hw.
        pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pw) (Rle_abs M)) as ma.
        assert (g2 : Rabs (g w) ≤ Rabs M * Rabs w) by exact (Rle_trans _ _ _ hw ma).
        pose proof (Rmult_le_compat_r _ _ _ s6 g2) as a1.
        assert (e : Rabs M * Rabs w * (6 * / Rabs w) = 6 * Rabs M * (/ Rabs w * Rabs w))
          by cring_paths.
        rewrite e, iw in a1.
        assert (e1 : 6 * Rabs M * 1 = 6 * Rabs M) by cring_paths.
        rewrite e1 in a1. linarith.
  Qed.

  Lemma integrable_dirichlet_quotient `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) `{!IsIntegrable circle_measure g}
    (hp : periodic g) (d M : R) (hd : 0 < d)
    (hL : forall t, t <> 0 -> Rabs t < d -> Rabs (g t) ≤ M * Rabs t)
    : IsIntegrable circle_measure (dirichlet_quotient g).
  Proof.
    assert (half : forall (h : R -> R) (hc : forall y, continuity_pt h y) (t : R),
               continuity_pt (fun y => h (y / 2)) t).
    { intros h hc t.
      apply (continuity_pt_comp (fun y => y / 2) h t); [| exact (hc _)].
      exact (continuity_pt_mult _ _ t (continuity_pt_id t) (continuity_pt_const _ t)). }
    pose proof (measurable_of_continuity_pt _ (half cos continuity_pt_cos)) as mc.
    pose proof (measurable_of_continuity_pt _ (half sin continuity_pt_sin)) as ms.
    pose proof (measurable_real_inv _ (IsMeasurableMap0 := ms)) as mi.
    pose proof (integrable_circle_continuous (fun _ => 6 * Rabs M) (continuity_pt_const _)) as ic.
    pose proof (integrable_abs circle_measure g) as ia.
    pose proof (integrable_scal circle_measure (6 * / d) (fun t => Rabs (g t))) as is.
    refine (integrable_dominated circle_measure _
              (fun t => 6 * Rabs M + 6 * / d * Rabs (g t)) _).
    intros t.
    exact (Rle_trans _ _ _ (dirichlet_quotient_dominated g hp d M hd hL t) (Rle_abs _)).
  Qed.

End QuotientBound.
