(** The Riemann–Lebesgue lemma on the line: the Fourier transform of an integrable
    [f : R -> C] tends to zero at infinity ([riemann_lebesgue_line]). Translating by [1/(2t)] flips
    the sign of the character, so [2 f̂(t)] is the transform of [f − f(· − 1/(2t))], which is small
    in [L¹] by the continuity of translation.

    Original. The statement is Axler, *Measure, Integration & Real Analysis* (Springer GTM 282,
    2020; author's PDF dated 12 June 2026), 11.49, read in the extracted text; his proof goes
    through step functions, and this one is not his.

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs AbsTriangle MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Tan Pi Complex ComplexModulus.
From Quince.Measure Require Import Borel Integrable IntegralLinear LebesgueBorel LpIntegrable
  TranslateContinuous ComplexIntegral.
From Quince.Fourier Require Import Transform.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section RiemannLebesgueLine.

  Context `{HasTrChoice 0 nat}.

  (** With [h = 1/(2t)], the character at [h] is [-1]. *)
  Local Lemma fourier_char_half `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (nt : t <> 0) : fourier_char t (/ (2 * t)) = - 1.
  Proof.
    rewrite fourier_char_parts.
    assert (e : 2 * pi * (t * / (2 * t)) = pi).
    { cfield_paths.
      split; first [exact (Rlt_neq _ Rlt_0_2) | intro q; destruct (nt q)]. }
    rewrite e, cos_pi, sin_pi.
    apply path_C; cbn; cring_paths.
  Qed.

  Local Lemma half_small `{lem : ExcludedMiddle} `{ua : Univalence}
      (d t : R) (pd : 0 < d) (ht : / d ≤ Rabs t) : Rabs (/ (2 * t)) < d.
  Proof.
    pose proof (Rlt_le_trans _ _ _ (Rinv_pos _ pd) ht) as pt.
    assert (nt : t <> 0).
    { intros e. rewrite e, Rabs_R0 in pt. exact (Rlt_irrefl _ pt). }
    assert (e : Rabs (/ (2 * t)) * (2 * Rabs t) = 1).
    { assert (r : Rabs (2 * t) = 2 * Rabs t).
      { rewrite Rabs_mult, (Rabs_pos_eq 2 (Rlt_le_incl _ _ Rlt_0_2)). reflexivity. }
      rewrite <- r, <- Rabs_mult.
      assert (w : / (2 * t) * (2 * t) = 1).
      { cfield_paths.
        split; first [exact (Rlt_neq _ Rlt_0_2) | intro q; destruct (nt q)]. }
      rewrite w. exact Rabs_R1. }
    assert (l : 1 ≤ d * Rabs t).
    { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pd) ht) as q.
      assert (w : d * / d = 1).
      { cfield_paths. repeat split; positivity. }
      rewrite w in q. exact q. }
    destruct (Rle_lt_dec d (Rabs (/ (2 * t)))) as [a | a]; [| exact a].
    pose proof (Rmult_le_compat_r _ _ _
                  (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 pt)) a) as q.
    rewrite e in q.
    assert (w : d * (2 * Rabs t) = 2 * (d * Rabs t)) by cring_paths.
    rewrite w in q. pose proof Rlt_0_1. linarith.
  Qed.

  (** The transform at [t] is half that of [f − f(· − 1/(2t))]. *)
  Local Lemma two_transform `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> C) `{!IsCIntegrable lebesgue f} (t : R) (nt : t <> 0)
    : 2 * Cmod (fourier_transform f t)
      = Cmod (fourier_transform (fun x => f x - f (x - / (2 * t))) t).
  Proof.
    rewrite (fourier_transform_minus f (fun x => f (x - / (2 * t))) t),
      (fourier_translate f (/ (2 * t)) t), (fourier_char_half t nt).
    assert (e : fourier_transform f t - - 1 * fourier_transform f t
                = C_of_R 2 * fourier_transform f t).
    { apply path_C; cbn; cring_paths. }
    rewrite e, Cmod_mult, Cmod_C_of_R, (Rabs_pos_eq 2 (Rlt_le_incl _ _ Rlt_0_2)).
    reflexivity.
  Qed.

  Theorem riemann_lebesgue_line `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> C) `{!IsCIntegrable lebesgue f} (eps : R) (he : 0 < eps)
    : merely {M : R & forall t, M ≤ Rabs t -> Cmod (fourier_transform f t) < eps}.
  Proof.
    pose proof (islp_one_of_integrable lebesgue (fun x => Re (f x))) as lr.
    pose proof (islp_one_of_integrable lebesgue (fun x => Im (f x))) as li.
    refine (Trunc_rec _ (lp_translate_small 1 (Rle_refl _) (fun x => Re (f x)) eps he)).
    intros [d1 [p1 h1]].
    refine (Trunc_functor _ _ (lp_translate_small 1 (Rle_refl _) (fun x => Im (f x)) eps he)).
    intros [d2 [p2 h2]].
    pose proof (Rmin_pos _ _ p1 p2) as pd.
    exists (/ Rmin d1 d2). intros t ht.
    pose proof (half_small _ t pd ht) as hh.
    pose proof (Rlt_le_trans _ _ _ (Rinv_pos _ pd) ht) as pt.
    assert (nt : t <> 0).
    { intros e. rewrite e, Rabs_R0 in pt. exact (Rlt_irrefl _ pt). }
    pose (h := / (2 * t)).
    pose proof (h1 h (Rlt_le_trans _ _ _ hh (Rmin_l _ _))) as hr.
    pose proof (h2 h (Rlt_le_trans _ _ _ hh (Rmin_r _ _))) as hi.
    rewrite (lp_norm_one lebesgue _) in hr.
    rewrite (lp_norm_one lebesgue _) in hi.
    pose proof (two_transform f t nt) as tw.
    pose (g := fun x => f x - f (x - h)).
    pose proof (cintegrable_plus lebesgue f (fun x => - f (x - h))) as ig.
    pose proof (fourier_transform_bound (IsCIntegrable0 := ig) g t) as bd.
    pose proof (integrable_abs lebesgue (fun x => Re (g x))) as ia.
    pose proof (integrable_abs lebesgue (fun x => Im (g x))) as ib.
    pose proof (integrable_Cmod lebesgue g (IsCIntegrable0 := ig)) as ic.
    pose proof (integral_mono lebesgue (fun x => Cmod (g x))
                  (fun x => Rabs (Re (g x)) + Rabs (Im (g x)))
                  (fun x => Cmod_le_parts (g x))) as mo.
    rewrite (integral_plus lebesgue (fun x => Rabs (Re (g x))) (fun x => Rabs (Im (g x)))) in mo.
    change (integral lebesgue (fun x => Rabs (Re (g x))) < eps) in hr.
    change (integral lebesgue (fun x => Rabs (Im (g x))) < eps) in hi.
    change (2 * Cmod (fourier_transform f t) = Cmod (fourier_transform g t)) in tw.
    linarith.
  Qed.

End RiemannLebesgueLine.
