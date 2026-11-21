(** For [u] uniformly continuous on [[a, b]], [a ≤ b], the Riemann sums
    on [n + 1] equal pieces converge to the integral of [u]
    ([riemann_sum_converges]): once the pieces are shorter than the
    modulus of [u] for [e], the sum less and plus [(b − a) e] are a
    lower and an upper sum, so the sum is within [(b − a) e] of the
    integral.

    Written here; the argument is that of Analysis/RiemannSum's
    [riemann_upper] and [riemann_lower], applied to [t ↦ u (max a t)],
    which agrees with [u] on [[a, b]] and keeps its modulus everywhere.

    Contents:
    1. Clamping at [a]
    2. Convergence of the sums

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import Spaces.Nat.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Dist.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import UniformContinuity.
From Quince.Analysis Require Import Integral.
From Quince.Analysis Require Import ImproperShift.
From Quince.Analysis Require Import LipschitzIntegrable.
From Quince.Analysis Require Import RiemannSum.

Local Open Scope hierarchy_scope.

Section RiemannSumLimit.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  (** * 1. Clamping at [a] *)

  (** [t ↦ max a t] is monotone and moves by at most [y − z]. *)
  Lemma rmax_shift (a y z : R) (hzy : z ≤ y)
    : prod (Rmax a z ≤ Rmax a y) (Rmax a y - Rmax a z ≤ y - z).
  Proof.
    destruct (Rle_lt_dec a z) as [hz | hz].
    - rewrite (Rmax_right _ _ hz), (Rmax_right _ _ (Rle_trans _ _ _ hz hzy)).
      split; [exact hzy | right; reflexivity].
    - rewrite (Rmax_left a z (Rlt_le_incl _ _ hz)).
      split; [exact (Rmax_l a y) |].
      apply Rlt_le_incl in hz.
      destruct (Rle_lt_dec a y) as [hy | hy].
      + rewrite (Rmax_right _ _ hy). linarith.
      + rewrite (Rmax_left a y (Rlt_le_incl _ _ hy)). linarith.
  Qed.

  (** Sums starting at or after [a] do not see the clamp. *)
  Lemma riemann_sum_clamp (u : R -> R) (a h : R) (hh : 0 ≤ h) (n : nat) (t : R) (ht : a ≤ t)
    : riemann_sum (fun s => u (Rmax a s)) t h n = riemann_sum u t h n.
  Proof.
    revert t ht. induction n as [| n IH]; intros t ht.
    - reflexivity.
    - rewrite !riemann_sum_S, (Rmax_right _ _ ht), (IH (t + h) ltac:(linarith)). reflexivity.
  Qed.

  (** A clamped map varies by less than [e] across pieces shorter than
      a modulus of [u] for [e]. *)
  Lemma clamp_close (u : R -> R) (a b e d w : R) (hab : a ≤ b) (hwd : w < d)
    (hmod : modulus_upto u a b e d) (y z : R) (hzy : z ≤ y) (hyz : y ≤ z + w) (hb : z + w ≤ b)
    : Rabs (u (Rmax a y) - u (Rmax a z)) < e.
  Proof.
    destruct (rmax_shift a y z hzy) as [m1 m2].
    assert (yb : Rmax a y ≤ b) by (apply Rmax_lub; linarith).
    refine (hmod _ _ (Rmax_l a y) yb (Rmax_l a z) (Rle_trans _ _ _ m1 yb) _).
    refine (Rle_lt_trans _ _ _ _ hwd). apply Rabs_le; linarith.
  Qed.

  (** * 2. Convergence of the sums *)

  Theorem riemann_sum_converges (u : R -> R) (a b : R) (hab : a ≤ b)
    (hu : uniform_continuity_ab u a b) (pr : Riemann_integrable u a b)
    : Un_cv (fun n => riemann_sum u a ((b - a) / INR (S n)) (S n)) (RiemannInt u a b pr).
  Proof.
    intros eps heps.
    set (c := b - a + 1).
    assert (ec : c = b - a + 1) by reflexivity. clearbody c.
    assert (hc : 0 < c) by (rewrite ec; linarith).
    assert (nc : c <> 0) by exact (fun z => Rlt_irrefl _ (Rlt_rewrite_r z hc)).
    set (e := eps / c).
    assert (ee : e * c = eps) by (unfold e; cfield_paths; exact nc).
    assert (he : 0 < e).
    { apply (Rmult_lt_reg_l _ _ _ hc).
      assert (z : c * 0 = 0) by cring_paths. assert (z' : c * e = e * c) by cring_paths.
      rewrite z, z', ee. exact heps. }
    clearbody e.
    pose proof (hu e he) as hd. strip_truncations. destruct hd as [d [hd0 hmod]].
    pose proof (archimedes ((b - a) / d)) as hN. strip_truncations. destruct hN as [N hN].
    apply tr. exists N. intros n hn.
    pose proof (INR_S_pos n) as h0.
    assert (nn : INR (S n) <> 0) by exact (fun z => Rlt_irrefl _ (Rlt_rewrite_r z h0)).
    set (w := (b - a) / INR (S n)).
    assert (en : INR (S n) * w = b - a) by (unfold w; cfield_paths; exact nn).
    clearbody w.
    assert (hw : 0 ≤ w).
    { apply (Rmult_le_reg_l _ _ _ h0). rewrite en.
      assert (z : INR (S n) * 0 = 0) by cring_paths. rewrite z. linarith. }
    assert (hwd : w < d).
    { assert (nd : d <> 0) by exact (fun z => Rlt_irrefl _ (Rlt_rewrite_r z hd0)).
      apply (Rmult_lt_reg_l _ _ _ h0). rewrite en.
      pose proof (INR_le N (S n) (leq_succ_r hn)) as k.
      pose proof (Rmult_lt_compat_l _ _ _ hd0 (Rlt_le_trans _ _ _ hN k)) as k3.
      assert (e1 : d * ((b - a) / d) = b - a) by (cfield_paths; exact nd).
      assert (z : d * INR (S n) = INR (S n) * d) by cring_paths.
      rewrite e1, z in k3. exact k3. }
    set (u' := fun s => u (Rmax a s)).
    assert (hb : b = a + INR (S n) * w) by (rewrite en; cring_paths).
    assert (hup : forall y z, z ≤ y -> y ≤ z + w -> z + w ≤ b -> u' y ≤ u' z + e).
    { intros y z k1 k2 k3. pose proof (clamp_close u a b e d w hab hwd hmod y z k1 k2 k3) as k.
      pose proof (Rle_abs (u' y - u' z)). unfold u' in *. linarith. }
    assert (hlow : forall y z, z ≤ y -> y ≤ z + w -> z + w ≤ b -> u' z - e ≤ u' y).
    { intros y z k1 k2 k3. pose proof (clamp_close u a b e d w hab hwd hmod y z k1 k2 k3) as k.
      destruct (Rabs_le_bounds _ _ (Rlt_le_incl _ _ k)). unfold u' in *. linarith. }
    pose proof (riemann_upper u' e w b hw hup (S n) a b hb (Rle_refl b)) as up.
    pose proof (riemann_lower u' e w b hw hlow (S n) a b hb (Rle_refl b)) as low.
    unfold u' in up, low. rewrite (riemann_sum_clamp u a w hw (S n) a (Rle_refl a)) in up, low.
    assert (hu' : uniform_continuity_ab u' a b).
    { intros e' he'. refine (Trunc_functor (-1) _ (hu e' he')). intros [d' [hd' m']].
      refine (d'; (hd', fun y z k1 k2 k3 k4 k5 => _)). unfold u'.
      rewrite (Rmax_right _ _ k1), (Rmax_right _ _ k3). exact (m' y z k1 k2 k3 k4 k5). }
    pose proof (uniform_continuity_integrable u' a b hab hu') as pr'.
    pose proof (RiemannInt_ext_on u u' a b pr pr' (fun y k1 _ => ap u (Rmax_right _ _ k1)^)) as eI.
    destruct (RiemannInt_is_integral u' a b pr') as [il iu].
    pose proof (il _ low) as k1. pose proof (iu _ up) as k2.
    rewrite <- eI, en in k1, k2.
    unfold Rdist. apply (Rle_lt_trans _ ((b - a) * e)).
    - apply Rabs_le; linarith.
    - assert (q : (b - a) * e + e = eps) by (rewrite <- ee, ec; cring_paths). linarith.
  Qed.

End RiemannSumLimit.
