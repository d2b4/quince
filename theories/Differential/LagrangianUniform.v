(** Uniform estimates for Lagrangians along curves, the step from the pointwise derivative
    [HasDeriv2] of Differential/Lagrangian to a Fréchet derivative on [C¹ [a, b]]
    (Differential/ActionDerivative).

    - [interval_uniform]: a property [Q x d] of points [x] and radii [d], weaker for smaller
      [d], that holds with one radius on a neighbourhood of each point of [[a, b]] holds with
      one radius on all of [[a, b]]. A finite subcover ([compact_interval]) has a least radius
      ([list_rmin]).
    - [uniform_along]: a jointly continuous [G] is uniformly continuous along a continuous
      curve [(x, p x, q x)], [x ∈ [a, b]]: one [δ] serves every [x] of [[a, b]].
    - [increment_line]: if the partials of [F] stay within [e] of their values at [(u, z)]
      along the segment to [(u + h, z + k)], the error of the linear approximation is at most
      [e (|h| + |k|)]. Along the segment, [t ↦ F (u + t h) (z + t k) - t (F_u h + F_z k)] has
      a derivative of absolute value at most [e (|h| + |k|)] ([deriv2_line]), and section 5's
      [increasing_of_deriv_on] bounds its increment on [[0, 1]].

    Original; the textbook argument by compactness.

    Contents:
    1. From local to uniform on a closed interval
    2. The increment along a segment

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs AbsTriangle Dist
  MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Continuity Derivatives MeanValue.
From Quince.Topology Require Import Metric RealMetric MetricCompact CompactInterval.
From Quince.Differential Require Import Lagrangian.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. From local to uniform on a closed interval *)

Section Uniform.

  Context `{Funext}.

  #[local] Existing Instance open_R.

  Lemma interval_uniform (a b : R) (Q : R -> R -> Type) (hQ : forall x d, IsHProp (Q x d))
    (mono : forall x d d', 0 < d' -> d' ≤ d -> Q x d -> Q x d')
    (loc : forall x0, a ≤ x0 -> x0 ≤ b
           -> merely {r : R & {d : R & prod (prod (0 < r) (0 < d))
                (forall x, Rdist x0 x < r -> Q x d)}})
    : merely {d : R & prod (0 < d) (forall x, a ≤ x -> x ≤ b -> Q x d)}.
  Proof.
    pose (I := {x0 : R & {r : R & {d : R & prod (prod (0 < r) (0 < d))
                 (forall x, Rdist x0 x < r -> Q x d)}}}).
    pose (U := fun i : I => ball Rdist i.1 i.2.1).
    refine (Trunc_rec _ (compact_interval a b I U (fun i => open_ball Rdist i.1 i.2.1) _)).
    - intros [l cl]. apply tr.
      pose proof (list_rmin_pos (fun i : I => i.2.2.1) (fun i => snd (fst i.2.2.2)) l) as pd.
      exists (list_rmin (fun i : I => i.2.2.1) l). refine (pd, fun x x1 x2 => _).
      refine (Trunc_rec _ (cl x (x1, x2))). intros [i [il ux]].
      exact (mono x _ _ pd (list_rmin_le _ i l il) (snd i.2.2.2 x ux)).
    - intros x [x1 x2]. refine (Trunc_functor (-1) _ (loc x x1 x2)). intro w.
      exists (x; w). exact (Rlt_rewrite_l (Rdist_eq x)^ (fst (fst w.2.2))).
  Qed.

  (** [G] is uniformly continuous along the curve [(x, p x, q x)] over [[a, b]]. *)
  Lemma uniform_along (G : R -> R -> R -> R) (hG : forall x u z, cont3_at G x u z)
    (p q : R -> R) (hp : forall x, continuity_pt p x) (hq : forall x, continuity_pt q x)
    (a b eps : R) (he : 0 < eps)
    : merely {d : R & prod (0 < d) (forall x, a ≤ x -> x ≤ b -> forall h k, Rabs h < d
        -> Rabs k < d -> Rdist (G x (p x + h) (q x + k)) (G x (p x) (q x)) < eps)}.
  Proof.
    refine (interval_uniform a b (fun x d => forall h k, Rabs h < d -> Rabs k < d
              -> Rdist (G x (p x + h) (q x + k)) (G x (p x) (q x)) < eps) _ _ _).
    - intros x d d' _ dd hx h k hh hk.
      exact (hx h k (Rlt_le_trans _ _ _ hh dd) (Rlt_le_trans _ _ _ hk dd)).
    - intros x0 _ _.
      refine (Trunc_rec _ (hG x0 (p x0) (q x0) (eps / 2) (Rhalf_pos eps he))).
      intros [d0 [pd0 h0]].
      pose proof (Rhalf_pos d0 pd0) as pd2.
      refine (Trunc_rec _ (continuity_pt_full p x0 (hp x0) (d0 / 2) pd2)).
      intros [r1 [pr1 h1]].
      refine (Trunc_rec _ (continuity_pt_full q x0 (hq x0) (d0 / 2) pd2)).
      intros [r2 [pr2 h2]].
      apply tr. exists (Rmin d0 (Rmin r1 r2)), (d0 / 2).
      refine ((Rmin_pos _ _ pd0 (Rmin_pos _ _ pr1 pr2), pd2), fun x hx h k hh hk => _).
      rewrite Rdist_sym in hx.
      pose proof (Rmin_l d0 (Rmin r1 r2)) as m0. pose proof (Rmin_r d0 (Rmin r1 r2)) as m.
      pose proof (Rmin_l r1 r2) as m1. pose proof (Rmin_r r1 r2) as m2.
      assert (x0d : Rdist x x0 < d0) by linarith.
      pose proof (h1 x ltac:(linarith)) as ep. pose proof (h2 x ltac:(linarith)) as eq.
      pose proof (Rdist_tri (p x + h) (p x0) (p x)) as tp.
      pose proof (Rdist_tri (q x + k) (q x0) (q x)) as tq.
      rewrite Rdist_add_r in tp, tq.
      assert (half : d0 / 2 + d0 / 2 = d0)
        by (cfield_paths; repeat split; positivity).
      pose proof (h0 x (p x + h) (q x + k) x0d ltac:(linarith) ltac:(linarith)) as A.
      pose proof (h0 x (p x) (q x) x0d ltac:(linarith) ltac:(linarith)) as B.
      rewrite Rdist_sym in B.
      exact (Rdist_halves _ _ _ eps A B).
  Qed.

End Uniform.

(** * 2. The increment along a segment *)

Lemma increment_line (F Fu Fz : R -> R -> R)
  (hF : forall u z, HasDeriv2 F u z (Fu u z) (Fz u z))
  (u z h k e : R)
  (hu : forall t, 0 ≤ t -> t ≤ 1 -> Rabs (Fu (u + t * h) (z + t * k) - Fu u z) ≤ e)
  (hz : forall t, 0 ≤ t -> t ≤ 1 -> Rabs (Fz (u + t * h) (z + t * k) - Fz u z) ≤ e)
  : Rabs (F (u + h) (z + k) - F u z - (Fu u z * h + Fz u z * k)) ≤ e * (Rabs h + Rabs k).
Proof.
  set (c := Fu u z * h + Fz u z * k).
  set (B := e * (Rabs h + Rabs k)).
  pose (g := fun s => F (u + s * h) (z + s * k)).
  pose (g' := fun s => Fu (u + s * h) (z + s * k) * h + Fz (u + s * h) (z + s * k) * k).
  assert (dg : forall s, derivable_pt_lim g s (g' s))
    by (intro s; exact (deriv2_line F u z h k s _ _ (hF _ _))).
  assert (bd : forall s, 0 ≤ s -> s ≤ 1 -> Rabs (g' s - c) ≤ B).
  { intros s s0 s1.
    assert (E : g' s - c = (Fu (u + s * h) (z + s * k) - Fu u z) * h
                          + (Fz (u + s * h) (z + s * k) - Fz u z) * k)
      by (unfold g', c; cring_paths).
    rewrite E. refine (Rle_trans _ _ _ (Rabs_triang _ _) _). rewrite !Rabs_mult.
    pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos h) (hu s s0 s1)).
    pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos k) (hz s s0 s1)).
    assert (E2 : B = e * Rabs h + e * Rabs k) by (unfold B; cring_paths).
    rewrite E2. linarith. }
  assert (D : forall sg s, derivable_pt_lim (fun t => B * t + sg * (g t - c * t)) s
                             (B * 1 + sg * (g' s - c * 1))).
  { intros sg s.
    exact (derivable_pt_lim_plus _ _ s _ _ (derivable_pt_lim_scal B _ s 1
             (derivable_pt_lim_id s))
             (derivable_pt_lim_scal sg _ s _ (derivable_pt_lim_minus _ _ s _ _ (dg s)
                (derivable_pt_lim_scal c _ s 1 (derivable_pt_lim_id s))))). }
  assert (n : forall sg, Rabs sg = 1 -> forall s, 0 < s -> s < 1
              -> 0 ≤ B * 1 + sg * (g' s - c * 1)).
  { intros sg hs s s0 s1. pose proof (bd s (Rlt_le_incl _ _ s0) (Rlt_le_incl _ _ s1)) as b.
    pose proof (Rle_abs (- (sg * (g' s - c)))) as r.
    rewrite Rabs_Ropp, Rabs_mult, hs in r.
    assert (E : B * 1 + sg * (g' s - c * 1) = B - - (sg * (g' s - c))) by cring_paths.
    rewrite E. linarith. }
  assert (o1 : Rabs (-1) = 1)
    by (rewrite Rabs_Ropp; exact (Rabs_pos_eq 1 (Rlt_le_incl _ _ Rlt_0_1))).
  pose proof (increasing_of_deriv_on _ _ 0 1 (fun s _ _ => D (-1) s) (n (-1) o1)
                (Rlt_le_incl _ _ Rlt_0_1)) as up.
  pose proof (increasing_of_deriv_on _ _ 0 1 (fun s _ _ => D 1 s)
                (n 1 (Rabs_pos_eq 1 (Rlt_le_incl _ _ Rlt_0_1))) (Rlt_le_incl _ _ Rlt_0_1)) as dn.
  cbv beta in up, dn.
  assert (g1 : g 1 = F (u + h) (z + k)).
  { unfold g. assert (e1 : u + 1 * h = u + h) by cring_paths.
    assert (e2 : z + 1 * k = z + k) by cring_paths. rewrite e1, e2. reflexivity. }
  assert (g0 : g 0 = F u z).
  { unfold g. assert (e1 : u + 0 * h = u) by cring_paths.
    assert (e2 : z + 0 * k = z) by cring_paths. rewrite e1, e2. reflexivity. }
  rewrite g1, g0 in up, dn.
  assert (E1 : B * 1 + -1 * (F (u + h) (z + k) - c * 1) = B - (F (u + h) (z + k) - c))
    by cring_paths.
  assert (E2 : B * 1 + 1 * (F (u + h) (z + k) - c * 1) = B + (F (u + h) (z + k) - c))
    by cring_paths.
  assert (E3 : B * 0 + -1 * (F u z - c * 0) = - F u z) by cring_paths.
  assert (E4 : B * 0 + 1 * (F u z - c * 0) = F u z) by cring_paths.
  rewrite E1, E3 in up. rewrite E2, E4 in dn.
  apply Rabs_le; linarith.
Qed.

End Classical.
