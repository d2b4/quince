(** Segments in [C] as paths on [[0, 1]], and the integral along them.
    [has_segment_integral f z w I] says [I] is the integral of [f] along the
    segment from [z] to [w]. On a convex set where [f] is continuous these
    integrals exist. Every point of a line has a value of one primitive
    [G] of [f] along the line ([segment_line]), so the integral along a
    segment of the line is a difference of values of [G]. Complex/CSegmentSplit
    draws the consequences. No antiderivative on an open set is assumed.

    Original. T. Tao, Math 246A, Notes 3 (2016-10-02), for the segments of a
    triangle; the route of [segment_line] is written here, through
    Analysis/Primitive with the argument clamped to the interval.

    Contents:
    1. Segments
    2. The primitive along a line

    Layer: Complex.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Derivatives ChainRule Primitive Complex
  ComplexModulus.
From Quince.Complex Require Import CLimit CDerivative CIntegral CPath CPathIntegral CPathPrimitive.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Segments *)

Definition Csegment (z w : C) (t : R) : C := z + C_of_R t * (w - z).

Definition Csegment' (z w : C) (_ : R) : C := w - z.

Definition has_segment_integral `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : C -> C) (z w I : C) : Type
  := has_path_integral f (Csegment z w) (Csegment' z w) 0 1 I.

Lemma Csegment_0 `{ua : Univalence} (z w : C) : Csegment z w 0 = z.
Proof. apply path_C; cbn; cring_paths. Qed.

Lemma Csegment_1 `{ua : Univalence} (z w : C) : Csegment z w 1 = w.
Proof. apply path_C; cbn; cring_paths. Qed.

Example Csegment'_value (z w : C) : Csegment' z w 0 = w - z := idpath.

Lemma derivable_real_line `{lem : ExcludedMiddle} `{ua : Univalence}
  (p q t : R) : derivable_pt_lim (fun s => p + s * q) t q.
Proof.
  pose proof (derivable_pt_lim_plus (fun _ => p) (fun s => s * q) t 0 (1 * q + t * 0)
                (derivable_pt_lim_const p t)
                (derivable_pt_lim_mult (fun s => s) (fun _ => q) t 1 0
                   (derivable_pt_lim_id t) (derivable_pt_lim_const q t))) as H.
  assert (e : 0 + (1 * q + t * 0) = q) by cring_paths.
  rewrite e in H. exact H.
Qed.

Lemma path_deriv_line `{lem : ExcludedMiddle} `{ua : Univalence}
  (a d : C) (t : R) : path_deriv (fun s => a + C_of_R s * d) t d.
Proof.
  split.
  - refine (derivable_pt_lim_ext (fun s => Re a + s * Re d) _ t _ (fun s => _)
              (derivable_real_line _ _ t)).
    cbn. cring_paths.
  - refine (derivable_pt_lim_ext (fun s => Im a + s * Im d) _ t _ (fun s => _)
              (derivable_real_line _ _ t)).
    cbn. cring_paths.
Qed.

Lemma IsC1On_line `{lem : ExcludedMiddle} `{ua : Univalence} (a d : C) (lo hi : R)
  : IsC1On (fun s => a + C_of_R s * d) (fun _ => d) lo hi.
Proof.
  refine ((fun t _ _ => path_deriv_line a d t), _).
  split; intros t _ _; apply continuity_pt_const.
Qed.

Lemma IsC1Piece_segment `{lem : ExcludedMiddle} `{ua : Univalence}
  (z w : C) : IsC1Piece (Csegment z w) (Csegment' z w) 0 1.
Proof. exact (IsC1On_piece _ _ 0 1 (Rlt_le_incl _ _ Rlt_0_1) (IsC1On_line z (w - z) 0 1)). Qed.

(** A point of a segment is a convex combination, in any modulus about [c]. *)
Lemma Csegment_mod `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b c : C) (t : R) (t0 : 0 ≤ t) (t1 : t ≤ 1)
  : Cmod (Csegment a b t - c) ≤ (1 - t) * Cmod (a - c) + t * Cmod (b - c).
Proof.
  assert (e : Csegment a b t - c = C_of_R (1 - t) * (a - c) + C_of_R t * (b - c)).
  { apply path_C; cbn; cring_paths. }
  rewrite e.
  refine (Rle_trans _ _ _ (Cmod_triangle _ _) _).
  rewrite !Cmod_mult, !Cmod_C_of_R, (Rabs_pos_eq t t0), (Rabs_pos_eq (1 - t) ltac:(linarith)).
  exact (Rle_refl _).
Qed.

Lemma Csegment_mod_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b c : C) (M t : R) (t0 : 0 ≤ t) (t1 : t ≤ 1)
  (ha : Cmod (a - c) ≤ M) (hb : Cmod (b - c) ≤ M) : Cmod (Csegment a b t - c) ≤ M.
Proof.
  refine (Rle_trans _ _ _ (Csegment_mod a b c t t0 t1) _).
  pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ 1 - t) ha).
  pose proof (Rmult_le_compat_l _ _ _ t0 hb).
  assert (e : (1 - t) * M + t * M = M) by cring_paths.
  linarith.
Qed.

Lemma Cdisc_convex `{lem : ExcludedMiddle} `{ua : Univalence}
  (c z w : C) (r t : R) (hz : Cdisc c r z) (hw : Cdisc c r w)
  (t0 : 0 ≤ t) (t1 : t ≤ 1) : Cdisc c r (Csegment z w t).
Proof.
  unfold Cdisc in *.
  refine (Rle_lt_trans _ (Rmax (Cmod (z - c)) (Cmod (w - c))) _ _ (Rmax_lub_lt _ _ _ hz hw)).
  exact (Csegment_mod_le _ _ _ _ _ t0 t1 (Rmax_l _ _) (Rmax_r _ _)).
Qed.

Section Line.

  (** * 2. The primitive along a line *)

  Lemma between_affine `{lem : ExcludedMiddle} `{ua : Univalence}
    (lo hi u v s : R) (u0 : lo ≤ u) (u1 : u ≤ hi) (v0 : lo ≤ v) (v1 : v ≤ hi)
    (s0 : 0 ≤ s) (s1 : s ≤ 1) : (lo ≤ u + s * (v - u)) * (u + s * (v - u) ≤ hi).
  Proof.
    pose proof (Rmult_le_compat_l _ _ _ s0 v0) as A.
    pose proof (Rmult_le_compat_l _ _ _ s0 v1) as B.
    pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ 1 - s) u0) as C0.
    pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ 1 - s) u1) as D.
    assert (e1 : s * lo + (1 - s) * lo = lo) by cring_paths.
    assert (e2 : s * hi + (1 - s) * hi = hi) by cring_paths.
    assert (e3 : u + s * (v - u) = s * v + (1 - s) * u) by cring_paths.
    rewrite e3. split; linarith.
  Qed.

  (** The primitive of [f] along the line [a + t d] on [[lo, hi]], clamping the
      argument so that the integrand is continuous everywhere. *)
  Theorem segment_line `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (a d : C) (lo hi : R) (hlo : lo ≤ hi)
    (hc : forall t, lo ≤ t -> t ≤ hi -> C_continuous_at f (a + C_of_R t * d))
    : {G : R -> C & forall u v, lo ≤ u -> u ≤ hi -> lo ≤ v -> v ≤ hi
        -> has_segment_integral f (a + C_of_R u * d) (a + C_of_R v * d) (G v - G u)}.
  Proof.
    destruct (path_integrand_continuous f _ _ lo hi (IsC1On_line a d lo hi) hc) as [cr ci].
    pose (pr := fun t => Re (f (a + C_of_R (clamp lo hi t) * d) * d)).
    pose (pi := fun t => Im (f (a + C_of_R (clamp lo hi t) * d) * d)).
    assert (hr : forall t, continuity_pt pr t).
    { intro t. exact (continuity_pt_comp (clamp lo hi) (fun t => Re (f (a + C_of_R t * d) * d)) t
                        (continuity_pt_clamp lo hi t)
                        (cr _ (clamp_lo lo hi t) (clamp_hi lo hi t hlo))). }
    assert (hi' : forall t, continuity_pt pi t).
    { intro t. exact (continuity_pt_comp (clamp lo hi) (fun t => Im (f (a + C_of_R t * d) * d)) t
                        (continuity_pt_clamp lo hi t)
                        (ci _ (clamp_lo lo hi t) (clamp_hi lo hi t hlo))). }
    exists (fun t => Build_C (primitive pr hr lo t) (primitive pi hi' lo t)).
    intros u v u0 u1 v0 v1.
    pose (w := fun s => u + s * (v - u)).
    pose (K' := fun s => Build_C (pr (w s) * (v - u)) (pi (w s) * (v - u))).
    assert (hw : forall s, continuity_pt w s).
    { intro s. exact (derivable_continuous_pt w s _ (derivable_real_line u (v - u) s)). }
    assert (cK : C_continuous_on K' 0 1).
    { split; intros s _ _.
      - exact (continuity_pt_mult _ _ s (continuity_pt_comp w pr s (hw s) (hr _))
                 (continuity_pt_const _ s)).
      - exact (continuity_pt_mult _ _ s (continuity_pt_comp w pi s (hw s) (hi' _))
                 (continuity_pt_const _ s)). }
    pose proof (C_continuous_integrable K' 0 1 (Rlt_le_incl _ _ Rlt_0_1) cK) as pK.
    pose proof (C_has_integral_FTC
                  (fun s => Build_C (primitive pr hr lo (w s)) (primitive pi hi' lo (w s))) K' 0 1 pK
                  (fun s _ _ =>
                     (derivable_pt_lim_comp w (primitive pr hr lo) s _ _ (derivable_real_line u (v - u) s)
                        (derivable_pt_lim_primitive pr hr lo (w s)),
                      derivable_pt_lim_comp w (primitive pi hi' lo) s _ _ (derivable_real_line u (v - u) s)
                        (derivable_pt_lim_primitive pi hi' lo (w s))))) as I.
    cbn beta in I.
    assert (w0 : w 0 = u) by (unfold w; cring_paths).
    assert (w1 : w 1 = v) by (unfold w; cring_paths).
    rewrite w0, w1 in I.
    refine (C_has_integral_agree_open _ _ 0 1 _ (Rlt_le_incl _ _ Rlt_0_1) (fun s s0 s1 => _) I).
    destruct (between_affine lo hi u v s u0 u1 v0 v1 (Rlt_le_incl _ _ s0) (Rlt_le_incl _ _ s1))
      as [b0 b1].
    assert (ec : clamp lo hi (w s) = w s) by exact (clamp_id _ _ _ b0 b1).
    assert (ep : Csegment (a + C_of_R u * d) (a + C_of_R v * d) s = a + C_of_R (w s) * d).
    { apply path_C; unfold w; cbn; cring_paths. }
    unfold K', pr, pi. rewrite ec, ep. unfold Csegment'.
    apply path_C; cbn; cring_paths.
  Qed.
End Line.
