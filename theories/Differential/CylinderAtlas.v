(** The cylinder [M × R] of a smooth manifold. [M × R] carries the product
    topology with the metric topology of [R] ([open_mcyl]), and a smooth atlas
    of charts [φᵢ × id] into [Rⁿ⁺¹] ([issmoothatlas_mcyl]), over the same index
    type, with the last coordinate the line. It is Hausdorff when [M] is
    ([ishausdorff_mcyl]). The insertion [p ↦ (p, e)] ([mcyl_ins]) and the
    projection to [M] are smooth maps, and the projection to [R] a smooth
    function.

    Original, following Michor, *Topics in Differential Geometry* (AMS Graduate
    Studies in Mathematics 93, 2008), author's PDF, 1.14 (p. 11), for the second
    factor [R]; Michor's insertion, in the proof of 11.4 (p. 133), is the one
    here with the factors swapped. Over [Analysis/CylinderIntegral]'s [cyl_point]
    and [cyl_over], so that the cylinder operator of [Differential/CylinderOp]
    reads a chart of it directly. Michor's product is again a manifold, second
    countable and metrizable; here [M × R] is shown Hausdorff with a smooth atlas, and
    second countability is not shown.

    Contents:
    1. The charts
    2. Open sets
    3. The atlas
    4. Hausdorff
    5. The insertions and the projections
    6. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Dist Abs AbsTriangle Inequalities Order.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Topology Require Import Space Interior FilterLimit Metric RealMetric ProductTopology.
From Quince.Analysis Require Import Sequences OpenVec OpenSubsets CylinderIntegral Sqrt.
From Quince.Differential Require Import CkOn SmoothOn ModelChart Chart Atlas SmoothMap ClosedBall.

Local Open Scope hierarchy_scope.

(** * 1. The charts *)

Definition open_mcyl `{lem : ExcludedMiddle} `{ua : Univalence}
    {M : Type} `{Open M} : Open (M * R) := @open_prod M R _ open_R.

#[local] Existing Instance open_R.

Definition mcyl_Uc {M : Type} {I : Type} (Uc : I -> M -> HProp) : I -> M * R -> HProp
  := fun i q => Uc i (fst q).

Definition mcyl_phi {M : Type} {n : nat} {I : Type} (phi : I -> M -> fvec (R := R) n)
  : I -> M * R -> fvec (R := R) n.+1
  := fun i q => cyl_point (phi i (fst q)) (snd q).

Definition mcyl_psi {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
  : I -> fvec (R := R) n.+1 -> M * R
  := fun i z => (psi i (fun q => z (inl q)), z (inr tt)).

Definition mcyl_Vc {n : nat} {I : Type} (Vc : I -> fvec (R := R) n -> HProp)
  : I -> fvec (R := R) n.+1 -> HProp
  := fun i => cyl_over (Vc i).

Definition mcyl_ins {M : Type} (e : R) : M -> M * R := fun p => (p, e).

(** * 2. Open sets *)

Section Open.

  Context {n : nat}.

  (** The square of the last coordinate is at most the square of the vector. *)
  Local Lemma last_sqr_le_dot `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : fvec (R := R) n.+1) : k (inr tt) * k (inr tt) ≤ dot k k.
  Proof.
    pose proof (dot_self_nonneg (fun q => k (inl q))) as a.
    change (k (inr tt) * k (inr tt)
            ≤ dot (fun q => k (inl q)) (fun q => k (inl q)) + k (inr tt) * k (inr tt)).
    linarith.
  Qed.

  (** The preimage of an open of [R] under the last coordinate is open. *)
  Lemma isopenvec_last `{lem : ExcludedMiddle} `{ua : Univalence} (B : R -> HProp) (oB : is_open B)
    : IsOpenVec (fun z : fvec (R := R) n.+1 => B (z (inr tt))).
  Proof.
    intros z bz. refine (Trunc_functor (-1) _ (oB _ bz)). intros [[c e] [hb s]].
    pose proof (ball_inside_pos Rdist c (z (inr tt)) e hb) as pd.
    refine ((e - Rdist c (z (inr tt))) * (e - Rdist c (z (inr tt)));
            (Rmult_lt_0_compat _ _ pd pd, fun k hk => s _ _)).
    refine (ball_inside Rdist c (z (inr tt)) e _ _).
    change (Rabs (z (inr tt) - (z (inr tt) + k (inr tt))) < e - Rdist c (z (inr tt))).
    assert (ek : z (inr tt) - (z (inr tt) + k (inr tt)) = - k (inr tt)) by cring_paths.
    rewrite ek, Rabs_Ropp.
    refine (abs_lt_of_sqr_lt _ _ pd _).
    exact (Rle_lt_trans _ _ _ (last_sqr_le_dot k) hk).
  Qed.

End Open.

Section Atlas.

  Context `{PropResizing} {M : Type} `{IsTopology M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp).

  #[local] Hint Extern 0 (Open (M * R)) => exact open_mcyl : typeclass_instances.
  #[local] Instance istopology_R `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsTopology R := istopology_metric Rdist.

  Definition istopology_mcyl `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsTopology (M * R) := istopology_prod.

  #[local] Existing Instance istopology_mcyl.

  (** * 3. The atlas *)

  Local Lemma mcyl_right `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (i : I) (z : fvec (R := R) n.+1) (vz : mcyl_Vc Vc i z)
    : mcyl_phi phi i (mcyl_psi psi i z) = z.
  Proof.
    apply path_forall; intros [l | []].
    - exact (ap10 (modelchart_right (IsModelChart := atlas_chart i) (fun q => z (inl q)) vz) l).
    - reflexivity.
  Qed.

  (** [W] open in [Rⁿ⁺¹] pulls back to a neighbourhood of [(p, t)], through a
      rectangle of half the radius. *)
  Local Lemma mcyl_preimage_open `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (W : fvec (R := R) n.+1 -> HProp) (oW : IsOpenVec W)
    : is_open (mcyl_Uc Uc i ⊓ preimage (mcyl_phi phi i) W).
  Proof.
    apply open_of_neighborhood. intros [p t] [up wp].
    pose proof (open_ball_inside W oW _ wp) as b. strip_truncations. destruct b as [r [pr s]].
    pose proof (Rhalf_pos _ pr) as pd. set (d := r / 2) in *.
    set (O := Uc i ⊓ preimage (phi i) (vec_open_ball (phi i p) d)).
    assert (oO : is_open O).
    { exact (modelchart_open_preimage (IsModelChart := atlas_chart i) _ (isopenvec_open_ball _ d)). }
    refine (tr (prod_subset O (ball Rdist t d); (open_prod_subset _ _ oO (open_ball Rdist t d), _, _))).
    - refine ((up, _), ball_center Rdist t d pd).
      change (dot (phi i p - phi i p) (phi i p - phi i p) < d * d).
      assert (e0 : phi i p - phi i p = 0).
      { apply path_forall; intro q. change (phi i p q - phi i p q = 0). cring_paths. }
      rewrite e0, dot_zero_l. exact (Rmult_lt_0_compat _ _ pd pd).
    - intros [p' t'] [[up' bp'] bt]. refine (up', s _ _).
      change (dot (phi i p' - phi i p) (phi i p' - phi i p) < d * d) in bp'.
      change (Rabs (t - t') < d) in bt.
      pose proof (sqr_lt_of_abs_lt _ _ bt) as bt'.
      change (dot (phi i p' - phi i p) (phi i p' - phi i p) + (t' - t) * (t' - t) < r * r).
      assert (et : (t' - t) * (t' - t) = (t - t') * (t - t')) by cring_paths.
      assert (er : forall a b : R, a + a = b -> b * b = a * a + a * a + a * a + a * a).
      { intros a b h. destruct h. cring_paths. }
      pose proof (Rmult_lt_0_compat _ _ pd pd) as pdd.
      rewrite et, (er d r (Rhalf_sum r)). linarith.
  Qed.

  Local Lemma mcyl_image_open `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (i : I) (O : M * R -> HProp) (oO : is_open O)
    : IsOpenVec (mcyl_Vc Vc i ⊓ preimage (mcyl_psi psi i) O).
  Proof.
    intros z [vz oz]. pose proof (oO _ oz) as b. strip_truncations.
    destruct b as [[[P oP] [Q oQ]] [[hp hq] s]].
    pose proof (modelchart_open_image (IsModelChart := atlas_chart i) P oP) as oa.
    pose proof (isopenvec_meet _ _ (isopenvec_cyl_over _ oa) (isopenvec_last (n := n) Q oQ) z
                  ((vz, hp), hq)) as c.
    refine (Trunc_functor (-1) _ c). intros [r [pr h]]. refine (r; (pr, fun k hk => _)).
    destruct (h k hk) as [[v' p'] q']. exact (v', s (mcyl_psi psi i (z + k)) (p', q')).
  Qed.

  Lemma ischart_mcyl `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (i : I)
    : IsChart (mcyl_Uc Uc i) (mcyl_phi phi i) (mcyl_psi psi i) (mcyl_Vc Vc i).
  Proof.
    snapply Build_IsModelChart.
    - pose proof (continuous_fst (X := M) (Y := R)) as cf.
      exact (continuous_preimage (f := fst) _ (modelchart_open_dom (IsModelChart := atlas_chart i))).
    - exact (isopenvec_cyl_over _ (atlas_open_cod Uc phi psi Vc i)).
    - intros [p t] u. change (Vc i (phi i p)). exact (modelchart_maps_to (IsModelChart := atlas_chart i) p u).
    - intros z v. change (Uc i (psi i (fun q => z (inl q)))).
      exact (modelchart_maps_from (IsModelChart := atlas_chart i) _ (v : Vc i (fun q => z (inl q)))).
    - intros [p t] u.
      exact (path_prod' (modelchart_left (IsModelChart := atlas_chart i) p (u : Uc i p)) idpath).
    - exact (mcyl_right i).
    - exact (mcyl_image_open i).
    - exact (mcyl_preimage_open i).
  Qed.

  (** The domain of a transition of the cylinder is the cylinder over the
      domain of the transition. *)
  Local Lemma mcyl_transition_open `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (i j : I)
    : IsOpenVec (cyl_over (Vc i ⊓ preimage (psi i) (Uc j))).
  Proof.
    exact (isopenvec_cyl_over _ (chart_transition_open (Uc i) (Uc j) (phi i) (phi j) (psi i) (psi j)
                                   (Vc i) (Vc j) (ci := atlas_chart i) (cj := atlas_chart j))).
  Qed.

  (** A smooth map read on the base is smooth on the cylinder over it. *)
  Lemma issmoothmapon_cyl_base `{lem : ExcludedMiddle} `{ua : Univalence}
      (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    : IsSmoothMapOn (cyl_over U) (fun z : fvec (R := R) n.+1 => (fun q => z (inl q)) : fvec (R := R) n).
  Proof.
    intro q. exact (issmoothon_coord _ (isopenvec_cyl_over U oU) (inl q)).
  Qed.

  Local Lemma issmoothon_transition_base `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (i j : I) (a : Fin n)
    : IsSmoothOn (cyl_over (Vc i ⊓ preimage (psi i) (Uc j)))
        (fun z : fvec (R := R) n.+1 => phi j (psi i (fun q => z (inl q))) a).
  Proof.
    pose proof (chart_transition_open (Uc i) (Uc j) (phi i) (phi j) (psi i) (psi j)
                  (Vc i) (Vc j) (ci := atlas_chart i) (cj := atlas_chart j)) as hD.
    exact (issmoothon_compose _ (isopenvec_cyl_over _ hD) _ hD _ (fun y => phi j (psi i y) a)
             (fun z hz => hz) (issmoothmapon_cyl_base _ hD) (atlas_smooth i j a)).
  Qed.

  (** Michor's 1.14, with [R] the second factor. *)
  Definition issmoothatlas_mcyl `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
    : IsSmoothAtlas (mcyl_Uc Uc) (mcyl_phi phi) (mcyl_psi psi) (mcyl_Vc Vc).
  Proof.
    snapply Build_IsSmoothAtlas.
    - exact ischart_mcyl.
    - intros [p t]. refine (Trunc_functor (-1) _ (atlas_cover p)). intros [i u]. exact (i; u).
    - intros i j [a | []].
      + exact (issmoothon_transition_base i j a).
      + exact (issmoothon_coord _ (mcyl_transition_open i j) (inr tt)).
  Qed.

  (** * 4. Hausdorff *)

  Lemma ishausdorff_mcyl `{lem : ExcludedMiddle} `{ua : Univalence}
      `{!IsHausdorff M} : IsHausdorff (M * R).
  Proof.
    intros [x t] [y s] ne.
    destruct (LEM (merely (x = y)) _) as [e | ne'].
    - strip_truncations. destruct e.
      assert (nt : t <> s) by (intro q; destruct q; exact (ne idpath)).
      pose proof (ishausdorff_metric Rdist t s nt) as h. strip_truncations.
      destruct h as [U [V [[[[oU oV] ut] vs] d]]].
      refine (tr (prod_subset ⊤ U; (prod_subset ⊤ V; (open_prod_subset _ _ open_top oU,
                 open_prod_subset _ _ open_top oV, (tt, ut), (tt, vs), _)))).
      intros z [_ uz] [_ vz]. exact (d _ uz vz).
    - assert (nx : x <> y) by (intro q; exact (ne' (tr q))).
      pose proof (hausdorff x y nx) as h. strip_truncations.
      destruct h as [U [V [[[[oU oV] ut] vs] d]]].
      refine (tr (prod_subset U ⊤; (prod_subset V ⊤; (open_prod_subset _ _ oU open_top,
                 open_prod_subset _ _ oV open_top, (ut, tt), (vs, tt), _)))).
      intros z [uz _] [vz _]. exact (d _ uz vz).
  Qed.

  (** * 5. The insertions and the projections *)

  (** Michor's [ins_t], with the factors swapped. *)
  Theorem issmoothmap_mcyl_ins `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (e : R)
    : IsSmoothMap psi Vc (mcyl_Uc Uc) (mcyl_phi phi) (mcyl_ins (M := M) e).
  Proof.
    pose proof (continuous_idmap (X := M)) as c1.
    pose proof (@continuous_const M R _ _ _ _ e) as c2.
    refine (continuous_pair idmap (fun _ => e), _).
    intros i j [a | []].
    - exact (atlas_smooth i j a).
    - exact (issmoothon_const _ (chart_transition_open (Uc i) (Uc j) (phi i) (phi j) (psi i) (psi j)
                                   (Vc i) (Vc j) (ci := atlas_chart i) (cj := atlas_chart j)) e).
  Qed.

  Theorem issmoothmap_mcyl_fst `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
    : IsSmoothMap (mcyl_psi psi) (mcyl_Vc Vc) Uc phi (fst : M * R -> M).
  Proof.
    refine (continuous_fst, _). intros i j a. exact (issmoothon_transition_base i j a).
  Qed.

  Theorem issmoothfunction_mcyl_snd `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
    : IsSmoothFunction (mcyl_psi psi) (mcyl_Vc Vc) (snd : M * R -> R).
  Proof.
    intro i. exact (issmoothon_coord _ (isopenvec_cyl_over _ (atlas_open_cod Uc phi psi Vc i)) (inr tt)).
  Qed.

End Atlas.

(** * 6. Examples *)

Example mcyl_phi_at {M : Type} {n : nat} {I : Type} (phi : I -> M -> fvec (R := R) n) (i : I)
  (p : M) (t : R) : mcyl_phi phi i (p, t) = cyl_point (phi i p) t
  := idpath.

Example mcyl_phi_last {M : Type} {n : nat} {I : Type} (phi : I -> M -> fvec (R := R) n) (i : I)
  (p : M) (t : R) : mcyl_phi phi i (p, t) (inr tt) = t
  := idpath.

Example mcyl_psi_at {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M) (i : I)
  (y : fvec (R := R) n) (t : R) : mcyl_psi psi i (cyl_point y t) = (psi i y, t)
  := idpath.

Example mcyl_Uc_at {M : Type} {I : Type} (Uc : I -> M -> HProp) (i : I) (p : M) (t : R)
  : mcyl_Uc Uc i (p, t) = Uc i p
  := idpath.

Example mcyl_Vc_at {n : nat} {I : Type} (Vc : I -> fvec (R := R) n -> HProp) (i : I)
  (y : fvec (R := R) n) (t : R) : mcyl_Vc Vc i (cyl_point y t) = Vc i y
  := idpath.

Example mcyl_ins_at {M : Type} (e : R) (p : M) : mcyl_ins e p = (p, e)
  := idpath.
