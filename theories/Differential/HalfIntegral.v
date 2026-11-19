(** The integral of a compactly supported smooth top form on an oriented atlas with boundary.
    A compact set has a finite partition ([exists_half_partition]); two partitions give one value,
    so the integral exists without choosing one ([half_integral]), and it is that value through
    every partition ([half_integral_eq]). It vanishes on a vanishing form, it is the integral
    through a chart for a form supported in one ([half_integral_chart]), and it is additive
    ([half_integral_plus]).

    Original, the half-space case of [Differential/ManifoldIntegral], over
    [PartitionValue]. Michor, *Topics in
    Differential Geometry* (2008), author's PDF, 10.3 (p. 125) and 10.7-10.8 (p. 128), through
    every finite partition of [HalfPartitionIntegral] where Michor takes a partition of unity
    indexed by the atlas. Michor states 10.3 and 10.7 for manifolds without boundary; 10.11
    (pp. 129-130) uses [∫_M] on a manifold with boundary without restating it.

    Contents:
    1. A partition exists
    2. The integral
    3. One chart, and sums

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Projective List CRingTactic.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space FilterLimit Compact.
From Quince.Measure Require Import Borel IndicatorReal Integrable IntegralLinear VecSigma
  LebesgueVec.
From Quince.Differential Require Import LabelSum ChartSum HalfAtlas HalfOrientation HalfForm HalfBump
  HalfPartition HalfInterior HalfChartIntegral HalfPartitionIntegral PartitionValue.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section HalfIntegral.

  Context `{PropResizing} `{HasTrChoice 0 nat} {M : Type} `{IsTopology M} `{!IsHausdorff M} {n : nat}
    {I : Type} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n.+1)
    (psi : I -> fvec (R := R) n.+1 -> M) (Vc : I -> fvec (R := R) n.+1 -> HProp).

  Local Notation hform := (half_form (I := I) (n := n) n.+1).
  Local Notation mult := (hform_mult psi).
  Local Notation cint := (half_chart_integral Vc).
  Local Notation pint := (half_partition_integral psi Vc).
  Local Notation IsPart := (IsHalfPartitionOf Uc psi Vc).
  Local Notation IsHF := (IsHalfForm Uc phi psi Vc).
  Local Notation IsSHF := (IsSmoothHalfForm Vc).
  Local Notation IsSupp := (IsHalfSupportedIn psi Vc).
  Local Notation IsCS := (IsCompactlySupportedHalf psi Vc).
  Local Notation IsOr := (IsOrientedHalfAtlas Uc phi psi Vc).

  (** * 1. A partition exists *)

  Lemma ishalfpartitionof_on `{lem : ExcludedMiddle} `{ua : Univalence}
      (K : M -> HProp) (t : list (I * (M -> R)))
    (hb : forall e, InList e t -> IsHalfBumpIn psi Vc (Uc (fst e)) (snd e))
    (h1 : forall p, K p -> list_sum (list_map (fun e => snd e p) t) = 1)
    (w : hform) (hw : IsSupp w K)
    : IsPart w t.
  Proof.
    refine (hb, fun i y v vy => _).
    destruct (LEM (K (psi i y)) _) as [kp | nk].
    - rewrite (h1 _ kp). cring_paths.
    - rewrite (hw i y vy nk v). cring_paths.
  Qed.

  Theorem exists_half_partition `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (w : hform) (hc : IsCS w)
    : merely {t : list (I * (M -> R)) & IsPart w t}.
  Proof.
    refine (Trunc_rec _ hc). intros [K [cK hK]].
    refine (Trunc_functor (-1) _ (half_partition_exists Uc phi psi Vc K cK)). intros [t [hb h1]].
    exact (t; ishalfpartitionof_on K t hb h1 w hK).
  Qed.

  (** * 2. The integral *)

  (** The number every partition of [w] gives. *)
  Definition HalfIntegralValue `{lem : ExcludedMiddle} `{ua : Univalence} (w : hform) : Type
    := PartitionValue cint mult IsPart w.

  Lemma ishprop_halfintegralvalue `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (w : hform) (hc : IsCS w) : IsHProp (HalfIntegralValue w).
  Proof. exact (ishprop_partitionvalue cint mult IsPart w (exists_half_partition w hc)). Qed.

  Definition half_integral_value `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (w : hform) (hw : IsHF w) (hs : IsSHF w) (hc : IsCS w)
    (ho : IsOr) : HalfIntegralValue w
    := partition_value_of cint mult IsPart w (exists_half_partition w hc)
         (fun t u ht hu => half_partition_integral_unique Uc phi psi Vc w hw hs hc ho t u ht hu).

  (** [∫_M ω], on an oriented atlas with boundary. *)
  Definition half_integral `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      (w : hform) (hw : IsHF w) (hs : IsSHF w) (hc : IsCS w) (ho : IsOr) : R
    := (half_integral_value w hw hs hc ho).1.

  Example half_integral_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      (w : hform) (hw : IsHF w) (hs : IsSHF w) (hc : IsCS w) (ho : IsOr)
    : half_integral w hw hs hc ho = (half_integral_value w hw hs hc ho).1
    := idpath.

  Theorem half_integral_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      (w : hform) (hw : IsHF w) (hs : IsSHF w) (hc : IsCS w) (ho : IsOr)
    (t : list (I * (M -> R))) (ht : IsPart w t)
    : half_integral w hw hs hc ho = pint w t.
  Proof. exact (partition_value_of_eq cint mult IsPart w _ _ t ht). Qed.

  (** A form that vanishes has integral [0], through the empty partition. *)
  Example half_integral_vanish `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      (w : hform) (hw : IsHF w) (hs : IsSHF w) (hc : IsCS w) (ho : IsOr)
    (hz : forall i y v, Vc i y -> w i y v = 0)
    : half_integral w hw hs hc ho = 0.
  Proof.
    refine (half_integral_eq w hw hs hc ho nil (fun _ e => Empty_rec e, fun i y v vy => _)).
    rewrite (hz i y v vy). cring_paths.
  Qed.

  (** * 3. One chart, and sums *)

  Theorem half_integral_chart `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      (w : hform) (hw : IsHF w) (hs : IsSHF w) (hc : IsCS w) (ho : IsOr)
    (i : I) (K : M -> HProp) (cK : IsCompact K) (sK : subset K (Uc i)) (hK : IsSupp w K)
    : half_integral w hw hs hc ho = cint w i.
  Proof.
    exact (partition_value_of_const cint mult IsPart w _ _ (cint w i)
             (fun t ht => half_partition_integral_chart Uc phi psi Vc w hw hs ho i K cK sK hK t ht)).
  Qed.

  Lemma half_chart_integral_mult_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (a b : hform) (hsa : IsSHF a) (hsb : IsSHF b) (hca : IsCS a)
    (hcb : IsCS b) (f : M -> R) (i : I) (hf : IsHalfBumpIn psi Vc (Uc i) f)
    : cint (mult f (hform_plus a b)) i = cint (mult f a) i + cint (mult f b) i.
  Proof.
    pose proof (integrable_half_bump Uc phi psi Vc f a i hsa hf hca) as ia.
    pose proof (integrable_half_bump Uc phi psi Vc f b i hsb hf hcb) as ib.
    cbn beta in ia, ib.
    refine (_ @ integral_plus (lebesgue_vec n.+1)
                  (fun y => rind (half_interior (Vc i)) y * half_top (mult f a) i y)
                  (fun y => rind (half_interior (Vc i)) y * half_top (mult f b) i y)).
    unfold half_chart_integral. apply ap. apply path_forall; intro y.
    change (rind (half_interior (Vc i)) y
              * (f (psi i y) * (half_top a i y + half_top b i y))
            = rind (half_interior (Vc i)) y * (f (psi i y) * half_top a i y)
              + rind (half_interior (Vc i)) y * (f (psi i y) * half_top b i y)).
    cring_paths.
  Qed.

  Theorem half_integral_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (a b : hform) (hwa : IsHF a) (hwb : IsHF b) (hsa : IsSHF a)
    (hsb : IsSHF b) (hca : IsCS a) (hcb : IsCS b) (hw : IsHF (hform_plus a b))
    (hs : IsSHF (hform_plus a b)) (hc : IsCS (hform_plus a b)) (ho : IsOr)
    : half_integral (hform_plus a b) hw hs hc ho
      = half_integral a hwa hsa hca ho + half_integral b hwb hsb hcb ho.
  Proof.
    refine (Trunc_rec _ hca). intros [K [cK hK]].
    refine (Trunc_rec _ hcb). intros [L [cL hL]].
    refine (Trunc_rec _ (half_partition_exists Uc phi psi Vc (join K L) (compact_join K L cK cL))).
    intros [t [hb h1]].
    assert (sa : IsSupp a (join K L)).
    { intros i y vy np v. exact (hK i y vy (fun k => np (tr (inl k))) v). }
    assert (sb : IsSupp b (join K L)).
    { intros i y vy np v. exact (hL i y vy (fun k => np (tr (inr k))) v). }
    assert (sp : IsSupp (hform_plus a b) (join K L)).
    { intros i y vy np v. unfold hform_plus.
      rewrite (sa i y vy np v), (sb i y vy np v). cring_paths. }
    rewrite (half_integral_eq _ hw hs hc ho t (ishalfpartitionof_on _ t hb h1 _ sp)),
      (half_integral_eq a hwa hsa hca ho t (ishalfpartitionof_on _ t hb h1 _ sa)),
      (half_integral_eq b hwb hsb hcb ho t (ishalfpartitionof_on _ t hb h1 _ sb)).
    exact (partition_value_plus cint mult a b _ t (fun e ie =>
             half_chart_integral_mult_plus a b hsa hsb hca hcb _ _ (hb e ie))).
  Qed.

End HalfIntegral.
