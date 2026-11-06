(** The integral of a compactly supported smooth top form on an oriented atlas with boundary.
    A compact set has a finite partition ([exists_half_partition]); two partitions give one value,
    so the integral exists without choosing one ([half_integral]), and it is that value through
    every partition ([half_integral_eq]). It vanishes on a vanishing form, it is the integral
    through a chart for a form supported in one ([half_integral_chart]), and it is additive
    ([half_integral_plus]).

    Original, the half-space case of [Differential/ManifoldIntegral]. Michor, *Topics in
    Differential Geometry* (2008), author's PDF, 10.3 (p. 125) and 10.7-10.8 (p. 128).

    Contents:
    1. A partition exists
    2. The integral
    3. One chart, and sums

    Layer: Differential.
    Dependencies: LabelSum, HalfAtlas, HalfOrientation, HalfForm, HalfBump, HalfPartition,
    HalfInterior, HalfChartIntegral, HalfPartitionIntegral, ChartSum; Measure SigmaAlgebra, Borel,
    IndicatorReal, Integrable, IntegralLinear, VecSigma, LebesgueVec; Topology Space, FilterLimit,
    Compact; Algebra FreeModule; Reals Axioms, Ring; Hierarchy FinSets, Operations, Notations,
    Subsets, Projective, List; HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Projective List.
From Quince.Reals Require Import Axioms Ring.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space FilterLimit Compact.
From Quince.Measure Require Import SigmaAlgebra Borel IndicatorReal Integrable IntegralLinear VecSigma
  LebesgueVec.
From Quince.Differential Require Import LabelSum ChartSum HalfAtlas HalfOrientation HalfForm HalfBump
  HalfPartition HalfInterior HalfChartIntegral HalfPartitionIntegral.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section HalfIntegral.

  Context `{ExcludedMiddle} `{PropResizing} `{Univalence} `{HasTrChoice 0 nat} {M : Type}
    `{IsTopology M} `{!IsHausdorff M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n.+1)
    (psi : I -> fvec (R := R) n.+1 -> M) (Vc : I -> fvec (R := R) n.+1 -> HProp)
    `{A : !IsHalfAtlas Uc phi psi Vc}.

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

  Lemma ishalfpartitionof_on (K : M -> HProp) (t : list (I * (M -> R)))
    (hb : forall e, InList e t -> IsHalfBumpIn psi Vc (Uc (fst e)) (snd e))
    (h1 : forall p, K p -> sum_list (fun e => snd e p) t = 1)
    (w : hform) (hw : IsSupp w K)
    : IsPart w t.
  Proof.
    refine (hb, fun i y v vy => _).
    destruct (LEM (K (psi i y)) _) as [kp | nk].
    - rewrite (h1 _ kp). ring_paths.
    - rewrite (hw i y vy nk v). ring_paths.
  Qed.

  Theorem exists_half_partition (w : hform) (hc : IsCS w)
    : merely {t : list (I * (M -> R)) & IsPart w t}.
  Proof.
    refine (Trunc_rec _ hc). intros [K [cK hK]].
    refine (Trunc_functor (-1) _ (half_partition_exists Uc phi psi Vc K cK)). intros [t [hb h1]].
    exact (t; ishalfpartitionof_on K t hb h1 w hK).
  Qed.

  (** * 2. The integral *)

  (** The number every partition of [w] gives. *)
  Definition HalfIntegralValue (w : hform) : Type
    := {v : R & forall t, IsPart w t -> pint w t = v}.

  Lemma ishprop_halfintegralvalue (w : hform) (hc : IsCS w) : IsHProp (HalfIntegralValue w).
  Proof.
    apply hprop_allpath. intros [r hr] [r' hr'].
    apply path_sigma_hprop. cbn.
    pose proof (exists_half_partition w hc) as c. strip_truncations. destruct c as [t ht].
    exact ((hr t ht)^ @ hr' t ht).
  Qed.

  Definition half_integral_value (w : hform) (hw : IsHF w) (hs : IsSHF w) (hc : IsCS w)
    (ho : IsOr) : HalfIntegralValue w
    := @Trunc_rec (-1) _ _ (ishprop_halfintegralvalue w hc)
         (fun c : {t : list (I * (M -> R)) & IsPart w t} =>
            (pint w c.1;
             fun t ht => half_partition_integral_unique Uc phi psi Vc w hw hs hc ho t c.1 ht c.2))
         (exists_half_partition w hc).

  (** [∫_M ω], on an oriented atlas with boundary. *)
  Definition half_integral (w : hform) (hw : IsHF w) (hs : IsSHF w) (hc : IsCS w) (ho : IsOr) : R
    := (half_integral_value w hw hs hc ho).1.

  Example half_integral_at (w : hform) (hw : IsHF w) (hs : IsSHF w) (hc : IsCS w) (ho : IsOr)
    : half_integral w hw hs hc ho = (half_integral_value w hw hs hc ho).1
    := idpath.

  Theorem half_integral_eq (w : hform) (hw : IsHF w) (hs : IsSHF w) (hc : IsCS w) (ho : IsOr)
    (t : list (I * (M -> R))) (ht : IsPart w t)
    : half_integral w hw hs hc ho = pint w t.
  Proof. exact ((half_integral_value w hw hs hc ho).2 t ht)^. Qed.

  (** A form that vanishes has integral [0], through the empty partition. *)
  Example half_integral_vanish (w : hform) (hw : IsHF w) (hs : IsSHF w) (hc : IsCS w) (ho : IsOr)
    (hz : forall i y v, Vc i y -> w i y v = 0)
    : half_integral w hw hs hc ho = 0.
  Proof.
    refine (half_integral_eq w hw hs hc ho nil (fun _ e => Empty_rec e, fun i y v vy => _)).
    rewrite (hz i y v vy). ring_paths.
  Qed.

  (** * 3. One chart, and sums *)

  Theorem half_integral_chart (w : hform) (hw : IsHF w) (hs : IsSHF w) (hc : IsCS w) (ho : IsOr)
    (i : I) (K : M -> HProp) (cK : IsCompact K) (sK : subset K (Uc i)) (hK : IsSupp w K)
    : half_integral w hw hs hc ho = cint w i.
  Proof.
    refine (Trunc_rec _ (exists_half_partition w hc)). intros [t ht].
    exact (half_integral_eq w hw hs hc ho t ht
           @ half_partition_integral_chart Uc phi psi Vc w hw hs ho i K cK sK hK t ht).
  Qed.

  Lemma half_chart_integral_mult_plus (a b : hform) (hsa : IsSHF a) (hsb : IsSHF b) (hca : IsCS a)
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
    ring_paths.
  Qed.

  Theorem half_integral_plus (a b : hform) (hwa : IsHF a) (hwb : IsHF b) (hsa : IsSHF a)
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
      rewrite (sa i y vy np v), (sb i y vy np v). ring_paths. }
    rewrite (half_integral_eq _ hw hs hc ho t (ishalfpartitionof_on _ t hb h1 _ sp)),
      (half_integral_eq a hwa hsa hca ho t (ishalfpartitionof_on _ t hb h1 _ sa)),
      (half_integral_eq b hwb hsb hcb ho t (ishalfpartitionof_on _ t hb h1 _ sb)).
    unfold half_partition_integral. rewrite <- sum_list_plus.
    exact (sum_list_ext_in _ _ t (fun e ie =>
             half_chart_integral_mult_plus a b hsa hsb hca hcb _ _ (hb e ie))).
  Qed.

End HalfIntegral.
