(** The integral of a compactly supported smooth top form on a manifold with an
    oriented atlas, Michor's [∫_M ω = Σ_α ∫_{u_α(U_α)} f_α ω^α dy¹ ∧ … ∧ dyᵐ]. Every finite
    partition gives the one number ([manifold_integral], [manifold_integral_eq]); a form supported
    in one chart has the integral through it ([manifold_integral_chart]); the integral is additive
    ([manifold_integral_plus]). Independence of the atlas is the next row.

    Original, over [Differential/PartitionIntegral] and [PartitionExists]. Michor, *Topics in
    Differential Geometry* (2008), author's PDF, 10.3 (p. 125), and 10.7 (p. 128).

    Contents:
    1. The integral

    Layer: Differential.
    Dependencies: Chart, Atlas, ManifoldForm, SmoothForm, Orientation, BumpCover, Partition,
    LabelSum, ChartIntegral, CompactIntegrable, FormChart, ChartSum, PartitionIntegral, PartitionExists; Measure SigmaAlgebra, Borel,
    MeasurableReal, IndicatorReal, Integrable, IntegralLinear, VecSigma, LebesgueVec; Topology
    Space, FilterLimit, Compact, Interior; Algebra FreeModule; Reals Axioms, Derived, Ring, Order;
    Hierarchy FinSets, Operations, Notations, Subsets, Projective, RangeSum, List; HoTT Basics,
    Types, Truncations, ExcludedMiddle, Universes.TruncType, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Projective RangeSum List.
From Quince.Reals Require Import Axioms Derived Ring Order.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space FilterLimit Compact Interior.
From Quince.Measure Require Import SigmaAlgebra Borel MeasurableReal IndicatorReal Integrable
  IntegralLinear VecSigma LebesgueVec.
From Quince.Differential Require Import Chart Atlas ManifoldForm FormChart SmoothForm Orientation
  BumpCover Partition LabelSum ChartIntegral CompactIntegrable ChartSum PartitionIntegral PartitionExists.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The integral *)

Section ManifoldIntegral.

  Context `{ExcludedMiddle} `{PropResizing} `{Univalence} `{HasTrChoice 0 nat} {M : Type}
    `{IsTopology M} `{!IsHausdorff M} `{!IsSecondCountable M} {n : nat} {I : Type} `{IsHSet I}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}.

  Local Notation mult := (mform_mult psi Vc).
  Local Notation top := (chart_top Uc phi psi Vc).
  Local Notation cint := (chart_integral Uc phi psi Vc).
  Local Notation pint := (partition_integral Uc phi psi Vc).
  Local Notation IsPart := (IsPartitionOf Uc psi Vc).
  Local Notation IsCS := (IsCompactlySupported psi Vc).

  (** The number every partition of [w] gives. *)
  Definition IntegralValue (w : manifold_form psi Vc n) : Type
    := {v : R & forall t, IsPart w t -> pint w t = v}.

  Lemma ishprop_integralvalue (w : manifold_form psi Vc n) (hc : IsCS w)
    : IsHProp (IntegralValue w).
  Proof.
    apply hprop_allpath. intros [r hr] [r' hr'].
    apply path_sigma_hprop. cbn.
    pose proof (exists_partition Uc phi psi Vc w hc) as c. strip_truncations. destruct c as [t ht].
    exact ((hr t ht)^ @ hr' t ht).
  Qed.

  Definition manifold_integral_value (w : manifold_form psi Vc n) (hw : IsManifoldForm psi Vc w)
    (hs : IsSmoothForm Uc phi psi Vc w) (hc : IsCS w) (ho : IsOrientedAtlas Uc phi psi Vc)
    : IntegralValue w
    := @Trunc_rec (-1) _ _ (ishprop_integralvalue w hc)
         (fun c : {t : list (I * (M -> R)) & IsPart w t} =>
            (pint w c.1;
             fun t ht => partition_integral_unique Uc phi psi Vc w hw hs hc ho t c.1 ht c.2))
         (exists_partition Uc phi psi Vc w hc).

  (** Michor's [∫_M ω], on an oriented atlas. *)
  Definition manifold_integral (w : manifold_form psi Vc n) (hw : IsManifoldForm psi Vc w)
    (hs : IsSmoothForm Uc phi psi Vc w) (hc : IsCS w) (ho : IsOrientedAtlas Uc phi psi Vc) : R
    := (manifold_integral_value w hw hs hc ho).1.

  Example manifold_integral_at (w : manifold_form psi Vc n) (hw : IsManifoldForm psi Vc w)
    (hs : IsSmoothForm Uc phi psi Vc w) (hc : IsCS w) (ho : IsOrientedAtlas Uc phi psi Vc)
    : manifold_integral w hw hs hc ho = (manifold_integral_value w hw hs hc ho).1
    := idpath.

  Theorem manifold_integral_eq (w : manifold_form psi Vc n) (hw : IsManifoldForm psi Vc w)
    (hs : IsSmoothForm Uc phi psi Vc w) (hc : IsCS w) (ho : IsOrientedAtlas Uc phi psi Vc)
    (t : list (I * (M -> R))) (ht : IsPart w t)
    : manifold_integral w hw hs hc ho = pint w t.
  Proof. exact ((manifold_integral_value w hw hs hc ho).2 t ht)^. Qed.

  (** A form that vanishes has integral [0], through the empty partition. *)
  Example manifold_integral_vanish (w : manifold_form psi Vc n) (hw : IsManifoldForm psi Vc w)
    (hs : IsSmoothForm Uc phi psi Vc w) (hc : IsCS w) (ho : IsOrientedAtlas Uc phi psi Vc)
    (hz : forall p v, w p v = 0)
    : manifold_integral w hw hs hc ho = 0.
  Proof.
    refine (manifold_integral_eq w hw hs hc ho nil (fun _ e => Empty_rec e, fun p v => _)).
    rewrite (hz p v). ring_paths.
  Qed.

  (** A form supported in one chart has the integral through that chart. *)
  Theorem manifold_integral_chart (w : manifold_form psi Vc n) (hw : IsManifoldForm psi Vc w)
    (hs : IsSmoothForm Uc phi psi Vc w) (hc : IsCS w) (ho : IsOrientedAtlas Uc phi psi Vc) (i : I)
    (K : M -> HProp) (cK : IsCompact K) (sK : subset K (Uc i)) (hK : IsSupportedIn psi Vc w K)
    : manifold_integral w hw hs hc ho = cint w i.
  Proof.
    refine (Trunc_rec _ (exists_partition Uc phi psi Vc w hc)). intros [t ht].
    exact (manifold_integral_eq w hw hs hc ho t ht
           @ partition_integral_chart Uc phi psi Vc w hw hs ho i K cK sK hK t ht).
  Qed.

  Lemma chart_integral_mult_plus (a b : manifold_form psi Vc n) (hsa : IsSmoothForm Uc phi psi Vc a)
    (hsb : IsSmoothForm Uc phi psi Vc b) (hca : IsCS a) (hcb : IsCS b) (f : M -> R) (i : I)
    (hf : IsBumpIn psi Vc (Uc i) f)
    : cint (mult f (mform_plus psi Vc a b)) i = cint (mult f a) i + cint (mult f b) i.
  Proof.
    pose proof (integrable_bump Uc phi psi Vc f a i hsa hf hca) as ia.
    pose proof (integrable_bump Uc phi psi Vc f b i hsb hf hcb) as ib.
    refine (_ @ integral_plus (lebesgue_vec n) _ _).
    unfold chart_integral. apply ap. apply path_forall; intro y.
    destruct (LEM (Vc i y) _) as [hy | ny].
    - rewrite !(rind_in (Vc i) y hy).
      unfold chart_top. rewrite !(chart_form_mult Uc phi psi Vc f _ i y hy),
        (chart_form_plus Uc phi psi Vc a b i y hy). ring_paths.
    - rewrite !(rind_out (Vc i) y ny). ring_paths.
  Qed.

  Theorem manifold_integral_plus (a b : manifold_form psi Vc n) (hwa : IsManifoldForm psi Vc a)
    (hwb : IsManifoldForm psi Vc b) (hsa : IsSmoothForm Uc phi psi Vc a)
    (hsb : IsSmoothForm Uc phi psi Vc b) (hca : IsCS a) (hcb : IsCS b)
    (hw : IsManifoldForm psi Vc (mform_plus psi Vc a b))
    (hs : IsSmoothForm Uc phi psi Vc (mform_plus psi Vc a b))
    (hc : IsCS (mform_plus psi Vc a b)) (ho : IsOrientedAtlas Uc phi psi Vc)
    : manifold_integral (mform_plus psi Vc a b) hw hs hc ho
      = manifold_integral a hwa hsa hca ho + manifold_integral b hwb hsb hcb ho.
  Proof.
    refine (Trunc_rec _ hca). intros [K [cK hK]].
    refine (Trunc_rec _ hcb). intros [L [cL hL]].
    refine (Trunc_rec _ (exists_partition_on Uc phi psi Vc (join K L) (compact_join K L cK cL))).
    intros [t [hb h1]].
    assert (sa : IsSupportedIn psi Vc a (join K L)).
    { intros p np v. exact (hK p (fun k => np (tr (inl k))) v). }
    assert (sb : IsSupportedIn psi Vc b (join K L)).
    { intros p np v. exact (hL p (fun k => np (tr (inr k))) v). }
    assert (sp : IsSupportedIn psi Vc (mform_plus psi Vc a b) (join K L)).
    { intros p np v. change (a p v + b p v = 0). rewrite (sa p np v), (sb p np v). ring_paths. }
    rewrite (manifold_integral_eq _ hw hs hc ho t (ispartitionof_on Uc psi Vc _ t hb h1 _ sp)),
      (manifold_integral_eq a hwa hsa hca ho t (ispartitionof_on Uc psi Vc _ t hb h1 _ sa)),
      (manifold_integral_eq b hwb hsb hcb ho t (ispartitionof_on Uc psi Vc _ t hb h1 _ sb)).
    unfold partition_integral. rewrite <- sum_list_plus.
    exact (sum_list_ext_in _ _ t (fun e ie =>
             chart_integral_mult_plus a b hsa hsb hca hcb _ _ (hb e ie))).
  Qed.

End ManifoldIntegral.
