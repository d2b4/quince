(** Finite partitions of a compactly supported top form on an atlas with boundary, and the integral
    through one. A finite partition of [w] ([IsHalfPartitionOf]) is a list of charts with bumps
    inside them whose sum multiplies [w] to itself on each chart's image;
    [half_partition_integral] sums the integrals through the charts. A smooth top form supported
    in a compact part of a chart is integrable through it ([integrable_half_supported]). Two
    partitions give one value on an oriented atlas ([half_partition_integral_unique]), by the
    double sum through the products [ρ σ], each supported in an overlap, and a form supported in
    one chart has the integral through it ([half_partition_integral_chart]).

    Original, the half-space case of [Differential/PartitionIntegral] and [ChartSum], over
    [HalfChartIntegral], [HalfBump] and [PartitionValue]. Michor, *Topics in Differential
    Geometry* (2008), author's PDF, 10.3 (p. 125), the double sum in the lemma there, for one atlas, and 10.7-10.8 (p. 128).
    Michor's [f_α] are a partition of unity indexed by the atlas with [supp(f_α) ⊂ U_α]; a
    partition here is a finite list of bumps, a chart may repeat, and the sum is [1] only where
    [w] is not [0]. Michor states 10.3 and 10.7 for charts without boundary; 10.11
    (pp. 129-130) uses them through charts with boundary.

    Contents:
    1. Integrability
    2. Sums of multiples through one chart
    3. Partitions and their integrals
    4. One value through two partitions

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Projective List CRingTactic.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space Compact.
From Quince.Measure Require Import SigmaAlgebra Borel IndicatorReal Integrable IntegralLinear VecSigma
  LebesgueVec.
From Quince.Differential Require Import Chart LabelSum ChartSum HalfAtlas HalfOrientation
  HalfForm HalfBump HalfInterior HalfChartIntegral PartitionValue.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section HalfPartitionIntegral.

  Context `{HasTrChoice 0 nat} {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n.+1) (psi : I -> fvec (R := R) n.+1 -> M)
    (Vc : I -> fvec (R := R) n.+1 -> HProp).

  Local Notation vec := (fvec (R := R) n.+1).
  Local Notation hform := (half_form (I := I) (n := n) n.+1).
  Local Notation mult := (hform_mult psi).
  Local Notation top := half_top.
  Local Notation cint := (half_chart_integral Vc).
  Local Notation Bump := (IsHalfBumpIn psi Vc).
  Local Notation IsHF := (IsHalfForm Uc phi psi Vc).
  Local Notation IsSHF := (IsSmoothHalfForm Vc).
  Local Notation IsSupp := (IsHalfSupportedIn psi Vc).
  Local Notation IsCS := (IsCompactlySupportedHalf psi Vc).
  Local Notation Int := (fun (u : hform) (i : I) =>
    IsIntegrable (lebesgue_vec n.+1) (fun y => rind (half_interior (Vc i)) y * top u i y)).

  (** * 1. Integrability *)

  Lemma compact_half_chart_image `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      (i : I) (K : M -> HProp) (cK : IsCompact K) (sK : subset K (Uc i))
    : @IsCompact _ (open_fvec n.+1) (subset_image (phi i) K).
  Proof.
    intros J U oU c.
    refine (Trunc_functor (-1) _ (cK J (fun j => Uc i ⊓ preimage (phi i) (U j))
              (fun j => hchart_open_preimage (IsHalfChart := hatlas_chart i) _ (oU j)) _)).
    - intros [l hl]. refine (l; fun y ky => _). strip_truncations. destruct ky as [x [kx p]].
      destruct p. refine (Trunc_functor (-1) _ (hl x kx)). intros [j [ij [_ u]]]. exact (j; (ij, u)).
    - intros x kx. refine (Trunc_functor (-1) _ (c (phi i x) (tr (x; (kx, idpath))))).
      intros [j u]. exact (j; (sK x kx, u)).
  Qed.

  Theorem integrable_half_supported `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (u : hform) (hs : IsSHF u) (i : I) (K : M -> HProp)
    (cK : IsCompact K) (sK : subset K (Uc i)) (hu : IsSupp u K) : Int u i.
  Proof.
    refine (integrable_half_compact (Vc i) (hchart_open_cod (IsHalfChart := hatlas_chart i)) _
              (issmoothhalffun_coefficient Vc u hs i _)
              (subset_image (phi i) K) (compact_half_chart_image i K cK sK) _ _).
    - intros y ky. strip_truncations. destruct ky as [x [kx p]]. destruct p.
      exact (hchart_maps_to (IsHalfChart := hatlas_chart i) x (sK x kx)).
    - intros y hy nk. refine (hu i y hy _ _).
      intro k. apply nk.
      exact (tr (psi i y; (k, hchart_right (IsHalfChart := hatlas_chart i) y hy))).
  Qed.

  (** A multiple by a bump in a chart, of a compactly supported form. *)
  Lemma integrable_half_bump `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (f : M -> R) (w : hform) (i : I) (hs : IsSHF w)
    (hb : Bump (Uc i) f) (hc : IsCS w) : Int (mult f w) i.
  Proof.
    destruct hb as [[sf _] b]. strip_truncations.
    destruct hc as [K [cK hK]], b as [C [[cC sC] hC]].
    refine (integrable_half_supported _ (issmoothhalfform_mult psi Vc f sf w hs) i
              (K ⊓ C) (compact_meet_closed K C cK cC) (fun x kc => sC x (snd kc)) _).
    intros k y vy np v. unfold hform_mult.
    destruct (LEM (K (psi k y)) _) as [kp | nk].
    - assert (nc : ~ C (psi k y)) by exact (fun cp => np (kp, cp)). rewrite (hC _ nc). cring_paths.
    - rewrite (hK k y vy nk v). cring_paths.
  Qed.

  (** * 2. Sums of multiples through one chart *)

  (** The integral sees a form only on the chart's image. *)
  Lemma half_chart_integral_ext `{lem : ExcludedMiddle} `{ua : Univalence} (a b : hform) (i : I)
    (e : forall y, Vc i y -> top a i y = top b i y) : cint a i = cint b i.
  Proof.
    unfold half_chart_integral. apply ap. apply path_forall; intro y.
    destruct (LEM (half_interior (Vc i) y) _) as [hy | ny].
    - rewrite (e y (fst hy)). reflexivity.
    - rewrite (rind_out _ y ny). cring_paths.
  Qed.

  Lemma hform_mult_comm `{ua : Univalence} {k : nat} (f g : M -> R) (a : half_form k)
    : mult f (mult g a) = mult g (mult f a).
  Proof.
    apply path_forall; intro i. apply path_forall; intro y. apply path_forall; intro v.
    change (f (psi i y) * (g (psi i y) * a i y v) = g (psi i y) * (f (psi i y) * a i y v)).
    cring_paths.
  Qed.

  (** In one chart, the integral of a sum of multiples is the sum of their integrals. *)
  Lemma half_chart_integral_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      {J : Type} (s : J -> M -> R) (a : hform) (i : I) (l : list J)
    (hi : forall j, InList j l -> Int (mult (s j) a) i)
    : Int (mult (fun p => list_sum (list_map (fun j => s j p) l)) a) i
      * (cint (mult (fun p => list_sum (list_map (fun j => s j p) l)) a) i
         = list_sum (list_map (fun j => cint (mult (s j) a) i) l)).
  Proof.
    induction l as [| j l IH].
    - assert (e : (fun y => rind (half_interior (Vc i)) y * top (mult (fun _ => 0) a) i y)
                  = fun _ => 0).
      { apply path_forall; intro y. change (rind (half_interior (Vc i)) y * (0 * top a i y) = 0).
        cring_paths. }
      split.
      + change (IsIntegrable (lebesgue_vec n.+1)
                  (fun y => rind (half_interior (Vc i)) y * top (mult (fun _ => 0) a) i y)).
        rewrite e. exact (integrable_zero _).
      + change (integral (lebesgue_vec n.+1)
                  (fun y => rind (half_interior (Vc i)) y * top (mult (fun _ => 0) a) i y) = 0).
        rewrite e. exact (integral_zero _).
    - destruct (IH (fun b ib => hi b (inr ib))) as [il el].
      pose proof (hi j (inl idpath)) as ij.
      assert (e : (fun y => rind (half_interior (Vc i)) y
                     * top (mult (fun p => s j p + list_sum (list_map (fun b => s b p) l)) a) i y)
                  = fun y => rind (half_interior (Vc i)) y * top (mult (s j) a) i y
                     + rind (half_interior (Vc i)) y
                       * top (mult (fun p => list_sum (list_map (fun b => s b p) l)) a) i y).
      { apply path_forall; intro y.
        change (rind (half_interior (Vc i)) y
                  * ((s j (psi i y) + list_sum (list_map (fun b => s b (psi i y)) l)) * top a i y)
                = rind (half_interior (Vc i)) y * (s j (psi i y) * top a i y)
                  + rind (half_interior (Vc i)) y
                    * (list_sum (list_map (fun b => s b (psi i y)) l) * top a i y)).
        cring_paths. }
      split.
      + change (IsIntegrable (lebesgue_vec n.+1) (fun y => rind (half_interior (Vc i)) y
                     * top (mult (fun p => s j p + list_sum (list_map (fun b => s b p) l)) a) i y)).
        rewrite e. exact (integrable_plus _ _ _).
      + change (integral (lebesgue_vec n.+1) (fun y => rind (half_interior (Vc i)) y
                     * top (mult (fun p => s j p + list_sum (list_map (fun b => s b p) l)) a) i y)
                = cint (mult (s j) a) i + list_sum (list_map (fun b => cint (mult (s b) a) i) l)).
        rewrite e, <- el. exact (integral_plus _ _ _).
  Qed.

  (** * 3. Partitions and their integrals *)

  Definition IsHalfPartitionOf `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : hform) (t : list (I * (M -> R))) : Type
    := prod (forall e, InList e t -> Bump (Uc (fst e)) (snd e))
         (forall i y v, Vc i y -> list_sum (list_map (fun e => snd e (psi i y)) t) * w i y v = w i y v).

  Definition half_partition_integral `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : hform) (t : list (I * (M -> R))) : R
    := list_sum (list_map (fun e => cint (mult (snd e) w) (fst e)) t).

  Example ishalfpartitionof_nil `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsHalfPartitionOf (fun _ _ _ => 0) nil.
  Proof.
    refine (fun _ e => Empty_rec e, fun _ _ _ _ => _). change (0 * 0 = 0 :> R). cring_paths.
  Qed.

  Example half_partition_integral_nil `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : hform) : half_partition_integral w nil = 0
    := idpath.

  (** A sum of multiples that fixes [w] on the chart's image splits a multiple of it. *)
  Lemma half_chart_integral_split `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      (w : hform) (hs : IsSHF w) (hc : IsCS w) (f : M -> R) (i : I)
    (hb : Bump (Uc i) f) (t : list (I * (M -> R))) (ht : IsHalfPartitionOf w t)
    : cint (mult f w) i = list_sum (list_map (fun e => cint (mult (snd e) (mult f w)) i) t).
  Proof.
    refine (_ @ snd (half_chart_integral_sum snd (mult f w) i t (fun b ib => _))).
    - apply half_chart_integral_ext. intros y vy.
      change (f (psi i y) * top w i y
              = list_sum (list_map (fun e => snd e (psi i y)) t) * (f (psi i y) * top w i y)).
      refine ((ap (fun r => f (psi i y) * r) (snd ht i y _ vy))^ @ _).
      change (f (psi i y) * (list_sum (list_map (fun e => snd e (psi i y)) t) * top w i y)
              = list_sum (list_map (fun e => snd e (psi i y)) t) * (f (psi i y) * top w i y)).
      cring_paths.
    - rewrite (hform_mult_comm (snd b) f w).
      refine (integrable_half_bump f _ i
                (issmoothhalfform_mult psi Vc _ (fst (fst (fst ht b ib))) w hs) hb _).
      refine (Trunc_functor (-1) (fun c => (c.1; (fst c.2, _))) hc).
      refine (fun k y vy ny v => _). unfold hform_mult. rewrite (snd c.2 k y vy ny v). cring_paths.
  Qed.

  (** Over the overlap of two bumps, one value through both charts. *)
  Lemma half_chart_integral_swap `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (w : hform) (hw : IsHF w) (hs : IsSHF w)
    (ho : IsOrientedHalfAtlas Uc phi psi Vc) (f g : M -> R) (i j : I) (hf : Bump (Uc i) f)
    (hg : Bump (Uc j) g)
    : cint (mult g (mult f w)) i = cint (mult f (mult g w)) j.
  Proof.
    rewrite (hform_mult_comm f g w).
    refine (half_chart_integral_transition Uc phi psi Vc _
              (ishalfform_mult Uc phi psi Vc g _ (ishalfform_mult Uc phi psi Vc f w hw))
              (issmoothhalfform_mult psi Vc g (fst (fst hg)) _
                 (issmoothhalfform_mult psi Vc f (fst (fst hf)) w hs)) i j _ ho).
    pose proof (snd hf) as bf. pose proof (snd hg) as bg. strip_truncations.
    destruct bf as [C [[_ sC] hC]], bg as [D [[_ sD] hD]].
    intros k y _ np v. change (g (psi k y) * (f (psi k y) * w k y v) = 0).
    destruct (LEM (Uc i (psi k y)) _) as [ui | ni].
    - destruct (LEM (Uc j (psi k y)) _) as [uj | nj].
      + destruct (np (ui, uj)).
      + rewrite (hD _ (fun d => nj (sD _ d))). cring_paths.
    - rewrite (hC _ (fun c => ni (sC _ c))). cring_paths.
  Qed.

  (** * 4. One value through two partitions *)

  Theorem half_partition_integral_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (w : hform) (hw : IsHF w) (hs : IsSHF w) (hc : IsCS w)
    (ho : IsOrientedHalfAtlas Uc phi psi Vc) (t u : list (I * (M -> R)))
    (ht : IsHalfPartitionOf w t) (hu : IsHalfPartitionOf w u)
    : half_partition_integral w t = half_partition_integral w u.
  Proof.
    exact (partition_value_unique cint mult (fun i f => Bump (Uc i) f) w
             (IsHalfPartitionOf w) (fun s hp => fst hp)
             (fun f i hb s hp => half_chart_integral_split w hs hc f i hb s hp)
             (fun f g i j hf hg => half_chart_integral_swap w hw hs ho f g i j hf hg) t u ht hu).
  Qed.

  (** A form supported in one chart has the integral through it. *)
  Theorem half_partition_integral_chart `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (w : hform) (hw : IsHF w) (hs : IsSHF w)
    (ho : IsOrientedHalfAtlas Uc phi psi Vc) (i : I) (K : M -> HProp) (cK : IsCompact K)
    (sK : subset K (Uc i)) (hK : IsSupp w K) (t : list (I * (M -> R)))
    (ht : IsHalfPartitionOf w t)
    : half_partition_integral w t = cint w i.
  Proof.
    refine (_ @ half_chart_integral_ext (mult (fun p => list_sum (list_map (fun e => snd e p) t)) w) w i
                  (fun y vy => snd ht i y _ vy)).
    refine (_ @ (snd (half_chart_integral_sum snd w i t (fun b ib => _)))^).
    - refine (list_sum_map_ext _ _ t (fun b ib => _)).
      refine (half_chart_integral_transition Uc phi psi Vc _
                (ishalfform_mult Uc phi psi Vc _ w hw)
                (issmoothhalfform_mult psi Vc _ (fst (fst (fst ht b ib))) w hs) _ i _ ho).
      pose proof (snd (fst ht b ib)) as bb. strip_truncations. destruct bb as [C [[_ sC] hC]].
      intros k y vy np v. change (snd b (psi k y) * w k y v = 0).
      destruct (LEM (Uc (fst b) (psi k y)) _) as [ub | nb].
      + destruct (LEM (K (psi k y)) _) as [kp | nk].
        * destruct (np (ub, sK _ kp)).
        * rewrite (hK k y vy nk v). cring_paths.
      + rewrite (hC _ (fun c => nb (sC _ c))). cring_paths.
    - refine (integrable_half_supported _
                (issmoothhalfform_mult psi Vc _ (fst (fst (fst ht b ib))) w hs) i K cK sK _).
      intros k y vy ny v. unfold hform_mult. rewrite (hK k y vy ny v). cring_paths.
  Qed.

End HalfPartitionIntegral.
