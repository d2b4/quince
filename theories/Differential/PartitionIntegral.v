(** Finite partitions of a compactly supported top form, and the integral through one.
    A finite partition of [w] ([IsPartitionOf]) is a list of charts with bumps inside them whose
    sum multiplies [w] to itself; [partition_integral] sums the integrals through the charts. Two
    partitions give one value on an oriented atlas ([partition_integral_unique]), by the double
    sum through the products [ρ σ], each supported in an overlap.

    Original, over [Differential/ChartSum], [CompactIntegrable], [Orientation] and
    [PartitionValue], whose double sum gives [partition_integral_unique]. Michor,
    *Topics in Differential Geometry* (2008), author's PDF, 10.3 (p. 125), the double sum in the
    lemma there, for one atlas, and 10.7 (p. 128), the oriented integral. Michor's [f_α] are a
    partition of unity indexed by the atlas with [supp(f_α) ⊂ U_α]; a partition here is a finite
    list of bumps, a chart may repeat, and the sum is [1] only where [w] is not [0].

    Contents:
    1. Partitions and their integrals
    2. One value through two partitions

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Projective List CRingTactic.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space Compact.
From Quince.Measure Require Import Borel MeasurableReal IndicatorReal Integrable
  IntegralLinear VecSigma LebesgueVec.
From Quince.Differential Require Import Chart Atlas ManifoldForm SmoothForm Orientation
  BumpCover LabelSum ChartIntegral CompactIntegrable ChartSum PartitionValue.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section PartitionIntegral.

  Context `{HasTrChoice 0 nat} {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp).

  Local Notation mult := (mform_mult psi Vc).
  Local Notation top := (chart_top Uc phi psi Vc).
  Local Notation cint := (chart_integral Uc phi psi Vc).

  (** * 1. Partitions and their integrals *)

  (** A chart with a bump inside it, each; on [w], their sum acts as [1]. *)
  Definition IsPartitionOf `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : manifold_form psi Vc n) (t : list (I * (M -> R))) : Type
    := (forall e, InList e t -> IsBumpIn psi Vc (Uc (fst e)) (snd e))
       * (forall p v, list_sum (list_map (fun e => snd e p) t) * w p v = w p v).

  Definition partition_integral `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (w : manifold_form psi Vc n) (t : list (I * (M -> R))) : R
    := list_sum (list_map (fun e => cint (mult (snd e) w) (fst e)) t).

  (** [w] vanishes off a compact set. *)
  Definition IsCompactlySupported `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : manifold_form psi Vc n) : Type
    := merely {K : M -> HProp & (IsCompact K * IsSupportedIn psi Vc w K)%type}.

  Global Instance ishprop_iscompactlysupported `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : manifold_form psi Vc n)
    : IsHProp (IsCompactlySupported w) := _.

  Example ispartitionof_nil `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsPartitionOf (fun _ _ => 0) nil.
  Proof.
    refine (fun _ e => Empty_rec e, fun _ _ => _). change (0 * 0 = 0). cring_paths.
  Qed.

  Example partition_integral_nil `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (w : manifold_form psi Vc n) : partition_integral w nil = 0
    := idpath.

  Example iscompactlysupported_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsCompactlySupported (fun _ _ => 0)
    := tr (bot; (compact_bot, fun _ _ _ => idpath)).

  (** A multiple by a bump inside [Uc i] of a form vanishing off a compact set is integrable
      through [i]. *)
  Lemma integrable_bump `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (f : M -> R) (w : manifold_form psi Vc n) (i : I)
    (hs : IsSmoothForm Uc phi psi Vc w) (hb : IsBumpIn psi Vc (Uc i) f)
    (hc : IsCompactlySupported w)
    : IsIntegrable (lebesgue_vec n) (fun y => rind (Vc i) y * top (mult f w) i y).
  Proof.
    destruct hb as [[sf _] b]. strip_truncations.
    destruct hc as [K [cK hK]], b as [C [[cC sC] hC]].
    refine (integrable_chart_top Uc phi psi Vc _ (issmoothform_mult Uc phi psi Vc f sf w hs) i
              (K ⊓ C) (compact_meet_closed K C cK cC) (fun x kc => sC x (snd kc)) _).
    intros p np v. change (f p * w p v = 0).
    destruct (LEM (K p) _) as [kp | nk].
    - assert (nc : ~ C p) by exact (fun cp => np (kp, cp)). rewrite (hC p nc). cring_paths.
    - rewrite (hK p nk v). cring_paths.
  Qed.

  (** * 2. One value through two partitions *)

  (** The integral through a chart splits over any smooth family that acts as [1] on [w]. *)
  Lemma chart_integral_split_family `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (w : manifold_form psi Vc n)
    (hs : IsSmoothForm Uc phi psi Vc w) (hc : IsCompactlySupported w) (f : M -> R) (i : I)
    (hb : IsBumpIn psi Vc (Uc i) f) {K : Type} (s : K -> M -> R) (l : list K)
    (hf : forall b, InList b l -> IsSmoothFunction psi Vc (s b))
    (h1 : forall p v, list_sum (list_map (fun b => s b p) l) * w p v = w p v)
    : cint (mult f w) i = list_sum (list_map (fun b => cint (mult (s b) (mult f w)) i) l).
  Proof.
    assert (e : mult (fun p => list_sum (list_map (fun b => s b p) l)) (mult f w) = mult f w).
    { apply path_forall; intro p. apply path_forall; intro v.
      change (list_sum (list_map (fun b => s b p) l) * (f p * w p v) = f p * w p v).
      refine (_ @ ap (fun r => f p * r) (h1 p v)). cring_paths. }
    refine ((ap (fun u => cint u i) e)^ @ snd (chart_integral_sum Uc phi psi Vc s (mult f w) i l (fun b ib => _))).
    rewrite (mform_mult_comm psi Vc (s b) f w).
    refine (integrable_bump f _ i (issmoothform_mult Uc phi psi Vc _ (hf b ib) w hs) hb _).
    refine (Trunc_functor (-1) (fun c => (c.1; (fst c.2, _))) hc).
    exact (issupportedin_mult_l psi Vc _ w _ (snd c.2)).
  Qed.

  (** Over a second partition. *)
  Lemma chart_integral_split `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (w : manifold_form psi Vc n) (hs : IsSmoothForm Uc phi psi Vc w)
    (hc : IsCompactlySupported w) (f : M -> R) (i : I) (hb : IsBumpIn psi Vc (Uc i) f)
    (t : list (I * (M -> R))) (ht : IsPartitionOf w t)
    : cint (mult f w) i = list_sum (list_map (fun e => cint (mult (snd e) (mult f w)) i) t).
  Proof.
    exact (chart_integral_split_family w hs hc f i hb snd t
             (fun b ib => fst (fst (fst ht b ib))) (snd ht)).
  Qed.

  (** Over the overlap of two bumps, one value through both charts. *)
  Lemma chart_integral_swap `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (w : manifold_form psi Vc n) (hw : IsManifoldForm psi Vc w)
    (hs : IsSmoothForm Uc phi psi Vc w) (ho : IsOrientedAtlas Uc phi psi Vc)
    (f g : M -> R) (i j : I) (hf : IsBumpIn psi Vc (Uc i) f) (hg : IsBumpIn psi Vc (Uc j) g)
    : cint (mult g (mult f w)) i = cint (mult f (mult g w)) j.
  Proof.
    rewrite (mform_mult_comm psi Vc f g w).
    refine (chart_integral_transition Uc phi psi Vc i
              j _ (ismanifoldform_mult psi Vc g _ (ismanifoldform_mult psi Vc f w hw)) _ ho
              (issmoothform_mult Uc phi psi Vc g (fst (fst hg)) _
                 (issmoothform_mult Uc phi psi Vc f (fst (fst hf)) w hs))).
    pose proof (snd hf) as bf. pose proof (snd hg) as bg. strip_truncations.
    destruct bf as [C [[_ sC] hC]], bg as [D [[_ sD] hD]].
    intros p np v. change (g p * (f p * w p v) = 0).
    destruct (LEM (Uc i p) _) as [ui | ni].
    - destruct (LEM (Uc j p) _) as [uj | nj].
      + destruct (np (ui, uj)).
      + rewrite (hD p (fun dp => nj (sD p dp))). cring_paths.
    - rewrite (hC p (fun cp => ni (sC p cp))). cring_paths.
  Qed.

  (** Michor's double sum. *)
  Theorem partition_integral_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (w : manifold_form psi Vc n) (hw : IsManifoldForm psi Vc w)
    (hs : IsSmoothForm Uc phi psi Vc w) (hc : IsCompactlySupported w)
    (ho : IsOrientedAtlas Uc phi psi Vc) (t u : list (I * (M -> R))) (ht : IsPartitionOf w t)
    (hu : IsPartitionOf w u)
    : partition_integral w t = partition_integral w u.
  Proof.
    exact (partition_value_unique cint mult (fun i f => IsBumpIn psi Vc (Uc i) f) w
             (IsPartitionOf w) (fun s hp => fst hp)
             (fun f i hb s hp => chart_integral_split w hs hc f i hb s hp)
             (fun f g i j hf hg => chart_integral_swap w hw hs ho f g i j hf hg) t u ht hu).
  Qed.

  (** Through one chart, when the form is supported in it. *)
  Theorem partition_integral_chart `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (w : manifold_form psi Vc n) (hw : IsManifoldForm psi Vc w)
    (hs : IsSmoothForm Uc phi psi Vc w) (ho : IsOrientedAtlas Uc phi psi Vc) (i : I)
    (K : M -> HProp) (cK : IsCompact K) (sK : subset K (Uc i)) (hK : IsSupportedIn psi Vc w K)
    (t : list (I * (M -> R))) (ht : IsPartitionOf w t)
    : partition_integral w t = cint w i.
  Proof.
    assert (e : mult (fun p => list_sum (list_map (fun e => snd e p) t)) w = w).
    { apply path_forall; intro p. apply path_forall; intro v. exact (snd ht p v). }
    refine (_ @ ap (fun u => cint u i) e).
    refine (_ @ (snd (chart_integral_sum Uc phi psi Vc snd w i t (fun b ib => _)))^).
    - refine (list_sum_map_ext _ _ t (fun b ib => _)).
      refine (chart_integral_transition Uc phi psi Vc _ i _ (ismanifoldform_mult psi Vc _ w hw) _ ho
                (issmoothform_mult Uc phi psi Vc _ (fst (fst (fst ht b ib))) w hs)).
      pose proof (snd (fst ht b ib)) as bb. strip_truncations. destruct bb as [C [[_ sC] hC]].
      intros p np v. change (snd b p * w p v = 0).
      destruct (LEM (K p) _) as [kp | nk].
      + assert (nc : ~ C p) by exact (fun cp => np (sC p cp, sK p kp)).
        rewrite (hC p nc). cring_paths.
      + rewrite (hK p nk v). cring_paths.
    - exact (integrable_chart_top Uc phi psi Vc _
               (issmoothform_mult Uc phi psi Vc _ (fst (fst (fst ht b ib))) w hs) i K cK sK
               (issupportedin_mult_l psi Vc _ w K hK)).
  Qed.

End PartitionIntegral.
