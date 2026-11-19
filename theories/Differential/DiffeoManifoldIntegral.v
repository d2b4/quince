(** The integral is invariant under an orientation-preserving diffeomorphism, and so does not
    depend on the oriented atlas. For [F : M → N] with inverse [G], each smooth, and [w] a
    compactly supported smooth top form on [N], [∫_M F* w = ∫_N w]
    ([manifold_integral_pullback]). The proof is Michor's double sum between two atlases
    ([partition_integral_pullback]): a bump [ρ] on [M] is [ρ ∘ G] on [N] and a bump [σ] on [N] is
    [σ ∘ F] on [M], and [Differential/CrossChart] moves each product across. [F] the identity
    gives two atlases of one manifold ([manifold_integral_atlas]).

    Original, over [Differential/CrossChart], [PartitionIntegral], [PartitionExists] and
    [ManifoldIntegral]. Michor, *Topics in Differential Geometry* (2008), author's PDF, the lemma
    of 10.3 (p. 125), for a density and two atlases of one manifold; the diffeomorphism is
    this file's generalisation.

    Contents:
    1. Through two partitions
    2. The integral

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Projective List CRingTactic.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space FilterLimit Compact.
From Quince.Differential Require Import Chart Atlas SmoothMap ManifoldForm ManifoldFormPullback
  SmoothForm Orientation BumpCover LabelSum ChartIntegral ChartSum
  PartitionIntegral PartitionExists ManifoldIntegral CrossChart.

Local Open Scope hierarchy_scope.

(** * 1. Through two partitions *)

Section TwoPartitions.

  Context `{HasTrChoice 0 nat} {M N : Type} `{Open M} `{Open N} {n : nat} {I J : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) n)
    (psi' : J -> fvec (R := R) n -> N) (Vc' : J -> fvec (R := R) n -> HProp) (F : M -> N)
    (G : N -> M) (hGF : forall p, G (F p) = p) (hFG : forall q, F (G q) = q).

  Local Notation pb hF := (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF).
  Local Notation mult := (mform_mult psi Vc).
  Local Notation mult' := (mform_mult psi' Vc').
  Local Notation cint := (chart_integral Uc phi psi Vc).
  Local Notation cint' := (chart_integral Uc' phi' psi' Vc').

  Lemma pullback_mult_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F) (s : N -> R) (r : M -> R) (w : manifold_form psi' Vc' n)
    : (pb hF) (mult' s (mult' (fun q => r (G q)) w)) = mult (fun p => s (F p)) (mult r ((pb hF) w)).
  Proof.
    apply path_forall; intro p. apply path_forall; intro v.
    unfold mform_pullback, mform_mult. rewrite (hGF p). reflexivity.
  Qed.

  (** Each product moves across, supported in the overlap of its two charts. *)
  Lemma chart_integral_product `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F) (hG : IsSmoothMap psi' Vc' Uc phi G)
      (w : manifold_form psi' Vc' n) (hw : IsManifoldForm psi' Vc' w)
    (hs : IsSmoothForm Uc' phi' psi' Vc' w)
    (ho : IsOrientationPreserving Uc phi psi Vc Uc' phi' psi' Vc' F hF)
    (r : M -> R) (s : N -> R) (i : I) (j : J) (hr : IsBumpIn psi Vc (Uc i) r)
    (hsb : IsBumpIn psi' Vc' (Uc' j) s)
    : cint (mult (fun p => s (F p)) (mult r ((pb hF) w))) i
      = cint' (mult' s (mult' (fun q => r (G q)) w)) j.
  Proof.
    rewrite <- (pullback_mult_mult hF).
    pose proof (issmoothfunction_compose Uc' phi' psi' Vc' Uc phi psi Vc G hG r (fst (fst hr))) as sr.
    refine (chart_integral_pullback Uc phi psi Vc Uc' phi' psi' Vc' F G hGF hFG hF hG _
              (ismanifoldform_mult psi' Vc' s _ (ismanifoldform_mult psi' Vc' _ w hw))
              (issmoothform_mult Uc' phi' psi' Vc' s (fst (fst hsb)) _
                 (issmoothform_mult Uc' phi' psi' Vc' _ sr w hs)) ho i j _).
    pose proof (snd hr) as br. pose proof (snd hsb) as bs. strip_truncations.
    destruct br as [C [[_ sC] hC]], bs as [D [[_ sD] hD]].
    intros q nq v. change (s q * (r (G q) * w q v) = 0).
    destruct (LEM (Uc i (G q)) _) as [ui | ni].
    - destruct (LEM (Uc' j q) _) as [uj | nj].
      + destruct (nq (ui, uj)).
      + rewrite (hD q (fun dq => nj (sD q dq))). cring_paths.
    - rewrite (hC (G q) (fun cq => ni (sC _ cq))). cring_paths.
  Qed.

  (** Michor's double sum between two atlases. On [t], [ρ ∘ G] sums to [1] on [w]. *)
  Theorem partition_integral_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F) (hG : IsSmoothMap psi' Vc' Uc phi G)
      (w : manifold_form psi' Vc' n)
    (hw : IsManifoldForm psi' Vc' w) (hs : IsSmoothForm Uc' phi' psi' Vc' w)
    (hc : IsCompactlySupported psi' Vc' w) (hcp : IsCompactlySupported psi Vc ((pb hF) w))
    (ho : IsOrientationPreserving Uc phi psi Vc Uc' phi' psi' Vc' F hF)
    (t : list (I * (M -> R))) (u : list (J * (N -> R)))
    (ht : forall e, InList e t -> IsBumpIn psi Vc (Uc (fst e)) (snd e))
    (ht1 : forall q v, list_sum (list_map (fun e => snd e (G q)) t) * w q v = w q v)
    (hu : IsPartitionOf Uc' psi' Vc' w u)
    : partition_integral Uc phi psi Vc ((pb hF) w) t = partition_integral Uc' phi' psi' Vc' w u.
  Proof.
    pose proof (issmoothform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF w hw hs) as hsp.
    unfold partition_integral.
    rewrite (list_sum_map_ext _ (fun e => list_sum (list_map (fun b =>
               cint (mult (fun p => snd b (F p)) (mult (snd e) ((pb hF) w))) (fst e)) u)) t
               (fun e ie => chart_integral_split_family Uc phi psi Vc ((pb hF) w) hsp hcp (snd e) (fst e)
                              (ht e ie) (fun b p => snd b (F p)) u
                              (fun b ib => issmoothfunction_compose Uc phi psi Vc Uc' phi' psi' Vc' F hF
                                             (snd b) (fst (fst (fst hu b ib))))
                              (fun p v => snd hu (F p) _))).
    rewrite (list_sum_map_ext _ (fun b => list_sum (list_map (fun e =>
               cint' (mult' (fun q => snd e (G q)) (mult' (snd b) w)) (fst b)) t)) u
               (fun b ib => chart_integral_split_family Uc' phi' psi' Vc' w hs hc (snd b) (fst b)
                              (fst hu b ib) (fun e q => snd e (G q)) t
                              (fun e ie => issmoothfunction_compose Uc' phi' psi' Vc' Uc phi psi Vc G hG
                                             (snd e) (fst (fst (ht e ie))))
                              ht1)).
    refine (list_sum_map_swap _ t u @ _).
    refine (list_sum_map_ext _ _ u (fun b ib => list_sum_map_ext _ _ t (fun e ie => _))).
    rewrite (mform_mult_comm psi' Vc' (fun q => snd e (G q)) (snd b) w).
    exact (chart_integral_product hF hG w hw hs ho _ _ _ _ (ht e ie) (fst hu b ib)).
  Qed.

End TwoPartitions.

(** * 2. The integral *)

Section Invariance.

  Context `{PropResizing} `{HasTrChoice 0 nat} {M N : Type} `{IsTopology M} `{IsTopology N}
    `{!IsHausdorff M} `{!IsHausdorff N} `{!IsSecondCountable M} `{!IsSecondCountable N} {n : nat}
    {I J : Type} `{IsHSet I} `{IsHSet J} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n)
    (psi : I -> fvec (R := R) n -> M) (Vc : I -> fvec (R := R) n -> HProp) (Uc' : J -> N -> HProp)
    (phi' : J -> N -> fvec (R := R) n) (psi' : J -> fvec (R := R) n -> N)
    (Vc' : J -> fvec (R := R) n -> HProp) (F : M -> N) (G : N -> M) (hGF : forall p, G (F p) = p)
    (hFG : forall q, F (G q) = q).

  Local Notation pb hF := (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF).

  (** [F* w] vanishes off the image of [K] under [G]. *)
  Lemma issupportedin_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F) (w : manifold_form psi' Vc' n) (K : N -> HProp)
    (hK : IsSupportedIn psi' Vc' w K) : IsSupportedIn psi Vc ((pb hF) w) (subset_image G K).
  Proof.
    intros p np v. refine (hK (F p) (fun k => np (tr (F p; (k, hGF p)))) _).
  Qed.

  Lemma iscompactlysupported_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F) (hG : IsSmoothMap psi' Vc' Uc phi G)
      (w : manifold_form psi' Vc' n)
    (hc : IsCompactlySupported psi' Vc' w) : IsCompactlySupported psi Vc ((pb hF) w).
  Proof.
    refine (Trunc_functor (-1) _ hc). intros [K [cK hK]].
    exact (subset_image G K; (@compact_image _ _ _ _ G (fst hG) K cK, (issupportedin_pullback hF) w K hK)).
  Qed.

  (** [∫_M F* w = ∫_N w]. *)
  Theorem manifold_integral_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F) (hG : IsSmoothMap psi' Vc' Uc phi G)
      (w : manifold_form psi' Vc' n)
    (hw : IsManifoldForm psi' Vc' w) (hs : IsSmoothForm Uc' phi' psi' Vc' w)
    (hc : IsCompactlySupported psi' Vc' w) (hop : IsOrientedAtlas Uc' phi' psi' Vc')
    (hwp : IsManifoldForm psi Vc ((pb hF) w)) (hsp : IsSmoothForm Uc phi psi Vc ((pb hF) w))
    (hcp : IsCompactlySupported psi Vc ((pb hF) w)) (hom : IsOrientedAtlas Uc phi psi Vc)
    (ho : IsOrientationPreserving Uc phi psi Vc Uc' phi' psi' Vc' F hF)
    : manifold_integral Uc phi psi Vc ((pb hF) w) hwp hsp hcp hom
      = manifold_integral Uc' phi' psi' Vc' w hw hs hc hop.
  Proof.
    refine (Trunc_rec _ hc). intros [K [cK hK]].
    refine (Trunc_rec _ (exists_partition_on Uc phi psi Vc (subset_image G K)
                           (@compact_image _ _ _ _ G (fst hG) K cK))). intros [t [ht ht1]].
    refine (Trunc_rec _ (exists_partition_on Uc' phi' psi' Vc' K cK)). intros [u [hu hu1]].
    refine (manifold_integral_eq Uc phi psi Vc ((pb hF) w) hwp hsp hcp hom t
              (ispartitionof_on Uc psi Vc _ t ht ht1 _ (issupportedin_pullback hF w K hK)) @ _).
    refine (_ @ (manifold_integral_eq Uc' phi' psi' Vc' w hw hs hc hop u
                   (ispartitionof_on Uc' psi' Vc' K u hu hu1 w hK))^).
    refine (partition_integral_pullback Uc phi psi Vc Uc' phi' psi' Vc' F G hGF hFG hF hG w hw hs hc hcp
              ho t u ht (fun q v => _) (ispartitionof_on Uc' psi' Vc' K u hu hu1 w hK)).
    destruct (LEM (K q) _) as [kq | nk].
    - rewrite (ht1 (G q) (tr (q; (kq, idpath)))). cring_paths.
    - rewrite (hK q nk v). cring_paths.
  Qed.

End Invariance.

(** Two oriented atlases of one smooth structure and one orientation give one integral: [w] on
    the second atlas is read on the first through the pullback along the identity. Michor's lemma
    of 10.3. *)
Theorem manifold_integral_atlas `{lem : ExcludedMiddle} `{ua : Univalence}
    `{PropResizing} `{HasTrChoice 0 nat}
  {M : Type} `{IsTopology M} `{!IsHausdorff M} `{!IsSecondCountable M} {n : nat} {I J : Type}
  `{IsHSet I} `{IsHSet J}
  (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
  (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
  (Uc' : J -> M -> HProp) (phi' : J -> M -> fvec (R := R) n) (psi' : J -> fvec (R := R) n -> M)
  (Vc' : J -> fvec (R := R) n -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
  (hF : IsSmoothMap psi Vc Uc' phi' idmap) (hG : IsSmoothMap psi' Vc' Uc phi idmap)
  (w : manifold_form psi' Vc' n) (hw : IsManifoldForm psi' Vc' w)
  (hs : IsSmoothForm Uc' phi' psi' Vc' w) (hc : IsCompactlySupported psi' Vc' w)
  (hop : IsOrientedAtlas Uc' phi' psi' Vc')
  (hwp : IsManifoldForm psi Vc (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' idmap hF w))
  (hsp : IsSmoothForm Uc phi psi Vc (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' idmap hF w))
  (hcp : IsCompactlySupported psi Vc (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' idmap hF w))
  (hom : IsOrientedAtlas Uc phi psi Vc)
  (ho : IsOrientationPreserving Uc phi psi Vc Uc' phi' psi' Vc' idmap hF)
  : manifold_integral Uc phi psi Vc _ hwp hsp hcp hom
    = manifold_integral Uc' phi' psi' Vc' w hw hs hc hop.
Proof.
  exact (manifold_integral_pullback Uc phi psi Vc Uc' phi' psi' Vc' idmap idmap (fun _ => idpath) (fun _ => idpath)
           hF hG w hw hs hc hop hwp hsp hcp hom ho).
Qed.
