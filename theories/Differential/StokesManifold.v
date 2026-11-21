(** Stokes's theorem on an oriented manifold with boundary, Michor's 10.11: for a compactly supported
    smooth [n]-form [ω] on an oriented atlas with boundary of dimension [n + 1],
    [∫_M d ω = ∫_{∂M} i* ω] ([stokes_manifold]). A form supported in one chart has this by
    [Differential/StokesHalfReading] ([stokes_one_chart]), and a chart without boundary points gives
    [0] on both sides. A partition of unity writes [ω] as a finite sum of these
    ([stokes_partial_sum]), and both integrals are additive.

    The boundary has the orientation of [BoundaryOrientation], from the half-space [x₀ ≤ 0], so the
    formula carries no sign. For [n = 0] an atlas with positive Jacobians is the restriction noted
    in [BoundaryOrientation]: [[0, 1]] has none.

    Original. Michor, *Topics in Differential Geometry* (2008), author's PDF, 10.11 (pp. 129-130);
    Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), Theorem 9.9 and step 2 of
    its proof (pp. 119-120). Michor's [M] is second countable and metrizable, with a class of
    atlases; here [M] is Hausdorff with one oriented atlas with boundary ([HalfAtlas]), and the
    boundary's orientation is the restricted atlas's, not shown independent of the atlas, as
    [BoundaryOrientation] says.

    Contents:
    1. Integrals of forms that agree
    2. Forms in one chart
    3. Sums
    4. The theorem

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Projective List RangeSum CRingTactic.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Reals Require Import Axioms Inequalities.
From Quince.Algebra Require Import FreeModule.
From Quince.Tensor Require Import WedgeOne.
From Quince.Topology Require Import Space Subspace FilterLimit Hausdorff Compact.
From Quince.Measure Require Import SigmaAlgebra Borel IndicatorReal Integrable VecSigma LebesgueVec.
From Quince.Differential Require Import ModelChart Atlas Forms ManifoldForm FormChart
  SmoothForm Orientation
  ChartIntegral PartitionIntegral PartitionExists ManifoldIntegral VecPrepend DetFirstRow HalfSpace HalfAtlas
  HalfBoundary HalfOrientation HalfForm HalfBump HalfPartition HalfInterior HalfChartIntegral
  HalfPartitionIntegral HalfIntegral HalfFormDeriv HalfAtlasExtDeriv LabelSum ChartSum BoundaryChart BoundaryAtlas BoundaryOrientation
  BoundaryForm StokesHalfReading.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section StokesManifold.

  Context `{PropResizing} `{HasTrChoice 0 nat} {M : Type} `{IsTopology M} `{!IsHausdorff M}
    `{!IsSecondCountable M} {n : nat} {I : Type} `{IsHSet I} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n.+1) (psi : I -> fvec (R := R) n.+1 -> M)
    (Vc : I -> fvec (R := R) n.+1 -> HProp).

  Local Notation vec := (fvec (R := R) n.+1).
  Local Notation hform := (half_form (I := I) (n := n) n).
  Local Notation tform := (half_form (I := I) (n := n) n.+1).
  Local Notation mult := (hform_mult psi).
  Local Notation cint := (half_chart_integral Vc).
  Local Notation pint := (half_partition_integral psi Vc).
  Local Notation IsPart := (IsHalfPartitionOf Uc psi Vc).
  Local Notation IsHF := (IsHalfForm Uc phi psi Vc).
  Local Notation IsSHF := (IsSmoothHalfForm Vc).
  Local Notation IsSupp := (IsHalfSupportedIn psi Vc).
  Local Notation IsCS := (IsCompactlySupportedHalf psi Vc).
  Local Notation IsOr := (IsOrientedHalfAtlas Uc phi psi Vc).
  Local Notation d := (half_d Uc phi psi Vc).
  Local Notation bdom := (boundary_dom Uc phi).
  Local Notation chi := (boundary_phi Uc phi).
  Local Notation theta := (boundary_psi Uc phi psi Vc).
  Local Notation cod := (boundary_cod Uc phi Vc).
  Local Notation space := (boundary_space Uc phi).
  Local Notation index := (boundary_index Uc phi).
  Local Notation bform := (boundary_form Uc phi psi Vc).
  Local Notation oV i := (hchart_open_cod (IsHalfChart := hatlas_chart i)).

  #[local] Instance istopology_space' `{ua : Univalence}
      : @IsTopology space (open_boundary_space Uc phi)
    := istopology_sub (boundary_point Uc phi).
  #[local] Instance ishausdorff_space' : IsHausdorff space := ishausdorff_boundary Uc phi.
  #[local] Instance issecondcountable_space : IsSecondCountable space
    := issecondcountable_boundary Uc phi.
  #[local] Instance ishset_halfatlas_M `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} : IsHSet M
    := ishset_halfatlas Uc phi psi Vc.
  #[local] Instance ishset_index `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} : IsHSet index.
  Proof. unfold boundary_index, boundary_space. exact _. Qed.

  Local Notation mint := (manifold_integral bdom chi theta cod).

  (** * 1. Integrals of forms that agree *)

  Lemma half_chart_integral_mult_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : tform) (i : I)
    (e : forall i y v, Vc i y -> a i y v = b i y v) (f : M -> R)
    : cint (mult f a) i = cint (mult f b) i.
  Proof.
    unfold half_chart_integral. apply ap. apply path_forall; intro y.
    destruct (LEM (half_interior (Vc i) y) _) as [iy | ny].
    - unfold half_top, hform_mult. rewrite (e i y _ (fst iy)). reflexivity.
    - rewrite !(rind_out (half_interior (Vc i)) y ny). cring_paths.
  Qed.

  Theorem half_integral_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      (a b : tform) (ha : IsHF a) (sa : IsSHF a) (ca : IsCS a) (hb : IsHF b)
    (sb : IsSHF b) (cb : IsCS b) (ho : IsOr)
    (e : forall i y v, Vc i y -> a i y v = b i y v)
    : half_integral Uc phi psi Vc a ha sa ca ho = half_integral Uc phi psi Vc b hb sb cb ho.
  Proof.
    refine (Trunc_rec _ (exists_half_partition Uc phi psi Vc b cb)). intros [t ht].
    assert (ht' : IsPart a t).
    { refine (fst ht, fun i y v vy => _).
      rewrite (e i y v vy). exact (snd ht i y v vy). }
    rewrite (half_integral_eq Uc phi psi Vc a ha sa ca ho t ht'),
      (half_integral_eq Uc phi psi Vc b hb sb cb ho t ht).
    unfold half_partition_integral.
    exact (list_sum_map_ext _ _ t (fun x _ => half_chart_integral_mult_ext a b _ e _)).
  Qed.

  Lemma manifold_integral_congr `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (a b : manifold_form theta cod n) (e : a = b)
    (ha : IsManifoldForm theta cod a) (sa : IsSmoothForm bdom chi theta cod a)
    (ca : IsCompactlySupported theta cod a) (hb : IsManifoldForm theta cod b)
    (sb : IsSmoothForm bdom chi theta cod b) (cb : IsCompactlySupported theta cod b)
    (ho : IsOrientedAtlas bdom chi theta cod)
    : mint a ha sa ca ho = mint b hb sb cb ho.
  Proof.
    destruct e.
    refine (Trunc_rec _ (exists_partition bdom chi theta cod a ca)). intros [t ht].
    exact (manifold_integral_eq bdom chi theta cod a ha sa ca ho t ht
           @ (manifold_integral_eq bdom chi theta cod a hb sb cb ho t ht)^).
  Qed.

  Lemma boundary_form_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (a b : hform) (ha : IsHF a) (hb : IsHF b)
    (e : forall i y v, Vc i y -> a i y v = b i y v)
    : bform a ha = bform b hb.
  Proof.
    apply path_forall; intro p. apply path_forall; intro X.
    pose proof (atlas_cover (IsSmoothAtlas := issmoothatlas_boundary Uc phi psi Vc) p) as c.
    strip_truncations. destruct c as [c u].
    rewrite (boundary_form_chart Uc phi psi Vc a ha c p u X),
      (boundary_form_chart Uc phi psi Vc b hb c p u X).
    exact (e c.1 _ _ (modelchart_maps_to (IsModelChart := ischart_boundary Uc phi psi Vc c) p u)).
  Qed.

  (** * 2. Forms in one chart *)

  (** The statement, for every proof about [w]. *)
  Definition StokesFor `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (w : hform) : Type
    := forall (hw : IsHF w) (hs : IsSHF w) (hc : IsCS w) (ho : IsOr),
         half_integral Uc phi psi Vc (d w hs) (ishalfform_half_d Uc phi psi Vc w hw hs)
           (issmoothhalfform_half_d Uc phi psi Vc w hs)
           (iscompactlysupported_half_d Uc phi psi Vc w hs hc) ho
         = mint (bform w hw) (ismanifoldform_boundary_form Uc phi psi Vc w hw)
             (issmoothform_boundary_form Uc phi psi Vc w hw hs)
             (iscompactlysupported_boundary_form Uc phi psi Vc w hw hc)
             (isorientedatlas_boundary Uc phi psi Vc ho).

  Local Notation ebdy := (fun q : Fin n => fbasis n.+1 (fskip n fin_zero q)).

  (** Through a boundary chart, the boundary's integral is the integral over the slice. *)
  Lemma chart_integral_boundary `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (w : hform) (hw : IsHF w) (c : index)
    : chart_integral bdom chi theta cod (bform w hw) c
      = integral (lebesgue_vec n)
          (fun t => rind (fun t' => Vc c.1 (fprepend 0 t')) t * w c.1 (fprepend 0 t) ebdy).
  Proof.
    unfold chart_integral. apply ap. apply path_forall; intro t.
    destruct (LEM (cod c t) _) as [ct | nt].
    - unfold chart_top. rewrite (chart_form_boundary_form Uc phi psi Vc w hw c t ct).
      unfold boundary_reading.
      assert (e : (fun a => fprepend (0 : R) (fbasis n a)) = ebdy).
      { apply path_forall; intro q. exact (fprepend_basis q). }
      rewrite e. reflexivity.
    - rewrite (rind_out (cod c) t nt).
      rewrite (rind_out (fun t' : fvec (R := R) n => Vc c.1 (fprepend 0 t')) t nt). cring_paths.
  Qed.

  Theorem stokes_one_chart `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (w : hform) (i : I) (K : M -> HProp) (cK : IsCompact K)
    (sK : subset K (Uc i)) (sw : IsSupp w K)
    : StokesFor w.
  Proof.
    intros hw hs hc ho.
    set (cl := compact_closed_hausdorff K cK).
    rewrite (half_integral_chart Uc phi psi Vc (d w hs) _ _ _ ho i K cK sK
               (ishalfsupportedin_half_d Uc phi psi Vc w hs K cl sw)).
    assert (el : cint (d w hs) i
                 = integral (lebesgue_vec n)
                     (fun t => rind (fun t' => Vc i (fprepend 0 t')) t * w i (fprepend 0 t) ebdy)).
    { refine (stokes_half_reading (Vc i) (oV i) (w i) (hs i) (subset_image (phi i) K)
                (compact_half_chart_image Uc phi psi Vc i K cK sK) _ _).
      - intros y ky. strip_truncations. destruct ky as [x [kx p]]. destruct p.
        exact (hchart_maps_to (IsHalfChart := hatlas_chart i) x (sK x kx)).
      - intros y v vy nk. refine (sw i y vy _ v).
        intro k. apply nk.
        exact (tr (psi i y; (k, hchart_right (IsHalfChart := hatlas_chart i) y vy))). }
    rewrite el.
    assert (cK' : @IsCompact space (open_boundary_space Uc phi) (fun q => K q.1))
      by exact (compact_sub_closed (boundary_point Uc phi) K cK
                  (closed_boundary_point Uc phi psi Vc)).
    destruct (LEM (merely {p : space & Uc i p.1}) _) as [hp | np].
    - strip_truncations. destruct hp as [p u].
      refine (_ @ (manifold_integral_chart bdom chi theta cod _ _ _ _ _ (i; (p; u)) (fun q => K q.1)
                     cK' (fun q kq => sK q.1 kq)
                     (issupportedin_boundary_form Uc phi psi Vc w hw K sw))^).
      exact (chart_integral_boundary w hw (i; (p; u)))^.
    - assert (nb : forall q : space, ~ K q.1).
      { intros q kq. exact (np (tr (q; sK q.1 kq))). }
      assert (e1 : (fun t => rind (fun t' => Vc i (fprepend 0 t')) t * w i (fprepend 0 t) ebdy)
                   = fun _ => 0).
      { apply path_forall; intro t. destruct (LEM (Vc i (fprepend 0 t)) _) as [vt | nt].
        - destruct (np (tr ((psi i (fprepend 0 t); slice_boundary_point Uc phi psi Vc i t vt);
                            hchart_maps_from (IsHalfChart := hatlas_chart i) _ vt))).
        - rewrite (rind_out (fun t' : fvec (R := R) n => Vc i (fprepend 0 t')) t nt). cring_paths. }
      rewrite e1, (integral_zero (lebesgue_vec n)).
      refine ((manifold_integral_eq bdom chi theta cod _ _ _ _ _ nil
                 (fun _ e => Empty_rec e, fun p v => _))^).
      pose proof (issupportedin_boundary_form Uc phi psi Vc w hw K sw p (nb p) v) as z.
      rewrite z. change (0 * 0 = 0 :> R). cring_paths.
  Qed.

  (** A form that is [0] on every chart: both sides are [0]. *)
  Example stokes_vanish `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      (w : hform) (hz : forall i y v, Vc i y -> w i y v = 0) : StokesFor w.
  Proof.
    intros hw hs hc ho.
    refine (half_integral_vanish Uc phi psi Vc (d w hs) _ _ _ ho
              (fun i y v vy => half_ext_deriv_vanish (Vc i) (w i) (oV i) (hs i) y vy 1 Rlt_0_1
                                 (fun h v' _ a => hz i _ v' a) v) @ _).
    refine ((manifold_integral_eq bdom chi theta cod _ _ _ _ _ nil
               (fun _ e => Empty_rec e, fun p v => _))^).
    pose proof (atlas_cover (IsSmoothAtlas := issmoothatlas_boundary Uc phi psi Vc) p) as c.
    strip_truncations. destruct c as [c u].
    assert (z : bform w hw p v = 0).
    { exact (boundary_form_chart Uc phi psi Vc w hw c p u v
             @ hz c.1 _ _ (modelchart_maps_to (IsModelChart := ischart_boundary Uc phi psi Vc c) p u)). }
    rewrite z. change (0 * 0 = 0 :> R). cring_paths.
  Qed.

  (** * 3. Sums *)

  Local Notation Bump := (IsHalfBumpIn psi Vc).

  Lemma iscs_ext {k : nat} (a b : half_form (I := I) (n := n) k)
    (e : forall i y v, Vc i y -> a i y v = b i y v) (h : IsCS a)
    : IsCS b.
  Proof.
    refine (Trunc_functor _ _ h). intros [K [cK hK]].
    exact (K; (cK, fun i y vy nk v => (e i y v vy)^ @ hK i y vy nk v)).
  Qed.

  Lemma stokes_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      (a b : hform) (ha : IsHF a) (sa : IsSHF a) (ca : IsCS a) (hb : IsHF b)
    (sb : IsSHF b) (cb : IsCS b) (Sa : StokesFor a) (Sb : StokesFor b)
    : StokesFor (hform_plus a b).
  Proof.
    intros hw hs hc ho.
    set (da := ishalfform_half_d Uc phi psi Vc a ha sa).
    set (db := ishalfform_half_d Uc phi psi Vc b hb sb).
    set (sda := issmoothhalfform_half_d Uc phi psi Vc a sa).
    set (sdb := issmoothhalfform_half_d Uc phi psi Vc b sb).
    set (cda := iscompactlysupported_half_d Uc phi psi Vc a sa ca).
    set (cdb := iscompactlysupported_half_d Uc phi psi Vc b sb cb).
    assert (e : forall i y v, Vc i y -> d (hform_plus a b) hs i y v = hform_plus (d a sa) (d b sb) i y v).
    { intros i y v vy.
      exact (half_d_plus Uc phi psi Vc a b _ sa sb hs (fun _ _ _ _ => idpath) i y vy v). }
    refine (half_integral_ext _ (hform_plus (d a sa) (d b sb)) _ _ _
              (ishalfform_plus Uc phi psi Vc _ _ da db)
              (issmoothhalfform_plus Vc _ _ sda sdb)
              (iscs_ext _ _ e (iscompactlysupported_half_d Uc phi psi Vc _ hs hc)) ho e @ _).
    refine (half_integral_plus Uc phi psi Vc _ _ da db sda sdb cda cdb _ _ _ ho @ _).
    refine (ap011 (fun x y => x + y) (Sa ha sa ca ho) (Sb hb sb cb ho) @ _).
    assert (ebf : bform (hform_plus a b) hw = mform_plus theta cod (bform a ha) (bform b hb)).
    { apply path_forall; intro p. apply path_forall; intro X.
      exact (boundary_form_plus Uc phi psi Vc a b ha hb hw p X). }
    set (ma := ismanifoldform_boundary_form Uc phi psi Vc a ha).
    set (mb := ismanifoldform_boundary_form Uc phi psi Vc b hb).
    set (ssa := issmoothform_boundary_form Uc phi psi Vc a ha sa).
    set (ssb := issmoothform_boundary_form Uc phi psi Vc b hb sb).
    refine ((manifold_integral_plus bdom chi theta cod _ _ ma mb ssa ssb _ _
               (ismanifoldform_plus theta cod _ _ ma mb)
               (issmoothform_plus bdom chi theta cod _ _ ssa ssb)
               (transport _ ebf (iscompactlysupported_boundary_form Uc phi psi Vc _ hw hc))
               (isorientedatlas_boundary Uc phi psi Vc ho))^ @ _).
    exact (manifold_integral_congr _ _ ebf^ _ _ _ _ _ _ _).
  Qed.

  (** The sum over a list of bumps of the multiples of [w]. *)
  Fixpoint partial_sum (w : hform) (L : list (I * (M -> R))) : hform
    := match L with
       | nil => fun _ _ _ => 0
       | cons e L' => hform_plus (mult (snd e) w) (partial_sum w L')
       end.

  Example partial_sum_nil (w : hform) (i : I) (y : vec) (v : Fin n -> vec)
    : partial_sum w nil i y v = 0
    := idpath.

  Lemma partial_sum_value `{ua : Univalence}
      (w : hform) (L : list (I * (M -> R))) (i : I) (y : vec) (v : Fin n -> vec)
    : partial_sum w L i y v = list_sum (list_map (fun e => snd e (psi i y)) L) * w i y v.
  Proof.
    induction L as [|e L' IH].
    - change (0 = 0 * w i y v :> R). cring_paths.
    - change (snd e (psi i y) * w i y v + partial_sum w L' i y v
              = (snd e (psi i y) + list_sum (list_map (fun e => snd e (psi i y)) L')) * w i y v).
      rewrite IH. cring_paths.
  Qed.

  Lemma ishalfform_partial_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (w : hform) (hw : IsHF w) (L : list (I * (M -> R)))
    : IsHF (partial_sum w L).
  Proof.
    induction L as [|e L' IH].
    - exact (ishalfform_zero Uc phi psi Vc).
    - exact (ishalfform_plus Uc phi psi Vc _ _ (ishalfform_mult Uc phi psi Vc _ w hw) IH).
  Qed.

  Lemma issmoothhalfform_partial_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : hform) (hs : IsSHF w) (L : list (I * (M -> R)))
    (hb : forall e, InList e L -> Bump (Uc (fst e)) (snd e))
    : IsSHF (partial_sum w L).
  Proof.
    induction L as [|e L' IH].
    - exact (issmoothhalfform_zero Vc).
    - exact (issmoothhalfform_plus Vc _ _
               (issmoothhalfform_mult psi Vc _ (fst (fst (hb e (inl idpath)))) w hs)
               (IH (fun e' ie => hb e' (inr ie)))).
  Qed.

  Lemma issupp_mult `{ua : Univalence} (f : M -> R) (w : hform) (K : M -> HProp) (sw : IsSupp w K)
    : IsSupp (mult f w) K.
  Proof.
    intros i y vy nk v. unfold hform_mult. rewrite (sw i y vy nk v). cring_paths.
  Qed.

  Lemma issupp_partial_sum `{ua : Univalence}
      (w : hform) (K : M -> HProp) (sw : IsSupp w K) (L : list (I * (M -> R)))
    : IsSupp (partial_sum w L) K.
  Proof.
    intros i y vy nk v. rewrite partial_sum_value, (sw i y vy nk v). cring_paths.
  Qed.

  (** The multiple of [w] by a bump is supported in one chart. *)
  Lemma stokes_bump `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      (w : hform) (K : M -> HProp) (cK : IsCompact K) (sw : IsSupp w K) (i : I)
    (f : M -> R) (hb : Bump (Uc i) f)
    : StokesFor (mult f w).
  Proof.
    intros hw hs hc ho.
    destruct hb as [_ b].
    refine (Trunc_rec _ b). intros [C [[cC sC] hC]].
    refine (stokes_one_chart (mult f w) i (K ⊓ C) (compact_meet_closed K C cK cC)
              (fun x kc => sC x (snd kc)) _ hw hs hc ho).
    intros k y vy np v. unfold hform_mult.
    destruct (LEM (K (psi k y)) _) as [kp | nk].
    - assert (nc : ~ C (psi k y)) by exact (fun cp => np (kp, cp)). rewrite (hC _ nc). cring_paths.
    - rewrite (sw k y vy nk v). cring_paths.
  Qed.

  Theorem stokes_partial_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (w : hform) (hw : IsHF w) (hs : IsSHF w) (K : M -> HProp)
    (cK : IsCompact K) (sw : IsSupp w K) (L : list (I * (M -> R)))
    (hb : forall e, InList e L -> Bump (Uc (fst e)) (snd e))
    : StokesFor (partial_sum w L).
  Proof.
    induction L as [|e L' IH].
    - exact (stokes_vanish _ (fun _ _ _ _ => idpath)).
    - pose proof (hb e (inl idpath)) as he.
      pose proof (fun e' ie => hb e' (inr ie)) as hb'.
      exact (stokes_plus _ _ (ishalfform_mult Uc phi psi Vc _ w hw)
               (issmoothhalfform_mult psi Vc _ (fst (fst he)) w hs)
               (tr (K; (cK, issupp_mult _ w K sw)))
               (ishalfform_partial_sum w hw L') (issmoothhalfform_partial_sum w hs L' hb')
               (tr (K; (cK, issupp_partial_sum w K sw L')))
               (stokes_bump w K cK sw (fst e) (snd e) he) (IH hb')).
  Qed.

  (** * 4. The theorem *)

  (** Stokes's theorem, Michor's 10.11, on one oriented atlas with boundary. *)
  Theorem stokes_manifold `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (w : hform) : StokesFor w.
  Proof.
    intros hw hs hc ho.
    refine (Trunc_rec _ hc). intros [K [cK sw]].
    refine (Trunc_rec _ (half_partition_exists Uc phi psi Vc K cK)). intros [t [hb h1]].
    set (p := partial_sum w t).
    assert (e : forall i y v, Vc i y -> p i y v = w i y v).
    { intros i y v vy. unfold p. rewrite partial_sum_value.
      destruct (LEM (K (psi i y)) _) as [kp | nk].
      - rewrite (h1 _ kp). cring_paths.
      - rewrite (sw i y vy nk v). cring_paths. }
    set (hp := ishalfform_partial_sum w hw t).
    set (sp := issmoothhalfform_partial_sum w hs t hb).
    set (cp := iscs_ext _ _ (fun i y v vy => (e i y v vy)^) hc).
    refine (half_integral_ext (d w hs) (d p sp) _ _ _
              (ishalfform_half_d Uc phi psi Vc p hp sp)
              (issmoothhalfform_half_d Uc phi psi Vc p sp)
              (iscompactlysupported_half_d Uc phi psi Vc p sp cp) ho
              (fun i y v vy => half_ext_deriv_ext (Vc i) (oV i) (w i) (p i) (hs i) (sp i)
                                 (fun y' v' a => (e i y' v' a)^) y vy v) @ _).
    refine (stokes_partial_sum w hw hs K cK sw t hb hp sp cp ho @ _).
    exact (manifold_integral_congr _ _ (boundary_form_ext p w hp hw e) _ _ _ _ _ _ _).
  Qed.

End StokesManifold.
