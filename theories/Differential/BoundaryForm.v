(** A form on an atlas with boundary restricted to the boundary, Michor's [i* ω] for the embedding
    [i : ∂M → M]. In a boundary chart its reading is the reading of [ω] at [(0, t)] on the vectors
    [(0, v)] ([boundary_reading]); the top row of a transition's Jacobian makes this natural
    ([boundary_reading_transition]). So it is one form on the boundary atlas's tangent vectors
    ([boundary_form]), with these readings ([chart_form_boundary_form]), smooth when [ω] is
    ([issmoothform_boundary_form]), additive ([boundary_form_plus]), and supported on the part of
    [ω]'s support on the boundary ([issupportedin_boundary_form]), which is compact when that is
    ([iscompactlysupported_boundary_form]).

    Original, the descent of [Differential/ManifoldExtDeriv] on the boundary atlas of
    [Differential/BoundaryAtlas]. Michor, *Topics in Differential Geometry* (2008), author's PDF,
    Lemma 10.10 and 10.11 (p. 129).

    Contents:
    1. The reading in a boundary chart
    2. Naturality under the boundary's transitions
    3. The form on the boundary atlas
    4. Sums and support

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Update CRingTactic.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module ModuleHom FreeModule Matrix MatrixRing.
From Quince.Tensor Require Import Multilinear Alternating WedgeOne.
From Quince.Analysis Require Import OpenVec OpenSubsets.
From Quince.Topology Require Import Space Subspace Compact FilterLimit.
From Quince.Differential Require Import SmoothOn SmoothLocal ModelChart Atlas Forms Pullback
  VecInsert VecPrepend
  PrependAlternating HalfSpace HalfJacobian HalfAtlas HalfBoundary HalfOrientation HalfForm
  BoundaryChart BoundaryAtlas BoundaryOrientation ChartJacobian TransitionJacobian Tangent
  TangentBasis ManifoldForm FormChart SmoothForm SmoothMap ManifoldExtDeriv ChartIntegral
  PartitionIntegral HalfInterior.

Local Open Scope hierarchy_scope.

Section Reading.

  Context {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n.+1) (psi : I -> fvec (R := R) n.+1 -> M)
    (Vc : I -> fvec (R := R) n.+1 -> HProp).

  Local Notation bdom := (boundary_dom Uc phi).
  Local Notation chi := (boundary_phi Uc phi).
  Local Notation theta := (boundary_psi Uc phi psi Vc).
  Local Notation cod := (boundary_cod Uc phi Vc).
  Local Notation hdom := (half_transition_dom Uc psi Vc).
  Local Notation tau := (half_transition_map phi psi).

  (** * 1. The reading in a boundary chart *)

  (** [ω] at [(0, t)], on the vectors [(0, v)]. *)
  Definition boundary_reading {k : nat} (w : half_form (I := I) (n := n) k)
    (c : boundary_index Uc phi) : form n k
    := fun t v => w c.1 (fprepend 0 t) (fun a => fprepend 0 (v a)).

  Example boundary_reading_at {k : nat} (w : half_form (I := I) (n := n) k)
    (c : boundary_index Uc phi) (t : fvec (R := R) n) (v : Fin k -> fvec (R := R) n)
    : boundary_reading w c t v = w c.1 (fprepend 0 t) (fun a => fprepend 0 (v a))
    := idpath.

  Global Instance ismodulehom_fprepend `{ua : Univalence} {l : nat}
    : IsModuleHom (R := R) (fun t : fvec (R := R) l => fprepend (0 : R) t).
  Proof.
    constructor.
    - exact fprepend_plus.
    - exact fprepend_scalar.
  Qed.

  Theorem isformon_boundary_reading `{ua : Univalence} {k : nat} (w : half_form (I := I) (n := n) k)
    (hw : IsHalfForm Uc phi psi Vc w) (c : boundary_index Uc phi)
    : IsFormOn (cod c) (boundary_reading w c).
  Proof.
    intros t ht. destruct (fst hw c.1 (fprepend 0 t) ht) as [mw aw]. split.
    - exact (ismultilinear_map_hom (w c.1 (fprepend 0 t)) (fun s => fprepend (0 : R) s)).
    - intros v a b q e.
      exact (alternating_eq (w c.1 (fprepend 0 t)) (fun d => fprepend 0 (v d)) a b q
               (ap (fprepend 0) e)).
  Qed.

  (** * 2. Naturality under the boundary's transitions *)

  (** A half Jacobian at a boundary point keeps the vectors [(0, v)]: its top row vanishes off the
      first place, and the rest is the Jacobian on the boundary. *)
  Lemma matrix_apply_prepend `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (c d : boundary_index Uc phi) (t : fvec (R := R) n)
    (ht : TransitionJacobian.transition_dom bdom theta cod c d t) (J : matrix (R := R) n.+1 n.+1)
    (hJ : HasHalfJacobian (hdom c.1 d.1) (tau c.1 d.1) (fprepend 0 t) J) (v : fvec (R := R) n)
    : matrix_apply J (fprepend 0 v)
      = fprepend 0 (matrix_apply (transition_jacobian bdom chi theta cod c d t) v).
  Proof.
    pose proof (boundary_transition_dom Uc phi psi Vc c d t ht) as hy.
    rewrite (boundary_jacobian_rest Uc phi psi Vc c d t ht J hJ).
    apply path_forall. refine (fskip_cases n fin_zero _ _ _).
    - rewrite fprepend_zero.
      change (sum_fin n.+1 (fun l => J fin_zero l * fprepend (0 : R) v l) = 0).
      rewrite sum_fin_first, fprepend_zero.
      assert (e : sum_fin n (fun q => J fin_zero (fskip n fin_zero q)
                                      * fprepend (0 : R) v (fskip n fin_zero q)) = 0).
      { refine (sum_fin_vanish n _ _). intro q.
        rewrite (half_transition_top_zero Uc phi psi Vc c.1 d.1 _ hy
                   (fprepend_zero (0 : R) t) J hJ q). cring_paths. }
      rewrite e. cring_paths.
    - intro q. rewrite fprepend_skip.
      change (sum_fin n.+1 (fun l => J (fskip n fin_zero q) l * fprepend (0 : R) v l)
              = sum_fin n (fun l => J (fskip n fin_zero q) (fskip n fin_zero l) * v l)).
      rewrite sum_fin_first, fprepend_zero.
      assert (e : forall l, J (fskip n fin_zero q) (fskip n fin_zero l)
                              * fprepend (0 : R) v (fskip n fin_zero l)
                            = J (fskip n fin_zero q) (fskip n fin_zero l) * v l).
      { intro l. rewrite fprepend_skip. reflexivity. }
      rewrite (sum_fin_ext _ _ _ e). cring_paths.
  Qed.

  (** [τ] at [(0, t)] is [(0, τ' t)], for the transition [τ'] of the boundary. *)
  Lemma tau_prepend `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (c d : boundary_index Uc phi) (t : fvec (R := R) n)
    (ht : TransitionJacobian.transition_dom bdom theta cod c d t)
    : tau c.1 d.1 (fprepend 0 t) = fprepend 0 (transition_map chi theta c d t).
  Proof.
    pose proof (boundary_transition_dom Uc phi psi Vc c d t ht) as hy.
    pose proof (half_transition_boundary Uc phi psi Vc c.1 d.1 _ hy (fprepend_zero (0 : R) t)) as h0.
    refine ((fprepend_zero_fdrop _ h0)^ @ _).
    apply ap. unfold transition_map, read_map, boundary_phi. cbn.
    rewrite (boundary_psi_on Uc phi psi Vc c t (fst ht)). reflexivity.
  Qed.

  Theorem boundary_reading_transition `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} {k : nat} (w : half_form (I := I) (n := n) k)
    (hw : IsHalfForm Uc phi psi Vc w) (c d : boundary_index Uc phi) (t : fvec (R := R) n)
    (ht : TransitionJacobian.transition_dom bdom theta cod c d t) (v : Fin k -> fvec (R := R) n)
    : boundary_reading w c t v
      = boundary_reading w d (transition_map chi theta c d t)
          (fun a => matrix_apply (transition_jacobian bdom chi theta cod c d t) (v a)).
  Proof.
    pose proof (boundary_transition_dom Uc phi psi Vc c d t ht) as hy.
    pose proof (hashalfjacobian_of_smooth _ _ (half_transition_smooth Uc phi psi Vc c.1 d.1)
                  (fprepend 0 t) hy) as hJ.
    strip_truncations. destruct hJ as [J hJ].
    unfold boundary_reading.
    rewrite (snd hw c.1 d.1 _ hy J hJ).
    rewrite (tau_prepend c d t ht).
    refine (ap (w d.1 _) (path_forall _ _ _)). intro a.
    exact (matrix_apply_prepend c d t ht J hJ (v a)).
  Qed.

End Reading.

Section BoundaryForm.

  Context `{PropResizing} {M : Type} `{IsTopology M} `{!IsHausdorff M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n.+1) (psi : I -> fvec (R := R) n.+1 -> M)
    (Vc : I -> fvec (R := R) n.+1 -> HProp).

  Local Notation bdom := (boundary_dom Uc phi).
  Local Notation chi := (boundary_phi Uc phi).
  Local Notation theta := (boundary_psi Uc phi psi Vc).
  Local Notation cod := (boundary_cod Uc phi Vc).
  Local Notation space := (boundary_space Uc phi).
  Local Notation index := (boundary_index Uc phi).
  Local Notation tchart := (tangent_space_chart bdom chi theta cod).

  #[local] Instance istopology_space `{ua : Univalence}
      : IsTopology space := istopology_sub (boundary_point Uc phi).
  #[local] Instance ishausdorff_space : IsHausdorff space := ishausdorff_boundary Uc phi.
  #[local] Existing Instances plus_tangent scalar_tangent.

  (** * 3. The form on the boundary atlas *)

  (** The reading in chart [c], on the components of the tangent vectors. *)
  Definition boundary_read `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      {k : nat} (w : half_form (I := I) (n := n) k) (c : index) (p : space)
    (u : bdom c p) (X : Fin k -> tangent_space theta cod p) : R
    := boundary_reading Uc phi w c (chi c p) (fun a => tchart c p u (X a)).

  Theorem boundary_read_chart `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} {k : nat} (w : half_form (I := I) (n := n) k)
    (hw : IsHalfForm Uc phi psi Vc w) (c d : index) (p : space) (u : bdom c p) (u' : bdom d p)
    (X : Fin k -> tangent_space theta cod p)
    : boundary_read w c p u X = boundary_read w d p u' X.
  Proof.
    set (hid := issmoothmap_idmap bdom chi theta cod).
    unfold boundary_read.
    rewrite (boundary_reading_transition Uc phi psi Vc w hw c d (chi c p)
               (read_dom_point bdom chi theta cod bdom idmap c d p u u')).
    unfold transition_map, read_map.
    rewrite (modelchart_left (IsModelChart := ischart_boundary Uc phi psi Vc c) p u).
    refine (ap (boundary_reading Uc phi w d (chi d p)) (path_forall _ _ _)). intro a.
    exact (tangent_space_chart_transition bdom chi theta cod hid c d p u u' (X a))^.
  Qed.

  (** The value, as the one number that every boundary chart at [p] gives. *)
  Definition BoundaryValue `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} {k : nat} (w : half_form (I := I) (n := n) k) (p : space)
    (X : Fin k -> tangent_space theta cod p) : Type
    := {r : R & forall (c : index) (u : bdom c p), r = boundary_read w c p u X}.

  Global Instance ishprop_boundaryvalue `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} {k : nat} (w : half_form (I := I) (n := n) k) (p : space)
    (X : Fin k -> tangent_space theta cod p) : IsHProp (BoundaryValue w p X).
  Proof.
    apply hprop_allpath. intros [r hr] [r' hr'].
    apply path_sigma_hprop. cbn.
    pose proof (atlas_cover (IsSmoothAtlas := issmoothatlas_boundary Uc phi psi Vc) p) as c.
    strip_truncations. destruct c as [c u].
    exact (hr c u @ (hr' c u)^).
  Qed.

  Definition boundary_value `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} {k : nat} (w : half_form (I := I) (n := n) k)
    (hw : IsHalfForm Uc phi psi Vc w) (p : space) (X : Fin k -> tangent_space theta cod p)
    : BoundaryValue w p X
    := Trunc_rec (fun c : {c : index & bdom c p} =>
         (boundary_read w c.1 p c.2 X;
          fun d u => boundary_read_chart w hw c.1 d p c.2 u X))
         (atlas_cover (IsSmoothAtlas := issmoothatlas_boundary Uc phi psi Vc) p).

  (** Michor's [i* ω]. *)
  Definition boundary_form `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} {k : nat} (w : half_form (I := I) (n := n) k)
    (hw : IsHalfForm Uc phi psi Vc w) : manifold_form theta cod k
    := fun p X => (boundary_value w hw p X).1.

  Lemma boundary_form_chart `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} {k : nat} (w : half_form (I := I) (n := n) k)
    (hw : IsHalfForm Uc phi psi Vc w) (c : index) (p : space) (u : bdom c p)
    (X : Fin k -> tangent_space theta cod p)
    : boundary_form w hw p X = boundary_read w c p u X.
  Proof. exact ((boundary_value w hw p X).2 c u). Qed.

  Local Lemma tchart_chart_vector `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      (c : index) (p : space) (u u' : bdom c p) (x : fvec (R := R) n)
    : tchart c p u (chart_vector bdom chi theta cod c p u' x) = x.
  Proof.
    destruct (path_ishprop u' u). exact (eisretr (tchart c p u') x).
  Qed.

  (** Its reading in a boundary chart is the slice of the reading of [ω]. *)
  Theorem chart_form_boundary_form `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} {k : nat} (w : half_form (I := I) (n := n) k)
    (hw : IsHalfForm Uc phi psi Vc w) (c : index) (t : fvec (R := R) n) (ht : cod c t)
    (v : Fin k -> fvec (R := R) n)
    : chart_form bdom chi theta cod (boundary_form w hw) c t v = boundary_reading Uc phi w c t v.
  Proof.
    pose proof (atlas_chart (IsSmoothAtlas := issmoothatlas_boundary Uc phi psi Vc) c) as hc.
    rewrite (chart_form_on bdom chi theta cod _ c t ht v).
    rewrite (boundary_form_chart w hw c (theta c t) (modelchart_maps_from (IsModelChart := hc) t ht)).
    unfold boundary_read. rewrite (modelchart_right (IsModelChart := hc) t ht).
    refine (ap (boundary_reading Uc phi w c t) (path_forall _ _ _)). intro a.
    exact (tchart_chart_vector c _ _ _ (v a)).
  Qed.

  Theorem ismanifoldform_boundary_form `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} {k : nat} (w : half_form (I := I) (n := n) k)
    (hw : IsHalfForm Uc phi psi Vc w) : IsManifoldForm theta cod (boundary_form w hw).
  Proof.
    intro p.
    pose proof (atlas_cover (IsSmoothAtlas := issmoothatlas_boundary Uc phi psi Vc) p) as c.
    strip_truncations. destruct c as [c u].
    set (cv := tchart c p u).
    destruct (isformon_boundary_reading Uc phi psi Vc w hw c (chi c p)
                (modelchart_maps_to (IsModelChart := ischart_boundary Uc phi psi Vc c) p u)) as [mw aw].
    assert (e : boundary_form w hw p = fun X => boundary_reading Uc phi w c (chi c p) (fun a => cv (X a))).
    { apply path_forall; intro X. exact (boundary_form_chart w hw c p u X). }
    rewrite e. clear e. split.
    - constructor.
      + intros X a x z. rewrite !update_after.
        change (cv (x + z)) with (tchart c p u (x + z)).
        rewrite (tangent_space_chart_plus bdom chi theta cod c p u x z).
        exact (multilinear_plus (f := boundary_reading Uc phi w c (chi c p)) _ a _ _).
      + intros X a r x. rewrite !update_after.
        change (cv (scalar r x)) with (tchart c p u (scalar r x)).
        rewrite (tangent_space_chart_scale bdom chi theta cod c p u r x).
        exact (multilinear_scalar (f := boundary_reading Uc phi w c (chi c p)) _ a r _).
    - intros X a b q ev.
      exact (alternating_eq (boundary_reading Uc phi w c (chi c p)) (fun d => cv (X d)) a b q (ap cv ev)).
  Qed.

  Theorem issmoothform_boundary_form `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} {k : nat} (w : half_form (I := I) (n := n) k)
    (hw : IsHalfForm Uc phi psi Vc w) (hs : IsSmoothHalfForm Vc w)
    : IsSmoothForm bdom chi theta cod (boundary_form w hw).
  Proof.
    intros c v. apply issmoothon_local. intros t ht.
    refine (Trunc_functor (-1) _ (hs c.1 (fprepend 0 t) ht)).
    intros [W [F [[oW wt] [[_ sF] eF]]]].
    assert (oV : IsOpenVec (cod c ⊓ (fun s => W (fprepend 0 s))))
      by exact (isopenvec_meet _ _ (modelchart_open_cod (IsModelChart := ischart_boundary Uc phi psi Vc c))
                  (isopenvec_slice W oW)).
    refine (cod c ⊓ (fun s => W (fprepend 0 s)); (oV, (ht, wt), fun s hs' => fst hs', _)).
    refine (issmoothon_ext _ (fun s => F (fprepend 0 s) (fun a => fprepend 0 (v a))) _ _ _).
    - intros s [cs ws]. rewrite (chart_form_boundary_form w hw c s cs v).
      exact (eF _ _ ws cs).
    - exact (issmoothon_compose _ oV W oW (fun s => fprepend 0 s) _ (fun s hs' => snd hs')
               (issmoothmapon_fprepend _ oV) (sF _)).
  Qed.

  (** * 4. Sums and support *)

  Theorem boundary_form_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} {k : nat} (a b : half_form (I := I) (n := n) k)
    (ha : IsHalfForm Uc phi psi Vc a) (hb : IsHalfForm Uc phi psi Vc b)
    (hc : IsHalfForm Uc phi psi Vc (hform_plus a b)) (p : space)
    (X : Fin k -> tangent_space theta cod p)
    : boundary_form (hform_plus a b) hc p X
      = mform_plus theta cod (boundary_form a ha) (boundary_form b hb) p X.
  Proof.
    pose proof (atlas_cover (IsSmoothAtlas := issmoothatlas_boundary Uc phi psi Vc) p) as c.
    strip_truncations. destruct c as [c u].
    change (boundary_form (hform_plus a b) hc p X
            = boundary_form a ha p X + boundary_form b hb p X).
    rewrite !(boundary_form_chart _ _ c p u X). reflexivity.
  Qed.

  (** [i* ω] vanishes at a point where [ω] does. *)
  Theorem issupportedin_boundary_form `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} {k : nat} (w : half_form (I := I) (n := n) k)
    (hw : IsHalfForm Uc phi psi Vc w) (K : M -> HProp) (hK : IsHalfSupportedIn psi Vc w K)
    : IsSupportedIn theta cod (boundary_form w hw) (fun p => K p.1).
  Proof.
    intros p np X.
    pose proof (atlas_cover (IsSmoothAtlas := issmoothatlas_boundary Uc phi psi Vc) p) as c.
    strip_truncations. destruct c as [c u].
    rewrite (boundary_form_chart w hw c p u X).
    unfold boundary_read, boundary_reading.
    refine (hK c.1 _ _ _ _).
    - exact (modelchart_maps_to (IsModelChart := ischart_boundary Uc phi psi Vc c) p u).
    - rewrite (boundary_phi_slice Uc phi psi Vc c p u).
      rewrite (hchart_left (IsHalfChart := hatlas_chart c.1) p.1 u). exact np.
  Qed.

  (** The boundary is closed: off it, a chart reads [x₀ < 0]. *)
  Theorem closed_boundary_point `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} : closed (boundary_point Uc phi).
  Proof.
    pose proof (isopenvec_half_interior (halfspace n) (isopenhalf_halfspace n)) as oW.
    set (W := half_interior (halfspace n)) in oW.
    refine (open_ext (sup (fun i => Uc i ⊓ preimage (phi i) W)) _ _ _
              (open_sup I _ (fun i => hchart_open_preimage (IsHalfChart := hatlas_chart i) W oW))).
    - intros x h. rewrite sup_subset_at in h. strip_truncations. destruct h as [i [ui wx]].
      intro hb. pose proof (fst (boundary_point_chart Uc phi psi Vc i x ui) hb) as e.
      pose proof (snd wx) as lt. change (phi i x fin_zero < 0) in lt.
      rewrite e in lt. exact (Rlt_irrefl 0 lt).
    - intros x nb. pose proof (hatlas_cover x) as c. strip_truncations. destruct c as [i u].
      rewrite sup_subset_at. apply tr. exists i. refine (u, _).
      pose proof (hchart_open_cod (IsHalfChart := hatlas_chart i)) as oV.
      pose proof (fst oV _ (hchart_maps_to (IsHalfChart := hatlas_chart i) x u)) as h0.
      refine (h0, _).
      destruct (Rle_lt_dec 0 (phi i x fin_zero)) as [p | p]; [| exact p].
      exact (Empty_rec (nb (snd (boundary_point_chart Uc phi psi Vc i x u)
                              (Rle_antisym _ _ h0 p)))).
  Qed.

  (** Michor's [∫_{∂M} i* ω] is defined: [i* ω] has compact support, as [ω] has. *)
  Theorem iscompactlysupported_boundary_form `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (w : half_form (I := I) (n := n) n)
    (hw : IsHalfForm Uc phi psi Vc w) (hc : IsCompactlySupportedHalf psi Vc w)
    : IsCompactlySupported theta cod (boundary_form w hw).
  Proof.
    refine (Trunc_functor (-1) _ hc). intros [K [cK hK]].
    exact ((fun p => K p.1); (compact_sub_closed (boundary_point Uc phi) K cK closed_boundary_point,
                              issupportedin_boundary_form w hw K hK)).
  Qed.

End BoundaryForm.
