(** Charts and atlases with boundary. A chart with boundary [(Uc, φ, ψ, Vc)]
    identifies an open [Uc] of [M] with an open subset [Vc] of the half-space
    ([IsHalfChart]); an atlas with boundary covers [M] by such charts with smooth
    transitions ([IsHalfAtlas]), and a type with one is a set
    ([ishset_halfatlas]). The transitions are inverse to each other and
    their domains are open in the half-space ([half_transition_dom_open],
    [half_transition_inverse]). The half-space itself is the first example
    ([half_model], [ishalfatlas_model]).

    Original, following Michor, *Topics in Differential Geometry* (2008),
    author's PDF, 10.8 (p. 128). As in [Differential/Chart], [ψ] is a total map
    whose values off [Vc] say nothing. Michor's [M] is second countable and
    metrizable, with an equivalence class of atlases; here [M] has one atlas, and
    Hausdorff with a countable base is asked where it is used, as in
    [Differential/Atlas] ([Differential/BoundaryAtlas]).

    Contents:
    1. Charts and atlases with boundary
    2. Transitions
    3. The half-space as a manifold with boundary

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Algebra Require Import FreeModule.
From Quince.Analysis Require Import OpenVec.
From Quince.Topology Require Import Space Subspace.
From Quince.Differential Require Import SmoothOn Chart HalfSpace.

Local Open Scope hierarchy_scope.

(** * 1. Charts and atlases with boundary *)

(** [φ] maps the open [Uc] of [M] onto [Vc], open in the half-space, with
    inverse [ψ]; open subsets of [Uc] and of [Vc] correspond. *)
Class IsHalfChart `{ua : Univalence} {M : Type} `{Open M} {n : nat} (Uc : M -> HProp)
  (phi : M -> fvec (R := R) n.+1) (psi : fvec (R := R) n.+1 -> M)
  (Vc : fvec (R := R) n.+1 -> HProp) := {
  hchart_open_dom : is_open Uc ;
  hchart_open_cod : IsOpenHalf Vc ;
  hchart_maps_to : forall x, Uc x -> Vc (phi x) ;
  hchart_maps_from : forall y, Vc y -> Uc (psi y) ;
  hchart_left : forall x, Uc x -> psi (phi x) = x ;
  hchart_right : forall y, Vc y -> phi (psi y) = y ;
  hchart_open_image : forall O, is_open O -> IsOpenHalf (Vc ⊓ preimage psi O) ;
  hchart_open_preimage : forall W, IsOpenVec W -> is_open (Uc ⊓ preimage phi W) }.

(** Charts with boundary covering [M], with smooth transitions. *)
Class IsHalfAtlas `{lem : ExcludedMiddle} `{ua : Univalence}
  {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
  (phi : I -> M -> fvec (R := R) n.+1) (psi : I -> fvec (R := R) n.+1 -> M)
  (Vc : I -> fvec (R := R) n.+1 -> HProp) := {
  hatlas_chart : forall i, IsHalfChart (Uc i) (phi i) (psi i) (Vc i) ;
  hatlas_cover : forall x, merely {i : I & Uc i x} ;
  hatlas_smooth : forall i j,
    IsSmoothHalf (Vc i ⊓ preimage (psi i) (Uc j)) (fun y => phi j (psi i y)) }.

(** A manifold with an atlas with boundary is a set: a path read through a
    chart at its start is a path of [Rⁿ⁺¹], which is a set. *)
Theorem ishset_halfatlas `{lem : ExcludedMiddle} `{ua : Univalence} {M : Type} `{Open M}
    {n : nat} {I : Type} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n.+1)
  (psi : I -> fvec (R := R) n.+1 -> M) (Vc : I -> fvec (R := R) n.+1 -> HProp)
  `{A : !IsHalfAtlas Uc phi psi Vc}
  : IsHSet M.
Proof.
  apply istrunc_S. intros x y.
  pose proof (hatlas_cover x) as cx. strip_truncations. destruct cx as [i u].
  pose proof (hchart_left (IsHalfChart := hatlas_chart i)) as cl.
  assert (key : forall (z : M) (p : x = z),
             p = (cl x u)^ @ ap (psi i) (ap (phi i) p) @ cl z (transport (Uc i) p u)).
  { intros z p. destruct p. cbn. rewrite concat_p1. exact (concat_Vp _)^. }
  apply hprop_allpath. intros p q.
  rewrite (key y p), (key y q).
  rewrite (path_ishprop (ap (phi i) p) (ap (phi i) q)).
  rewrite (path_ishprop (transport (Uc i) p u) (transport (Uc i) q u)).
  reflexivity.
Qed.

(** * 2. Transitions *)

Section Transitions.

  Context {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n.+1) (psi : I -> fvec (R := R) n.+1 -> M)
    (Vc : I -> fvec (R := R) n.+1 -> HProp).

  Definition half_transition_dom (i j : I) : fvec (R := R) n.+1 -> HProp
    := Vc i ⊓ preimage (psi i) (Uc j).

  Definition half_transition_map (i j : I) (y : fvec (R := R) n.+1) : fvec (R := R) n.+1
    := phi j (psi i y).

  Lemma half_transition_dom_open `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsHalfAtlas0 : !IsHalfAtlas Uc phi psi Vc}
    (i j : I) : IsOpenHalf (half_transition_dom i j).
  Proof.
    exact (hchart_open_image (IsHalfChart := hatlas_chart i) (Uc j)
             (hchart_open_dom (IsHalfChart := hatlas_chart j))).
  Qed.

  Lemma half_transition_smooth `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsHalfAtlas0 : !IsHalfAtlas Uc phi psi Vc}
    (i j : I)
    : IsSmoothHalf (half_transition_dom i j) (half_transition_map i j).
  Proof. exact (hatlas_smooth i j). Qed.

  Lemma half_transition_maps `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsHalfAtlas0 : !IsHalfAtlas Uc phi psi Vc}
    (i j : I) (y : fvec (R := R) n.+1) (hy : half_transition_dom i j y)
    : half_transition_dom j i (half_transition_map i j y).
  Proof.
    refine (hchart_maps_to (IsHalfChart := hatlas_chart j) _ (snd hy), _).
    change (Uc i (psi j (phi j (psi i y)))).
    rewrite (hchart_left (IsHalfChart := hatlas_chart j) _ (snd hy)).
    exact (hchart_maps_from (IsHalfChart := hatlas_chart i) y (fst hy)).
  Qed.

  Theorem half_transition_inverse `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsHalfAtlas0 : !IsHalfAtlas Uc phi psi Vc}
    (i j : I) (y : fvec (R := R) n.+1)
    (hy : half_transition_dom i j y)
    : half_transition_map j i (half_transition_map i j y) = y.
  Proof.
    unfold half_transition_map.
    rewrite (hchart_left (IsHalfChart := hatlas_chart j) _ (snd hy)).
    exact (hchart_right (IsHalfChart := hatlas_chart i) y (fst hy)).
  Qed.

End Transitions.

(** * 3. The half-space as a manifold with boundary *)

Definition half_model `{ua : Univalence} (n : nat) : Type
  := {x : fvec (R := R) n.+1 & halfspace n x}.

Definition open_half_model `{ua : Univalence} (n : nat) : Open (half_model n)
  := @open_sub _ (open_fvec n.+1) (halfspace n).

Example open_half_model_at `{ua : Univalence} (n : nat) (V : half_model n -> HProp)
  : open_half_model n V
    = forall p, V p -> merely {U : fvec (R := R) n.+1 -> HProp
        & (IsOpenVec U * U p.1 * forall q, U q.1 -> V q)%type}
  := idpath.

Section Model.

  Context (n : nat).

  Local Instance open_half_model_inst `{ua : Univalence} : Open (half_model n) := open_half_model n.

  (** The projection and a section of it, [0] off the half-space. *)
  Definition half_model_psi `{lem : ExcludedMiddle} `{ua : Univalence} (y : fvec (R := R) n.+1)
    : half_model n
    := match Rle_lt_dec (y fin_zero) 0 with
       | inl h => (y; h)
       | inr _ => ((0 : fvec (R := R) n.+1); Rle_refl (0 : R))
       end.

  Lemma half_model_psi_on `{lem : ExcludedMiddle} `{ua : Univalence} (y : fvec (R := R) n.+1)
    (h : halfspace n y)
    : (half_model_psi y).1 = y.
  Proof.
    unfold half_model_psi. destruct (Rle_lt_dec (y fin_zero) 0) as [p | p].
    - reflexivity.
    - exact (Empty_rec (Rlt_not_le _ _ p h)).
  Qed.

  Lemma half_model_left `{lem : ExcludedMiddle} `{ua : Univalence} (x : half_model n)
    : half_model_psi x.1 = x.
  Proof. apply path_sigma_hprop. exact (half_model_psi_on x.1 x.2). Qed.

  Lemma isopenhalf_halfspace `{ua : Univalence} : IsOpenHalf (halfspace n).
  Proof.
    refine ((fun _ h => h), fun y _ => tr (1; (Rlt_0_1, fun _ _ h => h))).
  Qed.

  Global Instance ishalfchart_model `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsHalfChart (fun _ : half_model n => Build_HProp Unit) pr1 half_model_psi (halfspace n).
  Proof.
    snapply Build_IsHalfChart.
    - intros p _. exact (tr ((fun _ => Build_HProp Unit); (isopenvec_full, tt, fun _ _ => tt))).
    - exact isopenhalf_halfspace.
    - intros x _. exact x.2.
    - intros y _. exact tt.
    - intros x _. exact (half_model_left x).
    - exact half_model_psi_on.
    - intros O oO. refine ((fun _ hy => fst hy), _). intros y [hy oy].
      pose proof (oO _ oy) as hU. strip_truncations. destruct hU as [U [[oU uy] sU]].
      rewrite (half_model_psi_on y hy) in uy.
      pose proof (oU y uy) as hr. strip_truncations. destruct hr as [r [pr hr]].
      apply tr. exists r. refine (pr, fun k hk hh => (hh, _)).
      apply sU. rewrite (half_model_psi_on _ hh). exact (hr k hk).
    - intros W oW p [_ wp]. exact (tr (W; (oW, wp, fun q wq => (tt, wq)))).
  Qed.

  Global Instance ishalfatlas_model `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsHalfAtlas (I := Unit) (fun _ (_ : half_model n) => Build_HProp Unit) (fun _ => pr1)
        (fun _ => half_model_psi) (fun _ => halfspace n).
  Proof.
    snapply Build_IsHalfAtlas.
    - intro i. exact ishalfchart_model.
    - intro x. exact (tr (tt; tt)).
    - intros i j.
      refine (issmoothhalf_restrict _ (fun _ => Build_HProp Unit) isopenvec_full
                (fun _ _ => tt) idmap _ _ (fun z hz => (half_model_psi_on z (fst hz))^)).
      intro k. exact (issmoothon_coord _ isopenvec_full k).
  Qed.

  Example half_model_project `{lem : ExcludedMiddle} `{ua : Univalence} (x : half_model n)
    : (half_model_psi x.1).1 = x.1
    := half_model_psi_on x.1 x.2.

End Model.

