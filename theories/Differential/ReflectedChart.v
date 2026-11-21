(** The charts of an orientation. Given an orientation [s] of an atlas and a
    coordinate [r], the charts over [I × Bool] restrict chart [i] to where [s i]
    is the sign of [b] ([sign_part], open since [s i] is continuous with values
    [±1]) and compose with [reflect_coord b] ([ischart_reflected]). They cover
    [M], and their transitions are smooth ([reflected_atlas]).

    Original, over [Differential/ReflectCoord], [Orientation] and
    [TransitionJacobian]; the construction behind Michor, *Topics in Differential
    Geometry* (2008), author's PDF, 10.7 (p. 127), which calls the statement
    obvious. That this atlas is oriented is [Differential/OrientationAtlas].

    Contents:
    1. The reflected charts
    2. The reflected atlas

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets CRingTactic.
From Quince.Reals Require Import Axioms Order Inequalities MinMax Derived.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Topology Require Import Space.
From Quince.Analysis Require Import OpenVec OpenSubsets.
From Quince.Differential Require Import CkOn SmoothOn ModelChart Chart Atlas TransitionJacobian
  Orientation
  ReflectCoord.

Local Open Scope hierarchy_scope.

Section ReflectedAtlas.

  Context {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) (s : I -> fvec (R := R) n -> R) (r : Fin n).

  Local Notation refl := (reflect_coord r).
  Local Notation fl := (flip_coord r).

  (** * 1. The reflected charts *)

  (** The part of chart [i]'s image where the sign is that of [b]. *)
  Definition sign_part `{ua : Univalence} (p : I * Bool) : fvec (R := R) n -> HProp
    := Vc (fst p) ⊓ (fun y => Build_HProp (s (fst p) y = bool_sign (snd p))).

  Definition reflected_dom `{ua : Univalence} (p : I * Bool) : M -> HProp
    := Uc (fst p) ⊓ preimage (phi (fst p)) (sign_part p).

  Definition reflected_phi (p : I * Bool) (x : M) : fvec (R := R) n
    := refl (snd p) (phi (fst p) x).

  Definition reflected_psi (p : I * Bool) (y : fvec (R := R) n) : M
    := psi (fst p) (refl (snd p) y).

  Definition reflected_cod `{ua : Univalence} (p : I * Bool) : fvec (R := R) n -> HProp
    := preimage (refl (snd p)) (sign_part p).

  Example reflected_phi_true (i : I) (x : M) (a : Fin n)
    : reflected_phi (i, true) x a = flip_coord r true a * phi i x a
    := idpath.

  Example sign_part_at `{ua : Univalence} (i : I) (b : Bool) (y : fvec (R := R) n) (hv : Vc i y)
    (e : s i y = bool_sign b) : sign_part (i, b) y
    := (hv, e).

  Example reflected_dom_at `{ua : Univalence} (p : I * Bool) (x : M)
    : reflected_dom p x
      = (Uc (fst p) ⊓ preimage (phi (fst p)) (sign_part p)) x
    := idpath.

  Example reflected_psi_at (p : I * Bool) (y : fvec (R := R) n)
    : reflected_psi p y = psi (fst p) (refl (snd p) y)
    := idpath.

  Example reflected_cod_at `{ua : Univalence} (p : I * Bool) (y : fvec (R := R) n)
    : reflected_cod p y = sign_part p (refl (snd p) y)
    := idpath.

  Lemma isopenvec_sign_part `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (hs : IsOrientation Uc phi psi Vc s)
      (p : I * Bool) : IsOpenVec (sign_part p).
  Proof.
    destruct p as [i b]. intros y [vy ey].
    pose proof (atlas_open_cod Uc phi psi Vc i y vy) as hV.
    pose proof (fst (snd hs) i y vy 1 Rlt_0_1) as hC.
    strip_truncations. destruct hV as [e [he hb]]. destruct hC as [d [hd hc]].
    apply tr. exists (Rmin e d). refine (Rmin_pos _ _ he hd, fun k hk => _).
    pose proof (hb k (Rlt_le_trans _ _ _ hk (Rmin_l e d))) as v'.
    pose proof (hc k (Rlt_le_trans _ _ _ hk (Rmin_r e d))) as q.
    refine (v', _).
    refine (_ @ ey).
    refine (sign_near _ _ (fst hs i _ v') (fst hs i y vy) _).
    assert (e1 : dot (fun _ : Fin 1 => s i (y + k) - s i y) (fun _ : Fin 1 => s i (y + k) - s i y)
                 = (s i (y + k) - s i y) * (s i (y + k) - s i y)).
    { cbn. cring_paths. }
    rewrite <- e1. exact q.
  Qed.

  Local Lemma isopenvec_iff (U W : fvec (R := R) n -> HProp) (h : forall y, U y -> W y)
    (h' : forall y, W y -> U y) (oU : IsOpenVec U) : IsOpenVec W.
  Proof.
    intros y hy. pose proof (oU y (h' y hy)) as ho. strip_truncations. destruct ho as [e [he hb]].
    apply tr. exists e. exact (he, fun k hk => h _ (hb k hk)).
  Qed.

  Definition ischart_reflected `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (hs : IsOrientation Uc phi psi Vc s) (p : I * Bool)
    : IsChart (reflected_dom p) (reflected_phi p) (reflected_psi p) (reflected_cod p).
  Proof.
    destruct p as [i b]. pose proof (atlas_chart (Uc := Uc) (phi := phi) (psi := psi) (Vc := Vc) i) as ci.
    snapply Build_IsModelChart.
    - exact (modelchart_open_preimage (IsModelChart := ci) _ (isopenvec_sign_part hs (i, b))).
    - exact (isopenvec_reflect_coord r b _ (isopenvec_sign_part hs (i, b))).
    - intros x [ux hx]. change (sign_part (i, b) (refl b (refl b (phi i x)))).
      rewrite (reflect_coord_reflect_coord r). exact hx.
    - intros y hy. refine (modelchart_maps_from (IsModelChart := ci) _ (fst hy), _).
      change (sign_part (i, b) (phi i (psi i (refl b y)))).
      rewrite (modelchart_right (IsModelChart := ci) _ (fst hy)). exact hy.
    - intros x [ux hx]. change (psi i (refl b (refl b (phi i x))) = x).
      rewrite (reflect_coord_reflect_coord r). exact (modelchart_left (IsModelChart := ci) x ux).
    - intros y hy. change (refl b (phi i (psi i (refl b y))) = y).
      rewrite (modelchart_right (IsModelChart := ci) _ (fst hy)). exact (reflect_coord_reflect_coord r b y).
    - intros O oO.
      pose proof (isopenvec_reflect_coord r b _ (isopenvec_meet _ _ (isopenvec_sign_part hs (i, b))
                                             (modelchart_open_image (IsModelChart := ci) O oO))) as hU.
      exact (isopenvec_iff _ _ (fun y hy => (fst hy, snd (snd hy)))
               (fun y hy => (fst hy, (fst (fst hy), snd hy))) hU).
    - intros W oW.
      pose proof (modelchart_open_preimage (IsModelChart := ci) (sign_part (i, b) ⊓ preimage (refl b) W)
                    (isopenvec_meet _ _ (isopenvec_sign_part hs (i, b)) (isopenvec_reflect_coord r b W oW))) as ho.
      refine (transport is_open _ ho).
      apply path_forall; intro x. apply path_iff_hprop.
      + exact (fun h => ((fst h, fst (snd h)), snd (snd h))).
      + exact (fun h => (fst (fst h), (snd (fst h), snd h))).
  Qed.

  (** * 2. The reflected atlas *)

  Lemma reflected_cover `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (hs : IsOrientation Uc phi psi Vc s)
      (x : M) : merely {p : I * Bool & reflected_dom p x}.
  Proof.
    pose proof (atlas_cover (Uc := Uc) (phi := phi) (psi := psi) (Vc := Vc) x) as h.
    strip_truncations. destruct h as [i ux]. apply tr.
    pose proof (modelchart_maps_to (IsModelChart := atlas_chart i) x ux) as v.
    destruct (sign_of_square _ (fst hs i _ v)) as [b e].
    exact ((i, b); (ux, (v, e))).
  Qed.

  Lemma reflected_maps `{ua : Univalence} (p q : I * Bool)
    : MapsInto (reflected_cod p ⊓ preimage (reflected_psi p) (reflected_dom q))
        (transition_dom Uc psi Vc (fst p) (fst q)) (refl (snd p)).
  Proof. intros y hy. exact (fst (fst hy), fst (snd hy)). Qed.

  Lemma reflected_dom_open `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (hs : IsOrientation Uc phi psi Vc s) (p q : I * Bool)
    : IsOpenVec (reflected_cod p ⊓ preimage (reflected_psi p) (reflected_dom q)).
  Proof.
    exact (chart_transition_open _ _ _ _ _ _ _ _ (ci := ischart_reflected hs p) (cj := ischart_reflected hs q)).
  Qed.

  Lemma reflected_read_smooth `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (p : I * Bool) (j : I) (a : Fin n)
    (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (hU : MapsInto U (transition_dom Uc psi Vc (fst p) j) (refl (snd p)))
    : IsSmoothOn U (fun y => phi j (psi (fst p) (refl (snd p) y)) a).
  Proof.
    exact (issmoothon_compose U oU _ (transition_dom_open Uc phi psi Vc (fst p) j) (refl (snd p))
             (fun w => transition_map phi psi (fst p) j w a) hU
             (issmoothmap_reflect_coord r U oU (snd p)) (atlas_smooth (fst p) j a)).
  Qed.

  Definition reflected_atlas `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (hs : IsOrientation Uc phi psi Vc s)
    : IsSmoothAtlas reflected_dom reflected_phi reflected_psi reflected_cod.
  Proof.
    snapply Build_IsSmoothAtlas.
    - exact (ischart_reflected hs).
    - exact (reflected_cover hs).
    - intros p q a. pose proof (reflected_dom_open hs p q) as oU.
      exact (issmoothon_mult _ oU _ _ (issmoothon_const _ oU (fl (snd q) a))
               (reflected_read_smooth p (fst q) a _ oU (reflected_maps p q))).
  Qed.

End ReflectedAtlas.
