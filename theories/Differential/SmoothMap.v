(** Smooth maps between manifolds. With smooth atlases
    (Differential/Atlas) [(Ucᵢ, φᵢ, ψᵢ, Vcᵢ)] on [M] and
    [(Uc'ⱼ, φ'ⱼ, ψ'ⱼ, Vc'ⱼ)] on [N], a map [F : M → N] is smooth when it
    is continuous and every reading [φ'ⱼ ∘ F ∘ ψᵢ] through charts is
    smooth on its domain [Vcᵢ ∩ ψᵢ⁻¹ F⁻¹ Uc'ⱼ] ([IsSmoothMap]). The
    identity is smooth ([issmoothmap_idmap]), smooth maps compose
    ([issmoothmap_compose]), and a smooth function after a smooth map is
    a smooth function ([issmoothfunction_compose]). Both compositions
    read the composite near a point through a chart of the middle space
    and glue with Differential/SmoothLocal's [issmoothon_local].
    Examples: [IsSmoothMap] unfolds to its definition, and the identity
    of [Rⁿ] with its one chart is smooth.

    Original, following Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), 1.3 (p. 3). Michor asks,
    for each [x] and a chart [(V, v)] of [N] at [F x], for a chart
    [(U, u)] at [x] with [F(U) ⊆ V] and [v ∘ F ∘ u⁻¹] smooth; here
    continuity is asked instead, and every pair of charts read on its
    open domain, which is the equivalent form that needs no shrinking of
    charts.

    Contents:
    1. Smooth maps
    2. Composition
    3. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space.
From Quince.Analysis Require Import OpenVec OpenSubsets.
From Quince.Differential Require Import CkOn SmoothOn SmoothLocal ModelChart Chart Atlas.

Local Open Scope hierarchy_scope.

(** * 1. Smooth maps *)

(** [F] is continuous and smooth read through every pair of charts. *)
Definition IsSmoothMap `{lem : ExcludedMiddle} `{ua : Univalence}
    {M N : Type} `{Open M} `{Open N} {n m : nat} {I J : Type}
  (psi : I -> fvec (R := R) n -> M) (Vc : I -> fvec (R := R) n -> HProp)
  (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (F : M -> N) : Type
  := IsContinuous F
     * forall i j, IsSmoothMapOn (Vc i ⊓ preimage (psi i) (preimage F (Uc' j)))
                     (fun y => phi' j (F (psi i y))).

Example issmoothmap_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {M N : Type} `{Open M} `{Open N} {n m : nat} {I J : Type}
  (psi : I -> fvec (R := R) n -> M) (Vc : I -> fvec (R := R) n -> HProp)
  (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (F : M -> N)
  : IsSmoothMap psi Vc Uc' phi' F
    = (IsContinuous F
       * forall i j, IsSmoothMapOn (Vc i ⊓ preimage (psi i) (preimage F (Uc' j)))
                       (fun y => phi' j (F (psi i y))))%type
  := idpath.

(** The identity reads as the transitions. *)
Lemma issmoothmap_idmap `{lem : ExcludedMiddle} `{ua : Univalence}
    {M : Type} `{Open M} {n : nat} {I : Type}
  (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
  (Vc : I -> fvec (R := R) n -> HProp) `{!IsSmoothAtlas Uc phi psi Vc}
  : IsSmoothMap psi Vc Uc phi idmap.
Proof. exact (fun V oV => oV, fun i j => atlas_smooth i j). Qed.

(** * 2. Composition *)

Section Compose.

  Context {M N P : Type} `{Open M} `{Open N} `{Open P} {n m p : nat} {I J L : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m)
    (psi' : J -> fvec (R := R) m -> N) (Vc' : J -> fvec (R := R) m -> HProp).

  (** The domain of a reading of [F] through charts is open. *)
  Lemma smoothmap_domain_open `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (F : M -> N) (cF : IsContinuous F) (i : I) (O : N -> HProp)
    (oO : is_open O) : IsOpenVec (Vc i ⊓ preimage (psi i) (preimage F O)).
  Proof. exact (modelchart_open_image (IsModelChart := atlas_chart i) _ (cF O oO)). Qed.

  (** Near [y], read through a chart [j] of [N] at [F (ψᵢ y)]: on
      [Vcᵢ ∩ ψᵢ⁻¹ F⁻¹ Uc'ⱼ], [g ∘ F ∘ ψᵢ] is [g ∘ ψ'ⱼ] after the reading
      of [F]. *)
  Lemma smoothmap_read `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N) (i : I) (j : J) {X : Type} (g : N -> X)
    (y : fvec (R := R) n) (hy : (Vc i ⊓ preimage (psi i) (preimage F (Uc' j))) y)
    : g (psi' j (phi' j (F (psi i y)))) = g (F (psi i y)).
  Proof. exact (ap g (modelchart_left (IsModelChart := atlas_chart j) _ (snd hy))). Qed.

  (** A smooth function after a smooth map is smooth. *)
  Theorem issmoothfunction_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (F : M -> N) (hF : IsSmoothMap psi Vc Uc' phi' F)
    (f : N -> R) (hf : IsSmoothFunction psi' Vc' f)
    : IsSmoothFunction psi Vc (fun x => f (F x)).
  Proof.
    intro i. apply issmoothon_local. intros y u.
    pose proof (atlas_cover (F (psi i y))) as hj. strip_truncations. destruct hj as [j uj].
    set (W := Vc i ⊓ preimage (psi i) (preimage F (Uc' j))).
    assert (oW : IsOpenVec W)
      by exact (smoothmap_domain_open F (fst hF) i _ (modelchart_open_dom (IsModelChart := atlas_chart j))).
    refine (tr (W; (oW, (u, uj), fun _ h => fst h, _))).
    refine (issmoothon_ext W _ _ (fun z hz => smoothmap_read F i j f z hz) _).
    refine (issmoothon_compose W oW (Vc' j) (atlas_open_cod Uc' phi' psi' Vc' j)
              (fun z => phi' j (F (psi i z))) (fun z => f (psi' j z)) _ (snd hF i j) (hf j)).
    intros z hz. exact (modelchart_maps_to (IsModelChart := atlas_chart j) _ (snd hz)).
  Qed.

  Context (Uc'' : L -> P -> HProp) (phi'' : L -> P -> fvec (R := R) p) (psi'' : L -> fvec (R := R) p -> P)
    (Vc'' : L -> fvec (R := R) p -> HProp).

  (** Smooth maps compose: near each point, through a chart of [N],
      the reading of [G ∘ F] is the reading of [G] after that of [F]. *)
  Theorem issmoothmap_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      `{AP : !IsSmoothAtlas Uc'' phi'' psi'' Vc''}
      (F : M -> N) (G : N -> P) (hF : IsSmoothMap psi Vc Uc' phi' F)
    (hG : IsSmoothMap psi' Vc' Uc'' phi'' G)
    : IsSmoothMap psi Vc Uc'' phi'' (fun x => G (F x)).
  Proof.
    split; [exact (fun W oW => fst hF _ (fst hG W oW))|].
    intros i k. apply issmoothmapon_local. intros y hy.
    pose proof (atlas_cover (F (psi i y))) as hj. strip_truncations. destruct hj as [j uj].
    set (A := Vc i ⊓ preimage (psi i) (preimage F (Uc' j))).
    set (D := Vc i ⊓ preimage (psi i) (preimage (fun x => G (F x)) (Uc'' k))).
    assert (oUk : is_open (Uc'' k))
      by exact (modelchart_open_dom (IsModelChart := atlas_chart k)).
    assert (oAj : IsOpenVec A)
      by exact (smoothmap_domain_open F (fst hF) i _ (modelchart_open_dom (IsModelChart := atlas_chart j))).
    assert (oDk : IsOpenVec D)
      by exact (smoothmap_domain_open F (fst hF) i _ (fst hG _ oUk)).
    assert (oW : IsOpenVec (A ⊓ D))
      by exact (isopenvec_meet A D oAj oDk).
    refine (tr (A ⊓ D; (oW, ((fst hy, uj), hy), fun _ h => snd h, _))).
    intro l.
    refine (issmoothon_ext (A ⊓ D) _ _
              (fun z hz => smoothmap_read F i j (fun x => phi'' k (G x) l) z (fst hz)) _).
    refine (issmoothon_compose (A ⊓ D) oW (Vc' j ⊓ preimage (psi' j) (preimage G (Uc'' k)))
              (modelchart_open_image (IsModelChart := atlas_chart j) _ (fst hG _ oUk))
              (fun z => phi' j (F (psi i z))) (fun z => phi'' k (G (psi' j z)) l) _
              (fun l' => issmoothon_subset A (A ⊓ D) (fun _ h => fst h) _ (snd hF i j l'))
              (snd hG j k l)).
    intros z hz. split.
    - exact (modelchart_maps_to (IsModelChart := atlas_chart j) _ (snd (fst hz))).
    - exact (transport (fun x => Uc'' k (G x)) (smoothmap_read F i j idmap z (fst hz))^
               (snd (snd hz))).
  Qed.

End Compose.

(** * 3. Examples *)

(** The identity of [Rⁿ], with its one chart, is smooth. *)
Example issmoothmap_idmap_fvec `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
  : @IsSmoothMap _ _ (fvec (R := R) n) (fvec (R := R) n) (open_fvec n) (open_fvec n) n n Unit Unit
      (fun _ => idmap) (fun _ _ => Build_HProp Unit) (fun _ _ => Build_HProp Unit)
      (fun _ => idmap) idmap
  := issmoothmap_idmap (M := fvec n) (n := n) (I := Unit) _ _ _ _
       (IsSmoothAtlas0 := issmoothatlas_id n).
