(** An orientation gives an oriented atlas. The Jacobian of a transition of the
    charts of [Differential/ReflectedChart] is the old one with row and column
    [r] scaled by the two signs ([reflected_jacobian]), so its determinant is
    [bool_sign c · det J · bool_sign b] ([det_reflected_jacobian]), which is the
    positive quantity [IsOrientation] gives ([isorientedatlas_reflected]). The
    identity is smooth from each atlas to the other, so the new atlas is one for
    the same smooth structure ([issmoothmap_reflected_to],
    [issmoothmap_reflected_from]), as Michor's 10.7 asks. In every dimension an
    orientation has such an atlas ([oriented_atlas_of_orientation]): for
    [n = 0] there is no coordinate to reflect and every determinant is [1], so
    the given atlas serves.

    Original, over [Differential/ReflectedChart], [ReflectCoord], [Orientation] and
    [TransitionJacobian]. Michor, *Topics in Differential Geometry* (2008),
    author's PDF, 10.7 (p. 127): an atlas "for the smooth structure of [M]" with
    [det d(u_α ∘ u_β⁻¹)(u_β(x)) > 0]. Michor calls the equivalence with a trivial
    [Or(M)] obvious; the reflection is written out here.

    Contents:
    1. Its Jacobians and its orientation
    2. The same smooth structure
    3. In every dimension

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets CRingTactic.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.LinearAlgebra Require Import Determinant.
From Quince.Topology Require Import Space.
From Quince.Differential Require Import CkOn SmoothOn ModelChart Chart Atlas SmoothMap ChartJacobian
  TransitionJacobian Orientation ReflectCoord ReflectedChart.

Local Open Scope hierarchy_scope.

Section OrientationAtlas.

  Context {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) (s : I -> fvec (R := R) n -> R) (r : Fin n).

  Local Notation refl := (reflect_coord r).
  Local Notation fl := (flip_coord r).
  Local Notation rU := (reflected_dom Uc phi Vc s).
  Local Notation rP := (reflected_phi phi r).
  Local Notation rG := (reflected_psi psi r).
  Local Notation rV := (reflected_cod Vc s r).
  Local Notation rA hs := (reflected_atlas Uc phi psi Vc s r hs).

  (** * 1. Its Jacobians and its orientation *)

  Local Notation rdom := (transition_dom rU rG rV).
  Local Notation rjac hs := (transition_jacobian rU rP rG
                            rV (A := (rA hs))).
  Local Notation jac := (transition_jacobian Uc phi psi Vc).

  (** [J'(y) = F_c · J(reflect_coord y) · F_b], entry by entry. *)
  Theorem reflected_jacobian `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (hs : IsOrientation Uc phi psi Vc s)
      (p q : I * Bool) (y : fvec (R := R) n) (hy : rdom p q y) (l k : Fin n)
    : (rjac hs) p q y l k
      = fl (snd q) l * jac (fst p) (fst q) (refl (snd p) y) l k * fl (snd p) k.
  Proof.
    pose proof ((reflected_dom_open Uc phi psi Vc s r hs) p q) as oU.
    refine (rpartial_compose_value _ oU _ (transition_dom_open Uc phi psi Vc (fst p) (fst q))
              (refl (snd p)) (fun w => fl (snd q) l * transition_map phi psi (fst p) (fst q) w l)
              ((reflected_maps Uc phi psi Vc s r) p q) (issmoothmap_reflect_coord r _ oU (snd p)) _ y hy k
              (fun a => fl (snd q) l * jac (fst p) (fst q) (refl (snd p) y) l a)
              (fun a => rpartial_scale _ _ _ _ _
                          (transition_jacobian_spec Uc phi psi Vc _ _ _ ((reflected_maps Uc phi psi Vc s r) p q y hy) l a))
              (fun a => fl (snd p) a * kronecker n k a)
              (fun a => rpartial_scale _ _ _ _ _ (rpartial_coord a y k))
              _ (transition_jacobian_spec rU rP rG rV
                   (A := (rA hs)) p q y hy l k) @ _).
    - refine (issmoothon_mult _ (transition_dom_open Uc phi psi Vc (fst p) (fst q)) _ _
                (issmoothon_const _ (transition_dom_open Uc phi psi Vc (fst p) (fst q)) _)
                (atlas_smooth (fst p) (fst q) l)).
    - refine (sum_fin_ext _ _ (fun a => (fl (snd q) l * jac (fst p) (fst q) (refl (snd p) y) l a
                                         * fl (snd p) a) * kronecker n k a) _ @ sum_kronecker n _ k).
      intro a. cring_paths.
  Qed.

  Theorem det_reflected_jacobian `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (hs : IsOrientation Uc phi psi Vc s)
      (p q : I * Bool) (y : fvec (R := R) n) (hy : rdom p q y)
    : det ((rjac hs) p q y)
      = bool_sign (snd q) * det (jac (fst p) (fst q) (refl (snd p) y)) * bool_sign (snd p).
  Proof.
    refine (_ @ det_flip_coord r (snd q) (snd p) _). apply ap.
    apply path_forall; intro l. apply path_forall; intro k.
    exact (reflected_jacobian hs p q y hy l k).
  Qed.

  (** Michor's [det d(u_α ∘ u_β⁻¹)(u_β(x)) > 0]. *)
  Theorem isorientedatlas_reflected `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (hs : IsOrientation Uc phi psi Vc s)
    : IsOrientedAtlas rU rP rG rV
        (A := (rA hs)).
  Proof.
    intros p q y hy. rewrite (det_reflected_jacobian hs p q y hy).
    pose proof (snd (snd hs) (fst p) (fst q) (refl (snd p) y) ((reflected_maps Uc phi psi Vc s r) p q y hy)) as h.
    assert (ej : s (fst q) (transition_map phi psi (fst p) (fst q) (refl (snd p) y)) = bool_sign (snd q))
      by exact (snd (snd (snd hy))).
    assert (ei : s (fst p) (refl (snd p) y) = bool_sign (snd p)) by exact (snd (fst hy)).
    rewrite ej, ei in h. exact h.
  Qed.

  (** On a new chart the given sign is that of [b]. *)
  Lemma reflected_sign `{ua : Univalence} (p : I * Bool) (y : fvec (R := R) n) (hy : rV p y)
    : s (fst p) (refl (snd p) y) = bool_sign (snd p).
  Proof. exact (snd hy). Qed.

  (** * 2. The same smooth structure *)

  Local Lemma reflected_dom_isopen `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (hs : IsOrientation Uc phi psi Vc s)
      (q : I * Bool) : is_open (rU q).
  Proof. exact (modelchart_open_dom (IsModelChart := (ischart_reflected Uc phi psi Vc s r hs) q)). Qed.

  Theorem issmoothmap_reflected_to `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (hs : IsOrientation Uc phi psi Vc s)
      : IsSmoothMap psi Vc rU rP idmap.
  Proof.
    refine (fun V oV => oV, fun i q a => _).
    pose proof (modelchart_open_image (IsModelChart := atlas_chart i) _ (reflected_dom_isopen hs q)) as oU.
    exact (issmoothon_mult _ oU _ _ (issmoothon_const _ oU (fl (snd q) a))
             (issmoothon_subset _ _ (fun y hy => (fst hy, fst (snd hy))) _ (atlas_smooth i (fst q) a))).
  Qed.

  Theorem issmoothmap_reflected_from `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (hs : IsOrientation Uc phi psi Vc s)
      : IsSmoothMap rG rV Uc phi idmap.
  Proof.
    refine (fun V oV => oV, fun p j a => _).
    pose proof (modelchart_open_image (IsModelChart := (ischart_reflected Uc phi psi Vc s r hs) p) _
                  (modelchart_open_dom (IsModelChart := atlas_chart j))) as oU.
    exact ((reflected_read_smooth Uc phi psi Vc r) p j a _ oU (fun y hy => (fst (fst hy), snd hy))).
  Qed.

End OrientationAtlas.

(** * 3. In every dimension *)

(** An orientation of an atlas gives an oriented atlas for the same smooth
    structure. *)
Theorem oriented_atlas_of_orientation `{lem : ExcludedMiddle} `{ua : Univalence}
    {M : Type} `{Open M} {n : nat}
  {I : Type} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n)
  (psi : I -> fvec (R := R) n -> M) (Vc : I -> fvec (R := R) n -> HProp)
  `{A : !IsSmoothAtlas Uc phi psi Vc} (s : I -> fvec (R := R) n -> R)
  (hs : IsOrientation Uc phi psi Vc s)
  : {J : Type & {U' : J -> M -> HProp & {f : J -> M -> fvec (R := R) n
    & {g : J -> fvec (R := R) n -> M & {V' : J -> fvec (R := R) n -> HProp
    & {A' : IsSmoothAtlas U' f g V'
    & (IsOrientedAtlas U' f g V' (A := A') * IsSmoothMap psi Vc U' f idmap
       * IsSmoothMap g V' Uc phi idmap)%type}}}}}}.
Proof.
  destruct n as [ | m].
  - refine (I; Uc; phi; psi; Vc; A; ((_, issmoothmap_idmap Uc phi psi Vc), issmoothmap_idmap Uc phi psi Vc)).
    intros i j y hy.
    assert (e : transition_jacobian Uc phi psi Vc i j y = identity_matrix 0).
    { apply path_forall; intros []. }
    rewrite e, det_identity. exact Rlt_0_1.
  - refine (_; _; _; _; _; reflected_atlas Uc phi psi Vc s fin_last hs;
            ((isorientedatlas_reflected Uc phi psi Vc s fin_last hs,
              issmoothmap_reflected_to Uc phi psi Vc s fin_last hs),
             issmoothmap_reflected_from Uc phi psi Vc s fin_last hs)).
Qed.

(** The atlas of [Rⁿ⁺¹] with the constant sign: the part of sign [1] is everything,
    the part of sign [-1] is empty, and the new atlas is oriented. *)
Example isorientedatlas_reflected_id `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat)
  : let s := fun (_ : Unit) (_ : fvec (R := R) m.+1) => (1 : R) in
    let hs := fst (@isorientation_one_iff _ (open_fvec m.+1) _ _ _ _ _ _ _ _ (issmoothatlas_id m.+1))
                (isorientedatlas_id m.+1) in
    IsOrientedAtlas _ _ _ _ (A := reflected_atlas _ _ _ _ s fin_last hs).
Proof. intros s hs. exact (isorientedatlas_reflected _ _ _ _ s fin_last hs). Qed.
