(** Oriented atlases and orientations. An atlas is oriented when the Jacobian of
    every transition has positive determinant ([IsOrientedAtlas], Michor's
    10.7); the atlas of [Rⁿ] is ([isorientedatlas_id]). An orientation is a
    normed section of Michor's bundle [Or(M)], whose cocycle is the sign of that
    determinant: on each chart's image a continuous sign [s i], related over an
    overlap by [s j (τ y) · det J y · s i y > 0] ([IsOrientation]). So
    [s j (τ y)] is [s i y] when the determinant is positive and [- s i y] when
    it is negative ([orientation_pos], [orientation_neg]). The constant sign [1]
    is an orientation exactly when the atlas is oriented
    ([isorientation_one_iff]), and [- s] is the opposite orientation of [s]
    ([isorientation_opp]). The reading of a top form on the standard basis
    changes by that determinant ([chart_form_top_transition]), and over an
    oriented atlas it keeps its sign ([chart_form_top_pos]).

    Original, over [Differential/TransitionJacobian], [FormChart] and
    [Tensor/AlternatingDet]. Michor, *Topics in Differential Geometry* (2008),
    author's PDF, 10.6 and 10.7 (p. 127); Sjamaar, *Manifolds and Differential
    Forms*, revised edition (2017), section 8.2 (pp. 105-106). That an
    orientation gives an oriented atlas is [Differential/OrientationAtlas].

    Contents:
    1. Oriented atlases
    2. Orientations
    3. The reading of a top form

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Order Inequalities.
From Quince.Algebra Require Import Module FreeModule MatrixRing.
From Quince.LinearAlgebra Require Import Determinant Dual.
From Quince.Topology Require Import Space.
From Quince.Analysis Require Import FrechetDerivative ContinuityVec.
From Quince.Tensor Require Import Multilinear Alternating AlternatingDet.
From Quince.Differential Require Import Forms Pullback Chart Atlas SmoothMap
  ManifoldForm FormChart TransitionJacobian.

Local Open Scope hierarchy_scope.

Section Orientation.

  Context {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp).

  Local Notation dom := (transition_dom Uc psi Vc).
  Local Notation tau := (transition_map phi psi).
  Local Notation jac := (transition_jacobian Uc phi psi Vc).

  (** * 1. Oriented atlases *)

  (** Michor's [det d(u_α ∘ u_β⁻¹)(u_β(x)) > 0] for all [x ∈ U_αβ]. *)
  Definition IsOrientedAtlas `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} : Type
    := forall i j y, dom i j y -> 0 < det (jac i j y).

  Global Instance ishprop_isorientedatlas `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} : IsHProp IsOrientedAtlas.
  Proof. unfold IsOrientedAtlas. exact _. Qed.

  (** * 2. Orientations *)

  (** A normed section of [Or(M)]: a continuous sign on each chart's image,
      changing with the sign of the transition's determinant. *)
  Definition IsOrientation `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (s : I -> fvec (R := R) n -> R) : Type
    := prod (forall i y, Vc i y -> s i y * s i y = 1)
       (prod (forall i y, Vc i y -> continuous_at_vec (fun z (_ : Fin 1) => s i z) y)
             (forall i j y, dom i j y -> 0 < s j (tau i j y) * det (jac i j y) * s i y)).

  Example isorientation_sign `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (s : I -> fvec (R := R) n -> R) (hs : IsOrientation s) (i : I)
    (y : fvec (R := R) n) (hy : Vc i y) : s i y * s i y = 1
    := fst hs i y hy.

  (** The constant sign [1] is an orientation exactly on an oriented atlas. *)
  Theorem isorientation_one_iff `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} : IsOrientedAtlas <-> IsOrientation (fun _ _ => 1).
  Proof.
    split.
    - intro h. refine ((fun _ _ _ => _), ((fun _ _ _ => _), fun i j y hy => _)).
      + cring_paths.
      + exact (continuous_at_vec_const _ _).
      + assert (e : 1 * det (jac i j y) * 1 = det (jac i j y)) by cring_paths.
        rewrite e. exact (h i j y hy).
    - intros h i j y hy. pose proof (snd (snd h) i j y hy) as p.
      assert (e : 1 * det (jac i j y) * 1 = det (jac i j y)) by cring_paths.
      rewrite e in p. exact p.
  Qed.

  (** The opposite orientation. *)
  Theorem isorientation_opp `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (s : I -> fvec (R := R) n -> R) (hs : IsOrientation s)
    : IsOrientation (fun i y => - s i y).
  Proof.
    destruct hs as [h1 [hc hp]].
    refine ((fun i y hy => _), ((fun i y hy => _), fun i j y hy => _)).
    - refine (_ @ h1 i y hy). cring_paths.
    - assert (e : (fun z (_ : Fin 1) => - s i z) = fun z (_ : Fin 1) => (-1) * s i z).
      { apply path_forall; intro z. apply path_forall; intro a. cring_paths. }
      rewrite e.
      exact (continuous_at_vec_scale (fun _ => -1) (fun z (_ : Fin 1) => s i z) y
               (continuous_at_vec_const (fun _ => -1) y) (hc i y hy)).
    - assert (e : - s j (tau i j y) * det (jac i j y) * - s i y
                  = s j (tau i j y) * det (jac i j y) * s i y) by cring_paths.
      rewrite e. exact (hp i j y hy).
  Qed.

  (** Two signs whose product has the sign of [1] are equal. *)
  Lemma sign_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (ha : a * a = 1) (hb : b * b = 1) (p : 0 < a * b) : a = b.
  Proof.
    (** [(a b - 1) (a b + 1) = 0], and [a b + 1] is positive. *)
    assert (e : (a * b - 1) * (a * b + 1) = 0).
    { transitivity ((a * a) * (b * b) - 1); [cring_paths |]. rewrite ha, hb. cring_paths. }
    assert (q : 0 < a * b + 1) by exact (Rplus_lt_0_compat _ _ p Rlt_0_1).
    assert (e1 : a * b - 1 = 0).
    { refine (_ @ ap (fun x => x * / (a * b + 1)) e @ _).
      - cfield_paths. repeat split; positivity.
      - cring_paths. }
    transitivity (a * (b * b)); [rewrite hb; cring_paths |].
    transitivity ((a * b - 1) * b + b); [cring_paths |].
    rewrite e1. cring_paths.
  Qed.

  (** Over a transition of positive determinant the sign does not change. *)
  Theorem orientation_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (s : I -> fvec (R := R) n -> R) (hs : IsOrientation s) (i j : I)
    (y : fvec (R := R) n) (hy : dom i j y) (p : 0 < det (jac i j y))
    : s j (tau i j y) = s i y.
  Proof.
    destruct hs as [h1 [_ hp]].
    pose proof (hp i j y hy) as q.
    assert (hj : Vc j (tau i j y)) by exact (fst (transition_dom_next Uc phi psi Vc i j j y hy hy)).
    refine (sign_eq _ _ (h1 j _ hj) (h1 i y (fst hy)) _).
    refine (Rmult_lt_reg_l (det (jac i j y)) 0 _ p _).
    assert (e : det (jac i j y) * 0 = 0) by cring_paths. rewrite e.
    assert (e' : det (jac i j y) * (s j (tau i j y) * s i y)
                 = s j (tau i j y) * det (jac i j y) * s i y) by cring_paths.
    rewrite e'. exact q.
  Qed.

  (** Over a transition of negative determinant the sign changes. *)
  Theorem orientation_neg `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (s : I -> fvec (R := R) n -> R) (hs : IsOrientation s) (i j : I)
    (y : fvec (R := R) n) (hy : dom i j y) (p : det (jac i j y) < 0)
    : s j (tau i j y) = - s i y.
  Proof.
    destruct hs as [h1 [_ hp]].
    pose proof (hp i j y hy) as q.
    assert (hj : Vc j (tau i j y)) by exact (fst (transition_dom_next Uc phi psi Vc i j j y hy hy)).
    refine (sign_eq _ _ (h1 j _ hj) _ _).
    - refine (_ @ h1 i y (fst hy)). cring_paths.
    - refine (Rmult_lt_reg_l (- det (jac i j y)) 0 _ (Ropp_lt_0 _ p) _).
      assert (e : - det (jac i j y) * 0 = 0) by cring_paths. rewrite e.
      assert (e' : - det (jac i j y) * (s j (tau i j y) * - s i y)
                   = s j (tau i j y) * det (jac i j y) * s i y) by cring_paths.
      rewrite e'. exact q.
  Qed.

  (** * 3. The reading of a top form *)

  (** On the standard basis, [wᵢ(y) = det Jᵢⱼ(y) · wⱼ(τ y)]. *)
  Theorem chart_form_top_transition `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (w : manifold_form psi Vc n) (hw : IsManifoldForm psi Vc w)
    (i j : I) (y : fvec (R := R) n) (hy : dom i j y)
    : chart_form Uc phi psi Vc w i y (fun a => fbasis n a)
      = det (jac i j y) * chart_form Uc phi psi Vc w j (tau i j y) (fun a => fbasis n a).
  Proof.
    rewrite (chart_form_transition Uc phi psi Vc (issmoothmap_idmap Uc phi psi Vc) w i j y hy).
    unfold pullback.
    assert (hj : Vc j (tau i j y)) by exact (fst (transition_dom_next Uc phi psi Vc i j j y hy hy)).
    destruct (isformon_chart_form Uc phi psi Vc w hw j (tau i j y) hj) as [mw aw].
    refine (alternating_det (chart_form Uc phi psi Vc w j (tau i j y)) _ @ _).
    assert (e : det (fun a => matrix_apply (jac i j y) (fbasis n a)) = det (jac i j y)).
    { refine (_ @ det_transpose (jac i j y)). apply ap.
      apply path_forall; intro a. exact (matrix_apply_fbasis (jac i j y) a). }
    rewrite e. reflexivity.
  Qed.

  (** Over an oriented atlas a positive reading stays positive. *)
  Corollary chart_form_top_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (ho : IsOrientedAtlas) (w : manifold_form psi Vc n)
    (hw : IsManifoldForm psi Vc w) (i j : I) (y : fvec (R := R) n) (hy : dom i j y)
    (p : 0 < chart_form Uc phi psi Vc w j (tau i j y) (fun a => fbasis n a))
    : 0 < chart_form Uc phi psi Vc w i y (fun a => fbasis n a).
  Proof.
    rewrite (chart_form_top_transition w hw i j y hy).
    exact (Rmult_lt_0_compat _ _ (ho i j y hy) p).
  Qed.

End Orientation.

(** The atlas of [Rⁿ] is oriented. *)
Example isorientedatlas_id `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
  : IsOrientedAtlas (M := fvec (R := R) n) (H := open_fvec n) (n := n) (I := Unit) (fun _ _ => Build_HProp Unit)
      (fun _ => idmap) (fun _ => idmap) (fun _ _ => Build_HProp Unit) (A := issmoothatlas_id n).
Proof.
  intros [] [] y hy. rewrite (det_transition_self _ _ _ _ tt y tt). exact Rlt_0_1.
Qed.
