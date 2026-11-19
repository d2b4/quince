(** The Jacobian of a transition of a smooth atlas. The transition from chart
    [i] to chart [j] is [τᵢⱼ = φⱼ ∘ ψᵢ] on [transition_dom i j]. Its Jacobian
    [Jᵢⱼ] is the identity for [i = j] ([transition_jacobian_self]) and obeys
    the chain rule on three charts, [Jᵢₖ y = Jⱼₖ (τᵢⱼ y) · Jᵢⱼ y]
    ([transition_jacobian_compose]). So [det Jⱼᵢ (τᵢⱼ y) · det Jᵢⱼ y = 1]
    ([det_transition_inverse]): the determinant does not vanish, and it has one
    sign in the two directions ([det_transition_pos]).

    Original, over [Differential/ChartJacobian] and [LinearAlgebra/DetMult].
    Michor, *Topics in Differential Geometry* (2008), author's PDF, 10.6
    (p. 127), the cocycle [det d(u_β ∘ u_α⁻¹)].

    Contents:
    1. The transition and its Jacobian
    2. The identity and the chain rule
    3. The determinant

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets CRingTactic.
From Quince.Reals Require Import Axioms Inequalities.
From Quince.Algebra Require Import FreeModule Matrix MatrixTranspose.
From Quince.LinearAlgebra Require Import Determinant DetMult.
From Quince.Topology Require Import Space.
From Quince.Analysis Require Import OpenVec OpenSubsets PartialIncrement.
From Quince.Differential Require Import CkOn FormPartials FormSums Chart
  Atlas SmoothMap ChartJacobian.

Local Open Scope hierarchy_scope.

Section TransitionJacobian.

  (** * 1. The transition and its Jacobian *)

  Definition transition_dom
      {M : Type} {n : nat} {I : Type} (Uc : I -> M -> HProp) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) (i j : I) : fvec (R := R) n -> HProp
    := read_dom psi Vc Uc idmap i j.

  Definition transition_map
      {M : Type} {n : nat} {I : Type} (phi : I -> M -> fvec (R := R) n)
      (psi : I -> fvec (R := R) n -> M) (i j : I) (y : fvec (R := R) n) : fvec (R := R) n
    := read_map psi phi idmap i j y.

  Example transition_map_at
      {M : Type} {n : nat} {I : Type} (phi : I -> M -> fvec (R := R) n)
      (psi : I -> fvec (R := R) n -> M) (i j : I) (y : fvec (R := R) n)
    : transition_map phi psi i j y = phi j (psi i y)
    := idpath.

  (** Michor's [d(u_β ∘ u_α⁻¹)]. *)
  Definition transition_jacobian `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i j : I) (y : fvec (R := R) n) : matrix (R := R) n n
    := read_jacobian Uc phi psi Vc Uc phi psi Vc idmap (issmoothmap_idmap Uc phi psi Vc) i j y.

  Lemma transition_jacobian_spec `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i j : I) (y : fvec (R := R) n) (hy : transition_dom Uc psi Vc i j y)
    (l k : Fin n)
    : rpartial (fun z => (transition_map phi psi) i j z l) y k (transition_jacobian Uc phi psi Vc i j y l k).
  Proof.
    exact (read_jacobian_spec Uc phi psi Vc Uc phi psi Vc idmap _ i j y hy l k).
  Qed.

  Lemma transition_dom_open `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i j : I) : IsOpenVec (transition_dom Uc psi Vc i j).
  Proof. exact (read_dom_open Uc phi psi Vc Uc phi psi Vc idmap (issmoothmap_idmap Uc phi psi Vc) i j). Qed.

  Lemma transition_dom_self `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (y : fvec (R := R) n) (hy : Vc i y) : transition_dom Uc psi Vc i i y.
  Proof. exact (hy, chart_maps_from (IsChart := atlas_chart i) y hy). Qed.

  (** A point of the overlap of [i] and [j] goes into the overlap of [j] and
      any chart containing it. *)
  Lemma transition_dom_next `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i j k : I) (y : fvec (R := R) n) (hj : transition_dom Uc psi Vc i j y)
    (hk : transition_dom Uc psi Vc i k y) : transition_dom Uc psi Vc j k (transition_map phi psi i j y).
  Proof.
    refine (chart_maps_to (IsChart := atlas_chart j) _ (snd hj), _).
    refine (transport (Uc k) (chart_left (IsChart := atlas_chart j) _ (snd hj))^ (snd hk)).
  Qed.

  (** * 2. The identity and the chain rule *)

  Theorem transition_jacobian_self `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (y : fvec (R := R) n) (hy : Vc i y)
    : transition_jacobian Uc phi psi Vc i i y = identity_matrix n.
  Proof.
    apply path_forall; intro l. apply path_forall; intro k.
    refine (_ @ kronecker_symm n k l).
    refine (rpartial_unique_on (Vc i) (atlas_open_cod Uc phi psi Vc i) _ _ y hy k _ _ _
              (transition_jacobian_spec Uc phi psi Vc i i y (transition_dom_self Uc phi psi Vc i y hy) l k)
              (rpartial_coord l y k)).
    intros z hz. unfold transition_map, read_map.
    exact (ap (fun x => x l) (chart_right (IsChart := atlas_chart i) z hz)).
  Qed.

  (** [Jᵢₖ y = Jⱼₖ (τᵢⱼ y) · Jᵢⱼ y]. *)
  Theorem transition_jacobian_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i j k : I) (y : fvec (R := R) n)
    (hj : transition_dom Uc psi Vc i j y) (hk : transition_dom Uc psi Vc i k y)
    : transition_jacobian Uc phi psi Vc i k y
      = matrix_mult (transition_jacobian Uc phi psi Vc j k (transition_map phi psi i j y)) (transition_jacobian Uc phi psi Vc i j y).
  Proof.
    apply path_forall; intro l. apply path_forall; intro c.
    set (U := transition_dom Uc psi Vc i j ⊓ (transition_dom Uc psi Vc) i k).
    assert (oU : IsOpenVec U)
      by exact (isopenvec_meet _ _ (transition_dom_open Uc phi psi Vc i j) (transition_dom_open Uc phi psi Vc i k)).
    assert (hc : rpartial (fun z => (transition_map phi psi) j k (transition_map phi psi i j z) l) y c
                   (transition_jacobian Uc phi psi Vc i k y l c)).
    { refine (rpartial_eq_on U oU (fun z => (transition_map phi psi) i k z l) _ y (hj, hk) c _ _
                (transition_jacobian_spec Uc phi psi Vc i k y hk l c)).
      intros z hz. unfold transition_map, read_map. cbn.
      refine (ap (fun q => phi k q l) _).
      exact (chart_left (IsChart := atlas_chart j) _ (snd (fst hz)))^. }
    exact (rpartial_compose_value U oU (transition_dom Uc psi Vc j k) (transition_dom_open Uc phi psi Vc j k)
             (transition_map phi psi i j) (fun z => (transition_map phi psi) j k z l)
             (fun z hz => (transition_dom_next Uc phi psi Vc) i j k z (fst hz) (snd hz))
             (fun a => issmoothon_subset _ _ (fun z hz => fst hz) _ (atlas_smooth i j a))
             (atlas_smooth j k l) y (hj, hk) c
             (transition_jacobian Uc phi psi Vc j k (transition_map phi psi i j y) l)
             (fun a => (transition_jacobian_spec Uc phi psi Vc) j k _ (transition_dom_next Uc phi psi Vc i j k y hj hk) l a)
             (fun a => (transition_jacobian Uc phi psi Vc) i j y a c)
             (fun a => (transition_jacobian_spec Uc phi psi Vc) i j y hj a c) _ hc).
  Qed.

  (** * 3. The determinant *)

  Theorem det_transition_self `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (y : fvec (R := R) n) (hy : Vc i y)
    : det (transition_jacobian Uc phi psi Vc i i y) = 1.
  Proof.
    rewrite (transition_jacobian_self Uc phi psi Vc i y hy).
    exact (det_identity n).
  Qed.

  Theorem det_transition_inverse `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i j : I) (y : fvec (R := R) n) (hy : transition_dom Uc psi Vc i j y)
    : det (transition_jacobian Uc phi psi Vc j i (transition_map phi psi i j y)) * det (transition_jacobian Uc phi psi Vc i j y) = 1.
  Proof.
    rewrite <- det_mult.
    rewrite <- (transition_jacobian_compose Uc phi psi Vc i j i y hy (transition_dom_self Uc phi psi Vc i y (fst hy))).
    exact (det_transition_self Uc phi psi Vc i y (fst hy)).
  Qed.

  Corollary det_transition_nonzero `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i j : I) (y : fvec (R := R) n) (hy : transition_dom Uc psi Vc i j y)
    : det (transition_jacobian Uc phi psi Vc i j y) <> 0.
  Proof.
    intro e. pose proof (det_transition_inverse Uc phi psi Vc i j y hy) as h.
    rewrite e in h. apply R1_neq_R0. refine (h^ @ _). cring_paths.
  Qed.

  (** The two directions of a transition have one sign. *)
  Theorem det_transition_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} `{H : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i j : I) (y : fvec (R := R) n) (hy : transition_dom Uc psi Vc i j y)
    (p : 0 < det (transition_jacobian Uc phi psi Vc i j y))
    : 0 < det (transition_jacobian Uc phi psi Vc j i (transition_map phi psi i j y)).
  Proof.
    pose proof (det_transition_inverse Uc phi psi Vc i j y hy) as h.
    destruct (Rlt_trichotomy 0 (det (transition_jacobian Uc phi psi Vc j i (transition_map phi psi i j y))))
      as [[a | a] | a].
    - exact a.
    - rewrite <- a in h. destruct R1_neq_R0. refine (h^ @ _). cring_paths.
    - pose proof (Rmult_lt_compat_r _ _ _ p a) as b. rewrite h in b.
      assert (e : 0 * det (transition_jacobian Uc phi psi Vc i j y) = 0) by cring_paths.
      rewrite e in b. destruct (Rlt_asym _ _ b Rlt_0_1).
  Qed.

End TransitionJacobian.
