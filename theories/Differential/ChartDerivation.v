(** The partial derivatives in a chart as tangent vectors. A smooth map
    on an open set of [Rⁿ] has, at each of its points and in each
    direction, a partial derivative, and only one, so its value needs
    no choice ([rpartial_value], [chart_partial]). For a chart [i] of
    a smooth atlas at [p], the [j]-th partial of [f ∘ ψᵢ] at [φᵢ(p)] is a
    derivation at [p] ([chart_derivation]), Michor's [∂/∂uʲ|ₚ]: linear
    by the sum and scalar rules, and Leibniz's rule holds at [p] since
    [ψᵢ(φᵢ(p)) = p]. Examples: a family of partials given outright gives
    its own value; on [Rⁿ] with its identity chart, the chart derivation
    [j] of the coordinate [k] is [δₖⱼ].

    Original, following Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), author's PDF, 1.8 (p. 7):
    [∂/∂uⁱ|ₓ(f) = ∂(f ∘ u⁻¹)/∂xⁱ (u(x))].

    Contents:
    1. The partial of a smooth map, without choice
    2. Chart derivations
    3. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space.
From Quince.Analysis Require Import Derivatives PartialIncrement OpenVec.
From Quince.Tensor Require Import IteratedPartialsOpen.
From Quince.Differential Require Import CkOn CkOnCompose FormSums Chart Atlas Tangent.

Local Open Scope hierarchy_scope.

(** * 1. The partial of a smooth map, without choice *)

Global Instance ishprop_rpartial_value `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n : nat} (g : fvec (R := R) n -> R)
  (y : fvec (R := R) n) (j : Fin n) : IsHProp {l : R & rpartial g y j l}.
Proof.
  apply hprop_allpath. intros [l hl] [l' hl']. apply path_sigma_hprop.
  exact (uniqueness_limite _ _ _ _ hl hl').
Qed.

(** A smooth map on an open [V] has its partials at the points of [V]. *)
Definition rpartial_value `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n : nat} (V : fvec (R := R) n -> HProp) (oV : IsOpenVec V)
  (g : fvec (R := R) n -> R) (hg : IsSmoothOn V g) (y : fvec (R := R) n) (v : V y) (j : Fin n)
  : {l : R & rpartial g y j l}.
Proof.
  strip_truncations. destruct hg as [P hP]. destruct (fst (hP 1%nat)) as [h0 hs].
  exists (P (cons j nil) y).
  exact (rpartial_eq_on V oV (P nil) g y v j _ h0 (hs nil (leq_refl 1) y v j)).
Defined. (* computes: the Example rpartial_value_tr *)

(** A family given outright gives its own first partial. *)
Example rpartial_value_tr `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n : nat} (V : fvec (R := R) n -> HProp) (oV : IsOpenVec V)
  (g : fvec (R := R) n -> R) (P : list (Fin n) -> fvec (R := R) n -> R)
  (hP : forall K, prod (IsIteratedPartialsOn V K g P) (PartialsContinuousOn V K P))
  (y : fvec (R := R) n) (v : V y) (j : Fin n)
  : (rpartial_value V oV g (tr (P; hP)) y v j).1 = P (cons j nil) y
  := idpath.

Section ChartDerivation.

  (** The [j]-th partial of [f ∘ ψᵢ] at a point [y] of [Vcᵢ]. *)
  Definition chart_partial `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M : Type} `{H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f : smooth_function psi Vc) (i : I) (y : fvec (R := R) n)
    (v : Vc i y) (j : Fin n) : R
    := (rpartial_value (Vc i) (atlas_open_cod Uc phi psi Vc i) _ (f.2 i) y v j).1.

  Lemma chart_partial_spec `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M : Type} `{H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f : smooth_function psi Vc) (i : I) (y : fvec (R := R) n)
    (v : Vc i y) (j : Fin n) : rpartial (fun z => f.1 (psi i z)) y j (chart_partial Uc phi psi Vc f i y v j).
  Proof. exact (rpartial_value (Vc i) (atlas_open_cod Uc phi psi Vc i) _ (f.2 i) y v j).2. Qed.

  Lemma chart_partial_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M : Type} `{H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f : smooth_function psi Vc) (i : I) (y : fvec (R := R) n)
    (v : Vc i y) (j : Fin n) (l : R) (hl : rpartial (fun z => f.1 (psi i z)) y j l)
    : chart_partial Uc phi psi Vc f i y v j = l.
  Proof. exact (uniqueness_limite _ _ _ _ (chart_partial_spec Uc phi psi Vc f i y v j) hl). Qed.

  (** * 2. Chart derivations *)

  (** Michor's [∂/∂uʲ|ₚ]. *)
  Definition chart_derivation `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M : Type} `{H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (p : M) (u : Uc i p) (j : Fin n)
    : tangent_space psi Vc p.
  Proof.
    pose proof (chart_maps_to (IsChart := atlas_chart i) p u) as v.
    exists (fun f => (chart_partial Uc phi psi Vc) f i (phi i p) v j). split.
    - intros f g a b hfg. apply (chart_partial_eq Uc phi psi Vc).
      exact (derivable_pt_lim_plus _ _ _ _ _
               (derivable_pt_lim_scal a _ _ _ (chart_partial_spec Uc phi psi Vc f i (phi i p) v j))
               (derivable_pt_lim_scal b _ _ _ (chart_partial_spec Uc phi psi Vc g i (phi i p) v j))).
    - intros f g hfg. apply (chart_partial_eq Uc phi psi Vc).
      pose proof (rpartial_mult _ _ _ j _ _ (chart_partial_spec Uc phi psi Vc f i (phi i p) v j)
                    (chart_partial_spec Uc phi psi Vc g i (phi i p) v j)) as h.
      cbn beta in h. rewrite (chart_left (IsChart := atlas_chart i) p u) in h.
      refine (transport (rpartial _ _ j) _ h). cring_paths.
  Defined. (* computes: the Example chart_derivation_at *)

  Example chart_derivation_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M : Type} `{H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (p : M) (u : Uc i p) (j : Fin n)
    (f : smooth_function psi Vc)
    : (chart_derivation Uc phi psi Vc i p u j).1 f
      = (chart_partial Uc phi psi Vc) f i (phi i p) (chart_maps_to (IsChart := atlas_chart i) p u) j
    := idpath.

End ChartDerivation.

(** * 3. Examples *)

(** On [Rⁿ] with its identity chart, [∂/∂xʲ] of the coordinate [xᵏ] is
    [δₖⱼ]. *)
Example chart_derivation_coord `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (n : nat) (y : fvec (R := R) n)
  (j k : Fin n)
  : (chart_derivation (A := issmoothatlas_id n) (fun _ _ => Build_HProp Unit)
       (fun _ => idmap) (fun _ => idmap) (fun _ _ => Build_HProp Unit)
       tt y tt j).1 ((fun z => z k); issmoothfunction_coord n k)
    = fbasis n k j.
Proof. apply chart_partial_eq. exact (rpartial_coord k y j). Qed.
