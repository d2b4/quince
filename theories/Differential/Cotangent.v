(** Cotangent spaces. The cotangent space at [p] is the dual of the
    tangent space: the linear maps from the derivations at [p] to [R]
    ([cotangent_space]). It is a module ([isleftmodule_cotangent_space]).
    A smooth [f] has its differential [df_p(X) = X f] ([differential]),
    and [d(fg)_p = f(p) dg_p + g(p) df_p] ([differential_mult]). A chart at
    [p] makes it [Rⁿ]: [w ↦ (w(∂/∂uʲ|ₚ))ⱼ] is an equivalence
    ([cotangent_space_chart]), sending [df_p] to the partials of
    [f ∘ ψᵢ] ([cotangent_space_chart_differential]), so
    [df = Σⱼ ∂ⱼf duʲ] in the dual frame [(duʲ)].

    Original; the dual as in LinearAlgebra/Dual, over the tangent space
    instead of [Rⁿ], and the differential as in Michor, *Topics in
    Differential Geometry* (2008), author's PDF, 3.3 (p. 22), where
    [X(x)(f) = df(X(x))]. Michor's cotangent bundle is the dual of the
    tangent bundle, with [(du¹, …, duᵐ)] the frame dual to the
    [∂/∂uⁱ], in 9.1 (p. 115); he does not write the expansion of [df].

    Contents:
    1. The dual of the tangent space
    2. The differential
    3. The cotangent space in a chart

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module ModuleHom FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Topology Require Import Space FilterLimit.
From Quince.Differential Require Import Chart Atlas Tangent ChartDerivation TangentBasis.

Local Open Scope hierarchy_scope.

Section Cotangent.

  Context `{Funext} {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) (p : M).

  #[local] Existing Instances plus_tangent scalar_tangent.

  (** * 1. The dual of the tangent space *)

  Definition IsCovectorAt `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : tangent_space psi Vc p -> R) : Type
    := prod (forall X Y, w (tangent_plus psi Vc p X Y) = w X + w Y)
            (forall c X, w (tangent_scale psi Vc p c X) = c * w X).

  Definition cotangent_space `{lem : ExcludedMiddle} `{ua : Univalence}
      : Type := {w : tangent_space psi Vc p -> R & IsCovectorAt w}.

  Global Instance ishprop_iscovectorat `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : tangent_space psi Vc p -> R)
    : IsHProp (IsCovectorAt w).
  Proof. unfold IsCovectorAt. exact _. Qed.

  Lemma path_cotangent_space `{lem : ExcludedMiddle} `{ua : Univalence}
      (v w : cotangent_space) (h : forall X, v.1 X = w.1 X) : v = w.
  Proof. apply path_sigma_hprop. exact (path_forall _ _ h). Qed.

  Global Instance ismodulehom_covector `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : cotangent_space) : IsModuleHom (R := R) w.1
    := Build_IsModuleHom _ _ _ _ _ _ _ _ (fst w.2) (snd w.2).

  Definition cotangent_zero `{lem : ExcludedMiddle} `{ua : Univalence} : cotangent_space.
  Proof.
    exists (fun _ => 0). split.
    - intros X Y. cring_paths.
    - intros c X. cring_paths.
  Defined. (* computes: the Example cotangent_zero_at *)

  Definition cotangent_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      (v w : cotangent_space) : cotangent_space.
  Proof.
    exists (fun X => v.1 X + w.1 X). split.
    - intros X Y. rewrite (fst v.2), (fst w.2). cring_paths.
    - intros c X. rewrite (snd v.2), (snd w.2). cring_paths.
  Defined. (* computes: the Example cotangent_plus_at *)

  Definition cotangent_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) (w : cotangent_space) : cotangent_space.
  Proof.
    exists (fun X => c * w.1 X). split.
    - intros X Y. rewrite (fst w.2). cring_paths.
    - intros d X. rewrite (snd w.2). cring_paths.
  Defined. (* computes: the Example cotangent_scale_at *)

  Definition cotangent_neg `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : cotangent_space) : cotangent_space := cotangent_scale (- 1) w.

  Example cotangent_zero_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (X : tangent_space psi Vc p) : cotangent_zero.1 X = 0 := idpath.

  Example cotangent_plus_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (v w : cotangent_space) (X : tangent_space psi Vc p)
    : (cotangent_plus v w).1 X = v.1 X + w.1 X
    := idpath.

  Example cotangent_scale_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) (w : cotangent_space) (X : tangent_space psi Vc p)
    : (cotangent_scale c w).1 X = c * w.1 X
    := idpath.

  Example cotangent_neg_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : cotangent_space) (X : tangent_space psi Vc p)
    : (cotangent_neg w).1 X = - 1 * w.1 X
    := idpath.

  Global Instance ishset_cotangent_space `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsHSet cotangent_space.
  Proof. unfold cotangent_space. exact _. Qed.

  #[local] Instance plus_cotangent `{lem : ExcludedMiddle} `{ua : Univalence}
      : Plus cotangent_space := cotangent_plus.
  #[local] Instance zero_cotangent `{lem : ExcludedMiddle} `{ua : Univalence}
      : Zero cotangent_space := cotangent_zero.
  #[local] Instance neg_cotangent `{lem : ExcludedMiddle} `{ua : Univalence}
      : Neg cotangent_space := cotangent_neg.
  #[local] Instance scalar_cotangent `{lem : ExcludedMiddle} `{ua : Univalence}
      : Scalar R cotangent_space := cotangent_scale.

  Global Instance isleftmodule_cotangent_space `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsLeftModule R cotangent_space.
  Proof.
    snrefine (Build_IsLeftModule _ _ _ _ _ _ _ _ _
      (Build_IsAbGroup _ _ _ _ (Build_IsGroup _ _ _ _
         (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _) _) _ _ _ _).
    1: exact _.
    all: intros; apply path_cotangent_space; intro X; cbn; cring_paths.
  Qed.

  (** A covector takes a finite combination to the same combination of
      its values. *)
  Lemma covector_combination `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : cotangent_space) (m : nat) (v : Fin m -> R)
    (D : Fin m -> tangent_space psi Vc p)
    : w.1 (tangent_combination psi Vc p m v D) = sum_fin m (fun j => v j * w.1 (D j)).
  Proof.
    induction m as [| m IH].
    - assert (e : tangent_combination psi Vc p 0 v D = tangent_scale psi Vc p 0 (tangent_zero psi Vc p)).
      { apply path_tangent_space; intro f.
        change (sum_fin 0 (fun j => v j * (D j).1 f) = 0 * 0 :> R). cbn. cring_paths. }
      rewrite e, (snd w.2). change (0 * w.1 (tangent_zero psi Vc p) = 0 :> R). cring_paths.
    - assert (e : tangent_combination psi Vc p m.+1 v D
                  = tangent_plus psi Vc p
                      (tangent_combination psi Vc p m (fun j => v (inl j)) (fun j => D (inl j)))
                      (tangent_scale psi Vc p (v (inr tt)) (D (inr tt))))
        by (apply path_tangent_space; intro f; reflexivity).
      rewrite e, (fst w.2), (snd w.2), IH. reflexivity.
  Qed.

  (** * 2. The differential *)

  Definition differential `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : smooth_function psi Vc) : cotangent_space.
  Proof.
    exists (fun X => X.1 f). split.
    - intros X Y. reflexivity.
    - intros c X. reflexivity.
  Defined. (* computes: the Example differential_at *)

  Example differential_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : smooth_function psi Vc) (X : tangent_space psi Vc p)
    : (differential f).1 X = X.1 f
    := idpath.

  Lemma differential_const `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (c : R) : differential (smooth_const Uc phi psi Vc c) = cotangent_zero.
  Proof. apply path_cotangent_space; intro X. exact (derivation_const Uc phi psi Vc p X c). Qed.

  Theorem differential_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : smooth_function psi Vc)
    (hfg : IsSmoothFunction psi Vc (fun x => f.1 x * g.1 x))
    : differential ((fun x => f.1 x * g.1 x); hfg)
      = cotangent_plus (cotangent_scale (f.1 p) (differential g))
          (cotangent_scale (g.1 p) (differential f)).
  Proof. apply path_cotangent_space; intro X. exact (snd X.2 f g hfg). Qed.

End Cotangent.

Section CotangentChart.

  Context `{PropResizing} {M : Type} `{IsTopology M} `{!IsHausdorff M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp).

  (** * 3. The cotangent space in a chart *)

  (** The covector with components [a]. *)
  Definition chart_covector `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (i : I) (p : M) (u : Uc i p) (a : fvec (R := R) n)
    : cotangent_space psi Vc p.
  Proof.
    exists (fun X => dot a (tangent_space_chart Uc phi psi Vc i p u X)). split.
    - intros X Y. rewrite (tangent_space_chart_plus Uc phi psi Vc i p u X Y).
      exact (dot_plus_r _ _ _).
    - intros c X. rewrite (tangent_space_chart_scale Uc phi psi Vc i p u c X).
      exact (dot_scalar_r _ _ _).
  Defined. (* computes: the Example chart_covector_at *)

  Example chart_covector_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (i : I) (p : M) (u : Uc i p) (a : fvec (R := R) n)
    (X : tangent_space psi Vc p)
    : (chart_covector i p u a).1 X = dot a (tangent_space_chart Uc phi psi Vc i p u X)
    := idpath.

  (** A chart at [p] gives the cotangent space as [Rⁿ]: a covector's
      components are its values on the chart derivations. *)
  Definition cotangent_space_chart `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (i : I) (p : M) (u : Uc i p)
    : cotangent_space psi Vc p <~> fvec (R := R) n.
  Proof.
    srapply (equiv_adjointify
               (fun w j => w.1 (chart_derivation Uc phi psi Vc i p u j))
               (chart_covector i p u)).
    - intro a. apply path_forall; intro j.
      change (dot a (tangent_space_chart Uc phi psi Vc i p u
                       (chart_derivation Uc phi psi Vc i p u j)) = a j).
      rewrite (tangent_space_chart_derivation Uc phi psi Vc i p u j).
      exact (dot_fbasis_r a j).
    - intro w. apply path_cotangent_space; intro X.
      change (sum_fin n (fun j => w.1 (chart_derivation Uc phi psi Vc i p u j)
                                  * tangent_space_chart Uc phi psi Vc i p u X j) = w.1 X).
      refine (_ @ ap w.1 (eisretr (chart_vector Uc phi psi Vc i p u) X)).
      refine (_ @ (covector_combination psi Vc p w n (tangent_space_chart Uc phi psi Vc i p u X)
                     (chart_derivation Uc phi psi Vc i p u))^).
      apply sum_fin_ext; intro j. exact (Rmult_comm _ _).
  Defined. (* computes: the Example cotangent_space_chart_at *)

  Example cotangent_space_chart_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (p : M) (u : Uc i p) (w : cotangent_space psi Vc p)
    (j : Fin n)
    : cotangent_space_chart i p u w j = w.1 (chart_derivation Uc phi psi Vc i p u j)
    := idpath.

  (** [df = Σⱼ ∂ⱼf duʲ] in Michor's dual frame (9.1): the components of [df_p] are the partials
      of [f ∘ ψᵢ]. *)
  Example cotangent_space_chart_differential `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (i : I) (p : M) (u : Uc i p)
    (f : smooth_function psi Vc) (j : Fin n)
    : cotangent_space_chart i p u (differential psi Vc p f) j
      = chart_partial Uc phi psi Vc f i (phi i p)
          (chart_maps_to (IsChart := atlas_chart i) p u) j
    := idpath.

End CotangentChart.
