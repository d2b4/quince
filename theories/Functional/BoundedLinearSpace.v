(** The bounded linear maps [L(E, F)] between two normed modules, over a
    commutative ring with an absolute value ([BoundedLinear]). They form a
    module under the pointwise operations, normed by the operator norm
    ([isnormedmodule_bl]). Completeness is in BoundedLinearComplete.

    Original; Axler, *Measure, Integration & Real Analysis*, Springer
    GTM 282 (2020), author's PDF dated 12 June 2026, 6.46 (p. 168), for
    the statement.

    Contents:
    1. The module of bounded linear maps
    2. The operator norm is a norm
    3. Examples

    Layer: Functional.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Universes.HSet.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.LinearAlgebra Require Import LinearMap.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear OperatorNorm.

Local Open Scope hierarchy_scope.

(** * 1. The module of bounded linear maps *)

Section Space.

  Context {K : Type} `{IsCommutativeRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E} `{Plus F, Zero F, Neg F, Scalar K F}
    (nE : E -> R) (nF : F -> R) `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF}.

  Record BoundedLinear := {
    bl_map :> E -> F ;
    bl_bounded :: IsBoundedLinear (K := K) nE nF bl_map }.

  Global Instance plus_bl `{lem : ExcludedMiddle} `{ua : Univalence} : Plus BoundedLinear
    := fun A B => Build_BoundedLinear (fun v => A v + B v) (isboundedlinear_plus abs nE nF A B).

  Global Instance zero_bl `{ua : Univalence} : Zero BoundedLinear
    := Build_BoundedLinear (fun _ => 0) (isboundedlinear_zero abs nE nF).

  Global Instance neg_bl `{lem : ExcludedMiddle} `{ua : Univalence} : Neg BoundedLinear
    := fun A => Build_BoundedLinear (fun v => - A v) (isboundedlinear_neg abs nE nF A).

  Global Instance scalar_bl `{ua : Univalence} : Scalar K BoundedLinear
    := fun k A => Build_BoundedLinear (fun v => scalar k (A v)) (isboundedlinear_scalar abs nE nF k A).

  Definition bl_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : BoundedLinear) : R := op_norm nE nF A.

  Context `{Funext}.

  Global Instance ishprop_isboundedlinear (A : E -> F) : IsHProp (IsBoundedLinear (K := K) nE nF A).
  Proof.
    apply hprop_allpath. intros [a b] [a' b'].
    destruct (path_ishprop a a'), (path_ishprop b b').
    reflexivity.
  Qed.

  Lemma path_bounded_linear (A B : BoundedLinear) (h : forall v : E, A v = B v) : A = B.
  Proof.
    destruct A as [a ha], B as [b hb]. cbn in h.
    destruct (path_forall _ _ h). apply (ap (Build_BoundedLinear a)). exact (path_ishprop _ _).
  Qed.

  Global Instance ishset_bl : IsHSet BoundedLinear.
  Proof.
    refine (@ishset_hrel_subpaths BoundedLinear (fun A B => forall v, A v = B v)
              (fun A v => idpath) _ path_bounded_linear).
  Qed.

  Global Instance isleftmodule_bl `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsLeftModule K BoundedLinear.
  Proof.
    snrefine (Build_IsLeftModule _ _ _ _ _ _ _ _ _ (Build_IsAbGroup _ _ _ _
      (Build_IsGroup _ _ _ _ (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _) _) _ _ _ _).
    1: exact _.
    all: intros; apply path_bounded_linear; intro v; cbn.
    - exact (sg_assoc (op := plus) _ _ _).
    - exact (monoid_unit_l (op := plus) _).
    - exact (monoid_unit_r (op := plus) _).
    - exact (group_inv_l (op := plus) _).
    - exact (group_inv_r (op := plus) _).
    - exact (abgroup_comm (op := plus) _ _).
    - exact (scalar_plus_l _ _ _).
    - exact (scalar_plus_r _ _ _).
    - exact (scalar_mult _ _ _).
    - exact (scalar_one _).
  Qed.

  (** * 2. The operator norm is a norm *)

  Lemma bl_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : BoundedLinear) (v : E) : nF (A v) ≤ bl_norm A * nE v.
  Proof. exact (op_norm_le abs nE nF A v). Qed.

  Lemma bl_norm_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : BoundedLinear) : 0 ≤ bl_norm A.
  Proof. exact (op_norm_nonneg nE nF A). Qed.

  Lemma bl_norm_least `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : BoundedLinear) (c : R) (hc : 0 ≤ c) (h : forall v : E, nF (A v) ≤ c * nE v)
    : bl_norm A ≤ c.
  Proof. exact (op_norm_least nE nF A c hc h). Qed.

  (** Axler's 6.46: the triangle inequality. *)
  Lemma bl_norm_triangle `{lem : ExcludedMiddle} `{ua : Univalence}
      (A B : BoundedLinear) : bl_norm (A + B) ≤ bl_norm A + bl_norm B.
  Proof.
    pose proof (bl_norm_nonneg A). pose proof (bl_norm_nonneg B).
    apply bl_norm_least; [linarith | intro v].
    pose proof (normed_triangle (abs := abs) (nrm := nF) (A v) (B v)) as t.
    pose proof (bl_le A v). pose proof (bl_le B v).
    refine (Rle_rewrite_r (_ : bl_norm A * nE v + bl_norm B * nE v = _) _); [cring_paths |].
    cbn. linarith.
  Qed.

  (** Axler's 6.46: homogeneity. Each direction is the least-bound
      property; the second divides by [abs k] where that is positive. *)
  Lemma bl_norm_scalar `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : K) (A : BoundedLinear) : bl_norm (scalar k A) = abs k * bl_norm A.
  Proof.
    pose proof (absval_nonneg (abs := abs) k) as hk.
    apply Rle_antisym.
    - apply bl_norm_least; [exact (Rmult_le_pos _ _ hk (bl_norm_nonneg A)) | intro v].
      cbn. rewrite (normed_scalar (abs := abs) (nrm := nF)).
      refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ hk (bl_le A v))). cring_paths.
    - destruct hk as [l | e].
      + pose proof (bl_norm_nonneg (scalar k A)) as h0.
        assert (p : 0 ≤ 1 / abs k) by exact (Rlt_le_incl _ _ (Rdiv_pos _ _ Rlt_0_1 l)).
        assert (m : bl_norm A ≤ 1 / abs k * bl_norm (scalar k A)).
        { apply bl_norm_least; [exact (Rmult_le_pos _ _ p h0) | intro v].
          pose proof (bl_le (scalar k A) v) as h1. cbn in h1.
          rewrite (normed_scalar (abs := abs) (nrm := nF)) in h1.
          refine (Rle_rewrite_l (_ : 1 / abs k * (abs k * nF (A v)) = _)
                    (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ p h1))).
          - cfield_paths. repeat split; positivity.
          - cring_paths. }
        refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ l) m)).
        cfield_paths. repeat split; positivity.
      + rewrite <- e.
        refine (Rle_rewrite_l _ (bl_norm_nonneg (scalar k A))). cring_paths.
  Qed.

  Lemma bl_norm_zero_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : BoundedLinear) (e : bl_norm A = 0) : A = 0.
  Proof.
    apply path_bounded_linear. intro v.
    apply (normed_zero (abs := abs) (nrm := nF)).
    apply Rle_antisym.
    - pose proof (bl_le A v) as h. rewrite e in h.
      refine (Rle_rewrite_r _ h). cring_paths.
    - exact (normed_nonneg (abs := abs) (nrm := nF) _).
  Qed.

  Global Instance isnormedmodule_bl `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsNormedModule BoundedLinear abs bl_norm.
  Proof.
    split.
    - exact isleftmodule_bl.
    - exact bl_norm_nonneg.
    - exact bl_norm_zero_eq.
    - exact bl_norm_scalar.
    - exact bl_norm_triangle.
  Qed.

End Space.

#[global] Arguments BoundedLinear K {E F _ _ _ _} nE nF.
#[global] Arguments bl_norm {K E F _ _ _ _} nE nF {lem ua} A.

(** * 3. Examples *)

Definition bl_id_R `{lem : ExcludedMiddle} `{ua : Univalence}
    : BoundedLinear R Rabs Rabs := Build_BoundedLinear Rabs Rabs idmap _.

Example bl_plus_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : (bl_id_R + bl_id_R) x = x + x := idpath.

Example bl_scalar_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (k x : R) : scalar k bl_id_R x = k * x := idpath.

(** The identity of [R] has norm [1] as an element of [L(R, R)]. *)
Example bl_norm_id_R `{lem : ExcludedMiddle} `{ua : Univalence}
    : bl_norm Rabs Rabs bl_id_R = 1 := op_norm_idmap_R.
