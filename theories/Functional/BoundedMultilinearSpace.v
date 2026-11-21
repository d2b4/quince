(** The bounded [k]-linear maps [L^k(E, F)] between two normed modules,
    over a commutative ring with an absolute value
    ([BoundedMultilinear k]). They form a module under the pointwise
    operations, normed by [ml_norm] ([isnormedmodule_bml]).

    Original; C.-L. Wang, *Banach Calculus*, lecture notes, National
    Taiwan University (dated 2012-04-26), 1.2, p. 3, for the statement:
    the continuous [k]-linear maps form a normed space. Each law of the
    norm is proved as BoundedLinearSpace proves it for one argument.

    Contents:
    1. The module of bounded multilinear maps
    2. The norm is a norm
    3. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Universes.HSet ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Group Ring CRingTactic
  CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Tensor Require Import Multilinear.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear BoundedMultilinear.

Local Open Scope hierarchy_scope.

(** * 1. The module of bounded multilinear maps *)

Section Space.

  Context {K : Type} `{IsCommutativeRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E} `{Plus F, Zero F, Neg F, Scalar K F}
    (nE : E -> R) (nF : F -> R) `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF}
    (k : nat).

  Record BoundedMultilinear := {
    bml_map :> (Fin k -> E) -> F ;
    bml_bounded :: IsBoundedMultilinear (K := K) nE nF bml_map }.

  Global Instance plus_bml `{lem : ExcludedMiddle} `{ua : Univalence} : Plus BoundedMultilinear
    := fun Q P => Build_BoundedMultilinear (fun vs => Q vs + P vs)
                    (isboundedmultilinear_plus abs nE nF Q P).

  Global Instance zero_bml `{ua : Univalence} : Zero BoundedMultilinear
    := Build_BoundedMultilinear (fun _ => 0) (isboundedmultilinear_zero abs nE nF).

  Global Instance neg_bml `{lem : ExcludedMiddle} `{ua : Univalence} : Neg BoundedMultilinear
    := fun Q => Build_BoundedMultilinear (fun vs => - Q vs) (isboundedmultilinear_neg abs nE nF Q).

  Global Instance scalar_bml `{ua : Univalence} : Scalar K BoundedMultilinear
    := fun c Q => Build_BoundedMultilinear (fun vs => scalar c (Q vs))
                    (isboundedmultilinear_scalar abs nE nF c Q).

  Definition bml_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : BoundedMultilinear) : R := ml_norm nE nF Q.

  Global Instance ishprop_isboundedmultilinear `{Funext} (Q : (Fin k -> E) -> F)
    : IsHProp (IsBoundedMultilinear (K := K) nE nF Q).
  Proof.
    apply hprop_allpath. intros [a b] [a' b'].
    destruct (path_ishprop a a'), (path_ishprop b b').
    reflexivity.
  Qed.

  Lemma path_bounded_multilinear `{Funext} (Q P : BoundedMultilinear)
      (h : forall vs, Q vs = P vs) : Q = P.
  Proof.
    destruct Q as [q hq], P as [p hp]. cbn in h.
    destruct (path_forall _ _ h). apply (ap (Build_BoundedMultilinear q)). exact (path_ishprop _ _).
  Qed.

  Global Instance ishset_bml `{Funext} : IsHSet BoundedMultilinear.
  Proof.
    refine (@ishset_hrel_subpaths BoundedMultilinear (fun Q P => forall vs, Q vs = P vs)
              (fun Q vs => idpath) _ path_bounded_multilinear).
  Qed.

  Global Instance isleftmodule_bml `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsLeftModule K BoundedMultilinear.
  Proof.
    snrefine (Build_IsLeftModule _ _ _ _ _ _ _ _ _ (Build_IsAbGroup _ _ _ _
      (Build_IsGroup _ _ _ _ (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _) _) _ _ _ _).
    1: exact _.
    all: intros; apply path_bounded_multilinear; intro vs; cbn.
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

  (** * 2. The norm is a norm *)

  Lemma bml_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : BoundedMultilinear) (vs : Fin k -> E) : nF (Q vs) ≤ bml_norm Q * ml_prod nE vs.
  Proof. exact (ml_norm_le abs nE nF Q vs). Qed.

  Lemma bml_norm_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : BoundedMultilinear) : 0 ≤ bml_norm Q.
  Proof. exact (ml_norm_nonneg nE nF Q). Qed.

  Lemma bml_norm_least `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : BoundedMultilinear) (c : R) (hc : 0 ≤ c)
      (h : forall vs, nF (Q vs) ≤ c * ml_prod nE vs)
    : bml_norm Q ≤ c.
  Proof. exact (ml_norm_least nE nF Q c hc h). Qed.

  Lemma bml_norm_triangle `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q P : BoundedMultilinear) : bml_norm (Q + P) ≤ bml_norm Q + bml_norm P.
  Proof.
    pose proof (bml_norm_nonneg Q). pose proof (bml_norm_nonneg P).
    apply bml_norm_least; [linarith | intro vs].
    pose proof (normed_triangle (abs := abs) (nrm := nF) (Q vs) (P vs)) as t.
    pose proof (bml_le Q vs). pose proof (bml_le P vs).
    refine (Rle_rewrite_r
              (_ : bml_norm Q * ml_prod nE vs + bml_norm P * ml_prod nE vs = _) _);
      [cring_paths |].
    cbn. linarith.
  Qed.

  (** Homogeneity: each direction is the least-bound property; the second
      divides by [abs c] where that is positive. *)
  Lemma bml_norm_scalar `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : K) (Q : BoundedMultilinear) : bml_norm (scalar c Q) = abs c * bml_norm Q.
  Proof.
    pose proof (absval_nonneg (abs := abs) c) as hk.
    apply Rle_antisym.
    - apply bml_norm_least; [exact (Rmult_le_pos _ _ hk (bml_norm_nonneg Q)) | intro vs].
      cbn. rewrite (normed_scalar (abs := abs) (nrm := nF)).
      refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ hk (bml_le Q vs))). cring_paths.
    - destruct hk as [l | e].
      + pose proof (bml_norm_nonneg (scalar c Q)) as h0.
        assert (p : 0 ≤ 1 / abs c) by exact (Rlt_le_incl _ _ (Rdiv_pos _ _ Rlt_0_1 l)).
        assert (m : bml_norm Q ≤ 1 / abs c * bml_norm (scalar c Q)).
        { apply bml_norm_least; [exact (Rmult_le_pos _ _ p h0) | intro vs].
          pose proof (bml_le (scalar c Q) vs) as h1. cbn in h1.
          rewrite (normed_scalar (abs := abs) (nrm := nF)) in h1.
          refine (Rle_rewrite_l (_ : 1 / abs c * (abs c * nF (Q vs)) = _)
                    (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ p h1))).
          - cfield_paths. repeat split; positivity.
          - cring_paths. }
        refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ l) m)).
        cfield_paths. repeat split; positivity.
      + rewrite <- e.
        refine (Rle_rewrite_l _ (bml_norm_nonneg (scalar c Q))). cring_paths.
  Qed.

  (** A map of norm [0] is [0] at every argument with a positive product of
      norms, and so everywhere by its bound [c * 0]; the bound of the
      norm gives this directly. *)
  Lemma bml_norm_zero_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : BoundedMultilinear) (e : bml_norm Q = 0) : Q = 0.
  Proof.
    apply path_bounded_multilinear. intro vs.
    apply (normed_zero (abs := abs) (nrm := nF)).
    apply Rle_antisym.
    - pose proof (bml_le Q vs) as h. rewrite e in h.
      refine (Rle_rewrite_r _ h). cring_paths.
    - exact (normed_nonneg (abs := abs) (nrm := nF) _).
  Qed.

  (** Wang's 1.2: [L^k(E, F)] is a normed space. *)
  Global Instance isnormedmodule_bml `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsNormedModule BoundedMultilinear abs bml_norm.
  Proof.
    split.
    - exact isleftmodule_bml.
    - exact bml_norm_nonneg.
    - exact bml_norm_zero_eq.
    - exact bml_norm_scalar.
    - exact bml_norm_triangle.
  Qed.

End Space.

#[global] Arguments BoundedMultilinear K {E F _ _ _ _} nE nF k.
#[global] Arguments bml_norm {K E F _ _ _ _} nE nF {k lem ua} Q.

(** * 3. Examples *)

(** The identity of [R], read on one argument. *)
Definition bml_id_R `{lem : ExcludedMiddle} `{ua : Univalence}
    : BoundedMultilinear R Rabs Rabs 1
  := Build_BoundedMultilinear Rabs Rabs 1 (fun vs => vs (inr tt))
       (isboundedmultilinear_fin_one Rabs Rabs idmap).

Example bml_plus_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (vs : Fin 1 -> R) : (bml_id_R + bml_id_R) vs = vs (inr tt) + vs (inr tt) := idpath.

Example bml_scalar_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : R) (vs : Fin 1 -> R) : scalar c bml_id_R vs = c * vs (inr tt) := idpath.

(** Its norm is at most [1]. *)
Example bml_norm_id_R `{lem : ExcludedMiddle} `{ua : Univalence}
    : bml_norm Rabs Rabs bml_id_R ≤ 1 := ml_norm_id_R.
