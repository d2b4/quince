(** A top eigenpair of a compact self-adjoint map, and compactness of
    its deflation. [deflate S e c] is compact when [S] is and [(e, c)] is
    a top eigenpair ([compact_deflate]): for [c ≠ 0] it is [S] composed
    with the bounded map [f ↦ f − ⟨f, e⟩ e], and for [c = 0] it is [S].
    So deflating a linear compact self-adjoint map gives another
    ([isspectralstage_deflate]). Every linear compact self-adjoint map
    has a top eigenpair ([top_eigen_exists]): Axler's eigenvalue [±‖S‖]
    with a unit eigenvector, or [(0, 0)] when that eigenvalue is [0] or
    the space is [0].

    Written here, from Axler, *Measure, Integration & Real Analysis*
    (2020), 10.99, p. 326 ([CompactEigen.compact_selfadjoint_eigen]),
    restated with the bound [‖S f‖ ≤ |c| ‖f‖] in place of [|c| = ‖S‖].
    Excluded middle decides [c = 0] and whether the space has a nonzero
    vector.

    Contents:
    1. Compactness of the deflation
    2. Existence of a top eigenpair

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import DependentChoice.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import BoundedLinear.
From Quince.Functional Require Import OperatorNorm.
From Quince.Functional Require Import CompactOperator.
From Quince.Functional Require Import CompactBounded.
From Quince.Functional Require Import CompactEigen.
From Quince.Functional Require Import SpectralDeflation.

Local Open Scope hierarchy_scope.

Section TopEigen.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Local Notation nrm := (inner_norm ip).

  (** * 1. Compactness of the deflation *)

  (** For a unit [e], [f ↦ f − ⟨f, e⟩ e] is bounded linear. *)
  Lemma isboundedlinear_remove (e : V) (he : nrm e = 1)
    : IsBoundedLinear (K := R) nrm nrm (deflate ip idmap e 1).
  Proof.
    pose proof (inner_module (ip := ip)).
    srapply Build_IsBoundedLinear; [exact (ismodulehom_deflate ip idmap e 1) |].
    refine (tr (1; (Rle_0_1, fun f => _))).
    refine (Rle_rewrite_r _ (deflate_bound ip idmap e 1 (istopeigen_idmap ip e he) f)).
    apply (ap (fun r => r * nrm f)). exact (Rabs_right _ Rle_0_1).
  Qed.

  Lemma compact_deflate (S : V -> V) `{!IsModuleHom (R := R) S}
      (cS : IsCompactOperator nrm nrm S) (e : V) (c : R) (t : IsTopEigen ip S e c)
    : IsCompactOperator nrm nrm (deflate ip S e c).
  Proof.
    destruct (LEM (c = 0) _) as [z | nz].
    - refine (transport (IsCompactOperator nrm nrm) (path_forall _ _ _) cS).
      intro f. rewrite z. exact (deflate_zero_coeff ip S e f)^.
    - pose proof (isboundedlinear_remove e (snd (fst (fst t)) nz)).
      refine (transport (IsCompactOperator nrm nrm) (path_forall _ _ _)
                (iscompact_compose_r nrm nrm nrm S (deflate ip idmap e 1) cS)).
      intro f. refine (_ @ (deflate_compose ip S e c (fst (fst (fst t))) f)^).
      apply ap. unfold deflate. apply ap. apply ap. apply (ap (fun r => scalar r e)).
      cring_paths.
  Qed.

  Lemma isspectralstage_deflate (S : V -> V) (st : IsSpectralStage ip S) (e : V) (c : R)
      (t : IsTopEigen ip S e c)
    : IsSpectralStage ip (deflate ip S e c).
  Proof.
    destruct st as [[mS cS] sS].
    exact ((ismodulehom_deflate ip S e c, compact_deflate S cS e c t),
            selfadjoint_deflate ip S sS e c).
  Qed.

  (** * 2. Existence of a top eigenpair *)

  (** A map that is zero has the top eigenpair [(0, 0)]. *)
  Lemma istopeigen_zero (S : V -> V) `{!IsModuleHom (R := R) S} (hS : forall f, S f = 0)
    : IsTopEigen ip S 0 0.
  Proof.
    pose proof (inner_module (ip := ip)).
    refine (((hS 0 @ (scalar_zero_r 0)^, fun n => _), fun _ => idpath), fun f => _).
    - elim (n idpath).
    - rewrite (hS f), (inner_norm_zero ip), Rabs_R0. refine (Rle_rewrite_r _ (Rle_refl 0)).
      cring_paths.
  Qed.

  (** Axler's 10.99 as a top eigenpair: [|c| = ‖S‖], with [(0, 0)] when
      [S = 0] or the space is [0]. *)
  Theorem top_eigen_exists `{HasDependentChoice (nat * V)} (S : V -> V)
      (st : IsSpectralStage ip S)
    : merely {e : V & {c : R & IsTopEigen ip S e c}}.
  Proof.
    destruct st as [[mS cS] sS]. pose proof (isnormed_inner ip).
    pose proof (isboundedlinear_compact Rabs nrm nrm S cS) as bS.
    destruct (LEM (merely {v : V & v <> 0}) _) as [hV | nV].
    - refine (Trunc_functor (-1) _ (compact_selfadjoint_eigen ip S sS cS hV)).
      intros [e [lam [[he hSe] hlam]]].
      assert (ha : Rabs lam = op_norm nrm nrm S).
      { pose proof (op_norm_nonneg nrm nrm S) as h0.
        destruct hlam as [p | p]; rewrite p; [| rewrite Rabs_Ropp]; exact (Rabs_right _ h0). }
      assert (hb : forall f, nrm (S f) ≤ Rabs lam * nrm f).
      { intro f. rewrite ha. exact (op_norm_le Rabs nrm nrm S f). }
      destruct (LEM (lam = 0) _) as [z | nz].
      + refine (0; (0; istopeigen_zero S (fun f => _))).
        apply (inner_norm_zero_eq ip). apply Rle_antisym; [| exact (inner_norm_nonneg ip _)].
        refine (Rle_rewrite_r _ (hb f)). rewrite z, Rabs_R0. cring_paths.
      + exact (e; (lam; (((hSe, fun _ => he), fun z => Empty_rec (nz z)), hb))).
    - refine (tr (0; (0; istopeigen_zero S (fun f => _)))).
      destruct (LEM (f = 0) _) as [z | nzf].
      + rewrite z. exact (modulehom_zero (R := R) S).
      + elim (nV (tr (f; nzf))).
  Qed.

End TopEigen.
