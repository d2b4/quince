(** The max norm on the product of two normed modules:
    [prod_norm nE nF p = Rmax (nE (fst p)) (nF (snd p))]. It is a norm
    over the same absolute value ([isnormedmodule_prod]). The projections
    are bounded, with constant [1], and a pair of bounded linear maps is
    bounded.

    Original; Mathlib's [Prod.norm_def], in
    Mathlib/Analysis/Normed/Group/Constructions.lean at commit 56a0058, for
    the choice of the max norm (no text adapted).

    Contents:
    1. The max norm
    2. Projections and pairing

    Layer: Functional.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Ring CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module ProductRing ProductModule.
From Quince.Functional Require Import Normed BoundedLinear.

Local Open Scope hierarchy_scope.

(** * 1. The max norm *)

Definition prod_norm `{lem : ExcludedMiddle} `{ua : Univalence}
    {E F : Type} (nE : E -> R) (nF : F -> R) (p : E * F) : R
  := Rmax (nE (fst p)) (nF (snd p)).

Example prod_norm_pair `{lem : ExcludedMiddle} `{ua : Univalence}
    {E F : Type} (nE : E -> R) (nF : F -> R) (u : E) (v : F)
  : prod_norm nE nF (u, v) = Rmax (nE u) (nF v)
  := idpath.

Section ProductNorm.

  Context {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E} `{Plus F, Zero F, Neg F, Scalar K F}
    (nE : E -> R) (nF : F -> R) `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF}.

  Global Instance isnormedmodule_prod `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsNormedModule (E * F) abs (prod_norm nE nF).
  Proof.
    snrefine (Build_IsNormedModule _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact _.
    - intros [a b]. exact (Rle_trans _ _ _ (normed_nonneg (abs := abs) a) (Rmax_l _ _)).
    - intros [a b] e.
      assert (ea : nE a = 0).
      { apply Rle_antisym; [| exact (normed_nonneg (abs := abs) a)].
        exact (Rle_rewrite_r e (Rmax_l _ _)). }
      assert (eb : nF b = 0).
      { apply Rle_antisym; [| exact (normed_nonneg (abs := abs) b)].
        exact (Rle_rewrite_r e (Rmax_r _ _)). }
      exact (path_prod' (normed_zero (abs := abs) a ea) (normed_zero (abs := abs) b eb)).
    - intros c [a b]. unfold prod_norm; cbn.
      rewrite (normed_scalar (abs := abs) (nrm := nE)), (normed_scalar (abs := abs) (nrm := nF)).
      exact (Rmax_mult_l _ _ _ (absval_nonneg c)).
    - intros [a b] [c d]. apply Rmax_lub; cbn.
      + pose proof (normed_triangle (abs := abs) (nrm := nE) a c).
        pose proof (Rmax_l (nE a) (nF b)). pose proof (Rmax_l (nE c) (nF d)).
        unfold prod_norm; cbn. linarith.
      + pose proof (normed_triangle (abs := abs) (nrm := nF) b d).
        pose proof (Rmax_r (nE a) (nF b)). pose proof (Rmax_r (nE c) (nF d)).
        unfold prod_norm; cbn. linarith.
  Qed.

  (** * 2. Projections and pairing *)

  Global Instance isboundedlinear_fst `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsBoundedLinear (K := K) (prod_norm nE nF) nE fst.
  Proof.
    refine (Build_IsBoundedLinear _ _ _ _ _ _ _ _ _ _ _ _).
    refine (tr (1; (Rlt_le_incl _ _ Rlt_0_1, fun v => _))).
    rewrite Rmult_1_l. exact (Rmax_l _ _).
  Qed.

  Global Instance isboundedlinear_snd `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsBoundedLinear (K := K) (prod_norm nE nF) nF snd.
  Proof.
    refine (Build_IsBoundedLinear _ _ _ _ _ _ _ _ _ _ _ _).
    refine (tr (1; (Rlt_le_incl _ _ Rlt_0_1, fun v => _))).
    rewrite Rmult_1_l. exact (Rmax_r _ _).
  Qed.

  Global Instance isboundedlinear_pair `{lem : ExcludedMiddle} `{ua : Univalence}
      {D : Type} `{Plus D, Zero D, Neg D, Scalar K D}
    (nD : D -> R) `{!IsNormedModule D abs nD} (A : D -> E) (B : D -> F)
    `{!IsBoundedLinear (K := K) nD nE A} `{!IsBoundedLinear (K := K) nD nF B}
    : IsBoundedLinear (K := K) nD (prod_norm nE nF) (fun v => (A v, B v)).
  Proof.
    refine (Build_IsBoundedLinear _ _ _ _ _ _ _ _ _ _ _ _).
    pose proof (bounded_const nD nE A) as a. pose proof (bounded_const nD nF B) as b.
    strip_truncations. destruct a as [c [hc ha]], b as [d [hd hb]].
    refine (tr (c + d; (_, fun v => _))); [linarith |].
    pose proof (normed_nonneg (abs := abs) (nrm := nD) v) as nv.
    pose proof (Rmult_le_pos _ _ hc nv). pose proof (Rmult_le_pos _ _ hd nv).
    pose proof (ha v). pose proof (hb v).
    assert (k : (c + d) * nD v = c * nD v + d * nD v) by cring_paths.
    rewrite k. apply Rmax_lub; cbn; linarith.
  Qed.

End ProductNorm.
