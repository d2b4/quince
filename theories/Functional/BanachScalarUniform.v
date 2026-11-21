(** A product [t ↦ c(t) u(t)] of a bounded uniformly continuous map
    [c : R -> C] and a bounded uniformly continuous map [u : R -> V] into
    a complex normed space is uniformly continuous on [[a, b]]
    ([vec_uniform_continuity_scalar]), from
    [p x − q y = (p − q) x + q (x − y)] ([scalar_minus_split]).

    Written here; the textbook estimate for a product, stated for the
    integrand [γ'(t) f(γ(t))] of a contour integral.

    Contents:
    1. Uniform continuity of a product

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
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Analysis Require Import Complex.
From Quince.Analysis Require Import ComplexModulus.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import BanachIntegral.

Local Open Scope hierarchy_scope.

Section BanachScalarUniform.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar C V} (nrm : V -> R)
    `{!IsNormedModule V Cmod nrm}.

  (** * 1. Uniform continuity of a product *)

  Lemma scalar_minus_split (p q : C) (x y : V)
    : scalar p x - scalar q y = scalar (p - q) x + scalar q (x - y).
  Proof.
    rewrite scalar_plus_l, scalar_neg_l, scalar_plus_r, scalar_neg_r.
    rewrite (sg_assoc (op := plus) (scalar p x - scalar q x)), (group_inv_op_cancel_r (op := plus)).
    reflexivity.
  Qed.

  Theorem vec_uniform_continuity_scalar (c : R -> C) (u : R -> V) (a b L M : R)
    (hL : forall t, a ≤ t -> t ≤ b -> Cmod (c t) ≤ L)
    (hM : forall t, a ≤ t -> t ≤ b -> nrm (u t) ≤ M)
    (hc : vec_uniform_continuity_ab Cmod c a b) (hu : vec_uniform_continuity_ab nrm u a b)
    : vec_uniform_continuity_ab nrm (fun t => scalar (c t) (u t)) a b.
  Proof.
    intros e he.
    set (P := Rabs L + Rabs M + 1).
    assert (hP : 0 < P) by (pose proof (Rabs_pos L); pose proof (Rabs_pos M); unfold P; linarith).
    assert (nP : P <> 0) by exact (fun z => Rlt_irrefl _ (Rlt_rewrite_r z hP)).
    assert (eP : P * (e / P) = e) by (cfield_paths; exact nP).
    assert (he' : 0 < e / P).
    { apply (Rmult_lt_reg_l _ _ _ hP). rewrite eP.
      assert (z : P * 0 = 0) by cring_paths. rewrite z. exact he. }
    pose proof (hc _ he') as h1. pose proof (hu _ he') as h2. strip_truncations.
    destruct h1 as [d1 [hd1 m1]], h2 as [d2 [hd2 m2]].
    apply tr. exists (Rmin d1 d2).
    refine (Rmin_glb_lt _ _ _ hd1 hd2, fun s t k1 k2 k3 k4 k5 => _).
    pose proof (m1 s t k1 k2 k3 k4 (Rlt_le_trans _ _ _ k5 (Rmin_l _ _))) as q1.
    pose proof (m2 s t k1 k2 k3 k4 (Rlt_le_trans _ _ _ k5 (Rmin_r _ _))) as q2.
    rewrite scalar_minus_split.
    refine (Rle_lt_trans _ _ _ (normed_triangle (abs := Cmod) _ _) _).
    rewrite !(normed_scalar (abs := Cmod)).
    pose proof (hM s k1 k2) as b1. pose proof (hL t k3 k4) as b2.
    pose proof (normed_nonneg (abs := Cmod) (u s)) as n1. pose proof (Cmod_nonneg (c t)) as n2.
    pose proof (Rmult_le_compat_l _ _ _ n1 (Rlt_le_incl _ _ q1)) as r1.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ he') b1) as r2.
    pose proof (Rmult_le_compat_l _ _ _ n2 (Rlt_le_incl _ _ q2)) as r3.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ he') b2) as r4.
    pose proof (Rle_abs L). pose proof (Rle_abs M).
    pose proof (Rmult_lt_compat_l (e / P) 0 (P - M - L) he' ltac:(unfold P; linarith)) as z2.
    assert (z : e / P * (P - M - L) = P * (e / P) - e / P * M - e / P * L) by cring_paths.
    assert (z3 : e / P * 0 = 0) by cring_paths.
    assert (z4 : Cmod (c s - c t) * nrm (u s) = nrm (u s) * Cmod (c s - c t)) by cring_paths.
    assert (z5 : nrm (u s) * (e / P) = e / P * nrm (u s)) by cring_paths.
    assert (z6 : Cmod (c t) * (e / P) = e / P * Cmod (c t)) by cring_paths.
    linarith.
  Qed.

End BanachScalarUniform.
