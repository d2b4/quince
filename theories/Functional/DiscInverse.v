(** The inverse [G w = (1 − w a)⁻¹] of an element of a complex Banach
    algebra, as a function of [w ∈ C], and the derivative of a bounded
    functional of it. [disc_inverse] is [G], defined by excluded middle
    where [1 − w a] is invertible, since the inverse is unique
    ([Resolvent.ishprop_balg_invertible]), and [0] elsewhere. Where both
    are invertible, [G w − G v = (w − v) G w (a G v)]
    ([disc_inverse_identity]). Near an invertible [v], with
    [2 |w − v| ‖a‖ ‖G v‖ ≤ 1], [1 − w a] is invertible and
    [‖G w‖ ≤ 2 ‖G v‖] ([disc_inverse_near]). For a bounded functional
    [φ], [φ ∘ G] then has complex derivative [φ (G v (a G v))] at every
    such [v] ([disc_inverse_deriv]).

    Original. This is the map [w ↦ (1 − w a)⁻¹ = −w⁻¹ (a − w⁻¹ 1)⁻¹]
    that Shapiro, MAT520 Lecture Notes (Princeton, typeset 2025-12-10),
    studies through the resolvent in the proofs of Theorem 6.23 and
    Lemma 6.25 (pp. 51–54); the variable [w = 1/z] makes the
    neighbourhood of infinity a disc about [0]. The identity and the
    derivative follow Resolvent and SpectrumNonempty, for [1 − w a] in
    place of [a − z 1].

    Contents:
    1. The inverse of [1 − w a]
    2. The identity and a local bound
    3. The derivative of a functional of it
    4. Examples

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
From Quince.Hierarchy Require Import DecField.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Positivity.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Algebra Require Import AlgebraOver.
From Quince.Analysis Require Import Complex.
From Quince.Analysis Require Import ComplexModulus.
From Quince.Complex Require Import CDerivative.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import BanachAlgebra.
From Quince.Functional Require Import Resolvent.

Local Open Scope hierarchy_scope.

Section DiscInverse.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar C A} (nrm : A -> R)
    `{!IsBanachAlgebra A Cmod nrm}.

  Context (a : A).

  (** * 1. The inverse of [1 − w a] *)

  Definition disc_inverse (w : C) : A
    := match LEM (balg_invertible (1 - scalar w a)) (ishprop_balg_invertible nrm _) with
       | inl i => i.1
       | inr _ => 0
       end.

  Local Notation G := disc_inverse.

  Lemma disc_inverse_spec (w : C) (hw : balg_invertible (1 - scalar w a))
    : prod ((1 - scalar w a) * G w = 1) (G w * (1 - scalar w a) = 1).
  Proof.
    unfold disc_inverse. destruct (LEM _ _) as [i | n]; [exact i.2 | destruct (n hw)].
  Qed.

  (** * 2. The identity and a local bound *)

  (** [(1 − v a) − (1 − w a) = (w − v) a]. *)
  Lemma one_minus_diff (v w : C) : (1 - scalar v a) - (1 - scalar w a) = scalar (w - v) a.
  Proof.
    rewrite (balg_plus_minus_plus Cmod nrm), ring_neg_neg, (abgroup_comm (op := plus)),
      <- (scalar_neg_l v a), <- scalar_plus_l.
    reflexivity.
  Qed.

  Theorem disc_inverse_identity (v w : C) (hv : balg_invertible (1 - scalar v a))
    (hw : balg_invertible (1 - scalar w a))
    : G w - G v = scalar (w - v) (G w * (a * G v)).
  Proof.
    transitivity (G w * ((1 - scalar v a) * G v) - (G w * (1 - scalar w a)) * G v).
    { rewrite (fst (disc_inverse_spec v hv)), (snd (disc_inverse_spec w hw)),
        (monoid_unit_r (op := mult)), (monoid_unit_l (op := mult)).
      reflexivity. }
    rewrite (sg_assoc (op := mult)), <- (balg_mult_minus_r Cmod nrm),
      <- (balg_mult_minus_l Cmod nrm), one_minus_diff.
    rewrite (algebra_scalar_mult_r (R := C)), (algebra_scalar_mult_l (R := C)),
      (sg_assoc (op := mult)).
    reflexivity.
  Qed.

  (** Near [v], [1 − w a] is invertible and [‖G w‖ ≤ 2 ‖G v‖]. *)
  Lemma disc_inverse_near (v w : C) (hv : balg_invertible (1 - scalar v a))
    (h : 2 * (Cmod (w - v) * (nrm a * nrm (G v))) ≤ 1)
    : prod (balg_invertible (1 - scalar w a)) (nrm (G w) ≤ 2 * nrm (G v)).
  Proof.
    pose proof (normed_nonneg (abs := Cmod) (G v)) as g0.
    pose proof (normed_nonneg (abs := Cmod) a) as a0.
    pose proof (Cmod_nonneg (w - v)) as c0.
    assert (hw : balg_invertible (1 - scalar w a)).
    { refine (balg_invertible_open Cmod nrm _ (G v) _ (fst (disc_inverse_spec v hv))
                (snd (disc_inverse_spec v hv)) _).
      rewrite one_minus_diff, (normed_scalar (abs := Cmod)).
      assert (e : v - w = - (w - v)) by cring_paths. rewrite e, Cmod_neg.
      assert (e2 : nrm (G v) * (Cmod (w - v) * nrm a) = Cmod (w - v) * (nrm a * nrm (G v)))
        by cring_paths.
      rewrite e2. pose proof Rlt_0_1. linarith. }
    refine (hw, _).
    pose proof (normed_triangle (abs := Cmod) (G w - G v) (G v)) as t.
    rewrite (balg_minus_plus nrm) in t.
    rewrite (disc_inverse_identity v w hv hw), (normed_scalar (abs := Cmod)) in t.
    pose proof (balg_submult Cmod nrm (G w) (a * G v)) as s1.
    pose proof (balg_submult Cmod nrm a (G v)) as s2.
    pose proof (normed_nonneg (abs := Cmod) (G w)) as w0.
    pose proof (Rmult_le_compat_l _ _ _ w0 s2) as s3.
    pose proof (Rmult_le_compat_l _ _ _ c0 (Rle_trans _ _ _ s1 s3)) as s4.
    pose proof (Rmult_le_compat_l _ _ _ w0 h) as m.
    assert (e1 : Cmod (w - v) * (nrm (G w) * (nrm a * nrm (G v)))
                 = nrm (G w) * (Cmod (w - v) * (nrm a * nrm (G v)))) by cring_paths.
    assert (e2 : nrm (G w) * (2 * (Cmod (w - v) * (nrm a * nrm (G v))))
                 = 2 * (nrm (G w) * (Cmod (w - v) * (nrm a * nrm (G v))))) by cring_paths.
    assert (e3 : nrm (G w) * 1 = nrm (G w)) by cring_paths.
    rewrite e1 in s4. rewrite e2, e3 in m. linarith.
  Qed.

  (** * 3. The derivative of a functional of it *)

  Section Functional.

    Context (phi : A -> C) `{!IsModuleHom (R := C) phi}
      (hphi : forall x, Cmod (phi x) ≤ nrm x).

    Lemma disc_inverse_quotient (v h : C) (hh : h <> 0) (hv : balg_invertible (1 - scalar v a))
      (hw : balg_invertible (1 - scalar (v + h) a))
      : (phi (G (v + h)) - phi (G v)) / h = phi (G (v + h) * (a * G v)).
    Proof.
      rewrite <- (modulehom_minus phi), (disc_inverse_identity v (v + h) hv hw),
        (modulehom_scalar phi).
      assert (e : v + h - v = h) by cring_paths. rewrite e.
      change (scalar h ?x) with (h * x). cfield_paths. exact hh.
    Qed.

    (** [(φ ∘ G)' = φ (G (a G))] at each [v] with [1 − v a] invertible. *)
    Theorem disc_inverse_deriv (v : C) (hv : balg_invertible (1 - scalar v a))
      : C_derivable_pt_lim (fun w => phi (G w)) v (phi (G v * (a * G v))).
    Proof.
      intros eps he.
      set (r := nrm (G v)).
      pose proof (normed_nonneg (abs := Cmod) (G v)) as r0. fold r in r0.
      pose proof (normed_nonneg (abs := Cmod) a) as a0.
      set (s := nrm a * r).
      assert (s0 : 0 ≤ s) by (unfold s; positivity).
      set (K := 2 * r * s * s).
      assert (K0 : 0 ≤ K) by (unfold K; positivity).
      assert (p1 : 0 < 2 * s + 2) by linarith.
      assert (p2 : 0 < K + 1) by linarith.
      set (d := Rmin (/ (2 * s + 2)) (eps / (K + 1))).
      assert (d0 : 0 < d) by (apply Rmin_pos; [exact (Rinv_pos _ p1) | positivity]).
      apply tr. exists d. split; [exact d0 |]. intros h hh hd.
      assert (eh : h - 0 = h) by cring_paths. rewrite eh in hd.
      pose proof (Rlt_le_trans _ _ _ hd (Rmin_l _ _)) as d1.
      pose proof (Rlt_le_trans _ _ _ hd (Rmin_r _ _)) as d2.
      pose proof (Cmod_nonneg h) as h0.
      pose proof (Rmult_lt_compat_r _ _ _ p1 d1) as m1.
      assert (i1 : / (2 * s + 2) * (2 * s + 2) = 1).
      { apply decfield_inv_l. intros e'. rewrite e' in p1. linarith. }
      rewrite i1 in m1.
      assert (ez : v + h - v = h) by cring_paths.
      assert (near : 2 * (Cmod (v + h - v) * (nrm a * nrm (G v))) ≤ 1).
      { rewrite ez. fold r s.
        assert (q : Cmod h * (2 * s + 2) = 2 * (Cmod h * s) + 2 * Cmod h) by cring_paths.
        linarith. }
      destruct (disc_inverse_near v (v + h) hv near) as [hw nb]. fold r in nb.
      rewrite (disc_inverse_quotient v h hh hv hw).
      rewrite <- (modulehom_minus phi), <- (balg_mult_minus_r Cmod nrm),
        (disc_inverse_identity v (v + h) hv hw).
      refine (Rle_lt_trans _ _ _ (hphi _) _).
      refine (Rle_lt_trans _ _ _ (balg_submult Cmod nrm _ _) _).
      rewrite (normed_scalar (abs := Cmod)), ez.
      pose proof (balg_submult Cmod nrm a (G v)) as sa. fold r s in sa.
      pose proof (balg_submult Cmod nrm (G (v + h)) (a * G v)) as sb.
      pose proof (normed_nonneg (abs := Cmod) (a * G v)) as b0.
      pose proof (normed_nonneg (abs := Cmod) (G (v + h))) as w0.
      pose proof (Rmult_le_compat_l _ _ _ w0 sa) as sc.
      pose proof (Rmult_le_compat_r _ _ _ s0 nb) as nb'.
      pose proof (Rmult_le_compat_l _ _ _ h0 (Rle_trans _ _ _ (Rle_trans _ _ _ sb sc) nb'))
        as a1.
      pose proof (Rmult_le_pos _ _ h0 (normed_nonneg (abs := Cmod) (G (v + h) * (a * G v))))
        as a2.
      pose proof (Rmult_le_compat_l _ _ _ a2 sa) as a3.
      pose proof (Rmult_le_compat_r _ _ _ s0 a1) as a4.
      pose proof (Rmult_lt_compat_r _ _ _ p2 d2) as m2.
      assert (i2 : eps / (K + 1) * (K + 1) = eps).
      { cfield_paths. intros e'. rewrite e' in p2. linarith. }
      rewrite i2 in m2.
      assert (q1 : Cmod h * (2 * r * s) * s = Cmod h * K) by (unfold K; cring_paths).
      assert (q2 : Cmod h * (K + 1) = Cmod h * K + Cmod h) by cring_paths.
      linarith.
    Qed.

  End Functional.

  (** * 4. Examples *)

  (** [G 0 = 1]. *)
  Example disc_inverse_zero : G 0 = 1.
  Proof.
    assert (e : (1 : A) - scalar 0 a = 1).
    { rewrite scalar_zero_l, (group_inv_unit (op := plus) (unit := zero) (inv := neg)).
      exact (monoid_unit_r (op := plus) (unit := zero) 1). }
    pose proof (disc_inverse_spec 0 (transport balg_invertible e^ (balg_invertible_one (A := A))))
      as [p q].
    rewrite e, (monoid_unit_l (op := mult)) in p. exact p.
  Qed.

End DiscInverse.
