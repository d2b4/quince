(** The resolvent of an element [a] of a complex Banach algebra whose
    spectrum is empty: [R z = (a − z 1)⁻¹] for every [z] ([resolvent]),
    data by excluded middle since an inverse is unique
    ([ishprop_balg_invertible]). It satisfies the resolvent identity
    [R w − R z = (w − z) R w R z] ([resolvent_identity]), the bound
    [(|z| − ‖a‖) ‖R z‖ ≤ 1] ([resolvent_decay]), and
    [‖R w‖ ≤ 2 ‖R z‖] when [2 |w − z| ‖R z‖ ≤ 1] ([resolvent_near]).

    Original. This follows Shapiro, MAT520 Lecture Notes (Princeton,
    typeset 2025-12-10), the resolvent (6.6) and the two computations
    after it in the proof of Theorem 6.23, p. 52 (rendered), read for
    this file. The differences: Shapiro defines the resolvent on the
    resolvent set; here it is defined on all of [C] under the
    hypothesis that the spectrum is empty, the case his proof of
    nonemptiness rules out. His difference quotient is stated here as
    the identity it comes from. His bound at infinity goes through the
    Neumann bound (6.1); here it is read off [z R z = a R z − 1]. The
    local bound [resolvent_near] is this file's, for the continuity his
    derivative needs.

    Contents:
    1. The resolvent and its identity
    2. Bounds on the resolvent
    3. Examples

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
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import AlgebraOver.
From Quince.Analysis Require Import Complex.
From Quince.Analysis Require Import ComplexModulus.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import BanachAlgebra.
From Quince.Functional Require Import BanachSpectrum.

Local Open Scope hierarchy_scope.

Section Resolvent.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar C A} (nrm : A -> R)
    `{!IsBanachAlgebra A Cmod nrm}.

  (** * 1. The resolvent and its identity *)

  (** An inverse is unique, so invertibility is a proposition. *)
  Lemma ishprop_balg_invertible (x : A) : IsHProp (balg_invertible x).
  Proof.
    apply hprop_allpath. intros [b [p q]] [b' [p' q']]. apply path_sigma_hprop.
    exact (balg_inverse_unique Cmod nrm x b b' q p').
  Qed.

  (** [x − (x − y) = y] and [(x − y) + y = x]. *)
  Lemma balg_minus_minus (x y : A) : x - (x - y) = y.
  Proof.
    rewrite (group_inv_op (op := plus) (unit := zero) (inv := neg)), ring_neg_neg,
      (abgroup_comm (op := plus) y), (sg_assoc (op := plus)),
      (group_inv_r (op := plus) (unit := zero) (inv := neg)),
      (monoid_unit_l (op := plus) (unit := zero)).
    reflexivity.
  Qed.

  Lemma balg_minus_plus (x y : A) : (x - y) + y = x.
  Proof.
    rewrite <- (sg_assoc (op := plus)), (group_inv_l (op := plus) (unit := zero) (inv := neg)),
      (monoid_unit_r (op := plus) (unit := zero)).
    reflexivity.
  Qed.

  Section Empty.

    Context (a : A) (ne : forall z, ~ spectrum a z).

    (** With [σ(a)] empty, [a − z 1] is invertible for every [z], and its
        inverse is data by excluded middle, since it is unique. *)
    Definition resolvent_inv (z : C) : balg_invertible (a - scalar z 1)
      := match LEM (balg_invertible (a - scalar z 1)) (ishprop_balg_invertible _) with
         | inl i => i
         | inr n => Empty_rec (ne z n)
         end.

    Definition resolvent (z : C) : A := (resolvent_inv z).1.

    Lemma resolvent_l (z : C) : (a - scalar z 1) * resolvent z = 1.
    Proof. exact (fst (resolvent_inv z).2). Qed.

    Lemma resolvent_r (z : C) : resolvent z * (a - scalar z 1) = 1.
    Proof. exact (snd (resolvent_inv z).2). Qed.

    (** The resolvent identity: [R w − R z = (w − z) R w R z]. *)
    Theorem resolvent_identity (z w : C)
      : resolvent w - resolvent z = scalar (w - z) (resolvent w * resolvent z).
    Proof.
      set (Rw := resolvent w). set (Rz := resolvent z).
      transitivity (Rw * ((a - scalar z 1) * Rz) - (Rw * (a - scalar w 1)) * Rz).
      { unfold Rw, Rz. rewrite resolvent_l, resolvent_r, (monoid_unit_r (op := mult)),
          (monoid_unit_l (op := mult)).
        reflexivity. }
      rewrite (sg_assoc (op := mult)), <- (balg_mult_minus_r Cmod nrm),
        <- (balg_mult_minus_l Cmod nrm), (resolvent_diff nrm a w z).
      rewrite <- (algebra_scalar_mult_r (R := C) (w - z) Rw 1),
        (monoid_unit_r (op := mult) (unit := one) Rw), <- (algebra_scalar_mult_l (R := C)).
      reflexivity.
    Qed.

    (** * 2. Bounds on the resolvent *)

    (** [(|z| − ‖a‖) ‖R z‖ ≤ 1], from [z R z = a R z − 1]. *)
    Theorem resolvent_decay (z : C) : (Cmod z - nrm a) * nrm (resolvent z) ≤ 1.
    Proof.
      set (Rz := resolvent z).
      assert (e : scalar z Rz = a * Rz - 1).
      { pose proof (resolvent_l z) as p. fold Rz in p. rewrite (balg_mult_minus_r Cmod nrm) in p.
        rewrite <- (algebra_scalar_mult_l (R := C)), (monoid_unit_l (op := mult) (unit := one)) in p.
        rewrite <- p. exact (balg_minus_minus _ _)^. }
      pose proof (ap nrm e) as n. rewrite (normed_scalar (abs := Cmod)) in n.
      pose proof (normed_triangle (abs := Cmod) (a * Rz) (- 1)) as t.
      rewrite (normed_neg Cmod nrm), (balg_norm_one Cmod nrm) in t.
      pose proof (balg_submult Cmod nrm a Rz) as s.
      assert (q : (Cmod z - nrm a) * nrm Rz = Cmod z * nrm Rz - nrm a * nrm Rz) by cring_paths.
      rewrite q. linarith.
    Qed.

    (** Near [z], [‖R w‖ ≤ 2 ‖R z‖], from the resolvent identity. *)
    Lemma resolvent_near (z w : C) (h : 2 * (Cmod (w - z) * nrm (resolvent z)) ≤ 1)
      : nrm (resolvent w) ≤ 2 * nrm (resolvent z).
    Proof.
      set (Rw := resolvent w). set (Rz := resolvent z).
      pose proof (normed_triangle (abs := Cmod) (Rw - Rz) Rz) as t. rewrite balg_minus_plus in t.
      unfold Rw, Rz in t. rewrite resolvent_identity, (normed_scalar (abs := Cmod)) in t.
      fold Rw Rz in t.
      pose proof (balg_submult Cmod nrm Rw Rz) as s.
      pose proof (Cmod_nonneg (w - z)) as c0.
      pose proof (Rmult_le_compat_l _ _ _ c0 s) as s'.
      pose proof (normed_nonneg (abs := Cmod) Rw) as w0.
      pose proof (Rmult_le_compat_l _ _ _ w0 h) as m.
      assert (e1 : Cmod (w - z) * (nrm Rw * nrm Rz) = nrm Rw * (Cmod (w - z) * nrm Rz))
        by cring_paths.
      assert (e2 : nrm Rw * (2 * (Cmod (w - z) * nrm Rz))
                   = 2 * (nrm Rw * (Cmod (w - z) * nrm Rz))) by cring_paths.
      assert (e3 : nrm Rw * 1 = nrm Rw) by cring_paths.
      rewrite e1 in s'. rewrite e2, e3 in m. linarith.
    Qed.

  End Empty.

  (** * 3. Examples *)

  (** The resolvent at [z] is any left inverse of [a − z 1]. *)
  Example resolvent_left_inverse (a : A) (ne : forall z, ~ spectrum a z) (z : C) (b : A)
    (hb : b * (a - scalar z 1) = 1)
    : resolvent a ne z = b.
  Proof. exact (balg_inverse_unique Cmod nrm _ _ _ hb (resolvent_l a ne z))^. Qed.

  (** [resolvent_inv] carries the resolvent with both of its equations. *)
  Example resolvent_inv_pr1 (a : A) (ne : forall z, ~ spectrum a z) (z : C)
    : (resolvent_inv a ne z).1 = resolvent a ne z
    := idpath.

End Resolvent.
