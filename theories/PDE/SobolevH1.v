(** The Sobolev space [H¹(0, 1)] on the carrier [R × L²(0, 1)]: the pair
    [(c, g)] stands for the continuous function [x ↦ c + ∫₀ˣ g]
    ([h1_fun]), whose class in [L²] is [h1_class] and whose derivative
    is [g] ([h1_der]). The inner product is
    [⟨p, q⟩₁ = ⟨h1_class p, h1_class q⟩ + ⟨h1_der p, h1_der q⟩]
    ([h1_inner], [isinnerproduct_h1]).

    Written here, following J. K. Hunter, Notes on Partial Differential
    Equations (UC Davis, revised 2014-06-18): Definition 3.23, p. 58,
    defines [H^k = W^(k,2)] as the locally integrable functions whose
    weak derivatives of order at most [k] are in [L²], and
    (4.13), p. 99, gives its inner product
    [(u, v)₁ = ∫ (u v + Du · Dv) dx]. This file takes instead the
    functions [c + ∫₀ˣ g] with [g ∈ L²(0, 1)] in the role of the
    derivative; that this is Hunter's space is not proved here.

    Contents:
    1. The carrier and its module structure
    2. The function, its class and its derivative
    3. The inner product
    4. Examples

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Colimits.Quotient.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ProductRing.
From Quince.Algebra Require Import ProductModule.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import AlmostEverywhere.
From Quince.Measure Require Import LpSpace.
From Quince.Measure Require Import L2Inner.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.
From Quince.PDE Require Import IndefiniteIntegral.
From Quince.PDE Require Import IndefiniteIntegralRiemann.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section SobolevH1.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).

  (** * 1. The carrier and its module structure *)

  Definition H1 `{lem : ExcludedMiddle} `{ua : Univalence} : Type := prod R (Lp mu 2).

  (** [H1] is a [Definition], which instance search does not unfold, so the
      instances of [Algebra/ProductRing] and [Algebra/ProductModule] are named
      again at it. *)

  Global Instance plus_h1 `{lem : ExcludedMiddle} `{ua : Univalence} : Plus H1 := plus_prod.
  Global Instance zero_h1 `{lem : ExcludedMiddle} `{ua : Univalence} : Zero H1 := zero_prod.
  Global Instance neg_h1 `{lem : ExcludedMiddle} `{ua : Univalence} : Neg H1 := neg_prod.
  Global Instance scalar_h1 `{lem : ExcludedMiddle} `{ua : Univalence} : Scalar R H1
    := scalar_prod.

  Global Instance isleftmodule_h1 `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsLeftModule R H1.
  Proof.
    pose proof (isleftmodule_l2 mu). exact isleftmodule_prod.
  Qed.

  (** * 2. The function, its class and its derivative *)

  (** [h1_fun (c, g) x = c + ∫₀ˣ g], continuous on [R]. *)
  Definition h1_fun `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1) (x : R) : R
    := fst p + lint (snd p) x.

  Lemma continuity_pt_h1_fun `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1) (x : R)
    : continuity_pt (h1_fun p) x.
  Proof.
    exact (continuity_pt_plus _ _ x (continuity_pt_const _ x) (continuity_pt_lint (snd p) x)).
  Qed.

  Definition h1_class `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1) : Lp mu 2
    := scalar (fst p) l2i_one + lint_l2 (snd p).

  Definition h1_der `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1) : Lp mu 2 := snd p.

  Lemma h1_class_plus `{lem : ExcludedMiddle} `{ua : Univalence} (p q : H1)
    : h1_class (p + q) = h1_class p + h1_class q.
  Proof.
    pose proof (isleftmodule_l2 mu).
    unfold h1_class. change (fst (p + q)) with (fst p + fst q).
    change (snd (p + q)) with (snd p + snd q).
    rewrite lint_l2_plus, scalar_plus_l. exact (commonoid_interchange _ _ _ _).
  Qed.

  Lemma h1_class_scalar `{lem : ExcludedMiddle} `{ua : Univalence} (r : R) (p : H1)
    : h1_class (scalar r p) = scalar r (h1_class p).
  Proof.
    pose proof (isleftmodule_l2 mu).
    unfold h1_class. change (fst (scalar r p)) with (r * fst p).
    change (snd (scalar r p)) with (scalar r (snd p)).
    rewrite lint_l2_scalar, scalar_plus_r, scalar_mult. reflexivity.
  Qed.

  (** [h1_class (c, 0) = c · 1]. *)
  Lemma h1_class_const `{lem : ExcludedMiddle} `{ua : Univalence} (c : R)
    : h1_class (c, 0) = scalar c l2i_one.
  Proof.
    pose proof (isleftmodule_l2 mu).
    unfold h1_class. cbn.
    assert (e : lint_l2 0 = 0).
    { refine (ap lint_l2 (scalar_zero_l 0)^ @ _).
      rewrite lint_l2_scalar. exact (scalar_zero_l _). }
    rewrite e. exact (monoid_unit_r _).
  Qed.

  (** [h1_class p] is the class of [h1_fun p]. *)
  Lemma h1_class_fun `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1)
    : h1_class p = l2i_class (h1_fun p) (continuity_pt_h1_fun p).
  Proof.
    destruct p as [c g]. unfold h1_class, lint_l2, l2i_class, l2i_one. cbn [fst snd].
    refine (_ @ lp_class_eq _ _ _ _ _); [reflexivity |].
    refine (transport (fun h => ae_eq mu _ h) (path_forall _ (h1_fun (c, g)) (fun x => _))
              (ae_eq_refl mu _)).
    change (c * 1 + lint g x = c + lint g x). cring_paths.
  Qed.

  (** * 3. The inner product *)

  (** Hunter's (4.13): [(u, v)₁ = ∫ (u v + u' v')]. *)
  Definition h1_inner `{lem : ExcludedMiddle} `{ua : Univalence} (p q : H1) : R
    := l2_qinner mu (h1_class p) (h1_class q) + l2_qinner mu (h1_der p) (h1_der q).

  Global Instance isinnerproduct_h1 `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsInnerProduct H1 h1_inner.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    split.
    - exact _.
    - intros p q. unfold h1_inner.
      rewrite (inner_sym (l2_qinner mu) (h1_class p)), (inner_sym (l2_qinner mu) (h1_der p)).
      reflexivity.
    - intros p q r. unfold h1_inner. rewrite h1_class_plus.
      change (h1_der (p + q)) with (h1_der p + h1_der q).
      rewrite (inner_plus_l (l2_qinner mu) (h1_class p)), (inner_plus_l (l2_qinner mu) (h1_der p)).
      cring_paths.
    - intros a p q. unfold h1_inner. rewrite h1_class_scalar.
      change (h1_der (scalar a p)) with (scalar a (h1_der p)).
      rewrite (inner_scalar_l (l2_qinner mu) a (h1_class p)),
        (inner_scalar_l (l2_qinner mu) a (h1_der p)).
      cring_paths.
    - intros p.
      pose proof (inner_self_nonneg (l2_qinner mu) (h1_class p)) as a.
      pose proof (inner_self_nonneg (l2_qinner mu) (h1_der p)) as b.
      unfold h1_inner. linarith.
    - intros [c g] z. unfold h1_inner in z.
      pose proof (inner_self_nonneg (l2_qinner mu) (h1_class (c, g))) as a.
      pose proof (inner_self_nonneg (l2_qinner mu) (h1_der (c, g))) as b.
      assert (a0 : l2_qinner mu (h1_class (c, g)) (h1_class (c, g)) = 0)
        by (apply Rle_antisym; linarith).
      assert (b0 : l2_qinner mu (h1_der (c, g)) (h1_der (c, g)) = 0)
        by (apply Rle_antisym; linarith).
      change (l2_qinner mu g g = 0) in b0.
      pose proof (inner_self_zero (l2_qinner mu) _ b0) as g0. destruct g0^.
      pose proof (inner_self_zero (l2_qinner mu) _ a0) as k.
      rewrite h1_class_const in k.
      pose proof (ap (inner_norm (l2_qinner mu)) k) as n.
      rewrite inner_norm_scalar_one, (inner_norm_zero (l2_qinner mu)) in n.
      exact (path_prod' (Rabs_eq_0 _ n) idpath).
  Qed.

End SobolevH1.

(** * 4. Examples *)

Example h1_plus_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (c d : R) (g h : Lp (interval_measure 0 1) 2)
  : ((c, g) : H1) + (d, h) = (c + d, g + h)
  := idpath.

Example h1_fun_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (c : R) (g : Lp (interval_measure 0 1) 2) (x : R)
  : h1_fun (c, g) x = c + lint g x
  := idpath.

Example h1_class_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (c : R) (g : Lp (interval_measure 0 1) 2)
  : h1_class (c, g) = scalar c l2i_one + lint_l2 g
  := idpath.

Example h1_der_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (c : R) (g : Lp (interval_measure 0 1) 2)
  : h1_der (c, g) = g
  := idpath.

Example h1_inner_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat} (p q : H1)
  : h1_inner p q = l2_qinner (interval_measure 0 1) (h1_class p) (h1_class q)
                   + l2_qinner (interval_measure 0 1) (snd p) (snd q)
  := idpath.
