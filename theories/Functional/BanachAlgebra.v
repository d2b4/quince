(** Banach algebras and their invertible elements. A Banach algebra
    ([IsBanachAlgebra]) is an algebra over [K] that is a Banach module
    over [K] for an absolute value [abs], with [‖a b‖ ≤ ‖a‖ ‖b‖] and
    [‖1‖ = 1]. An element [x] with [‖1 − x‖ < 1] is invertible
    ([neumann_invertible]): with [y = 1 − x], the maps [z ↦ 1 + y z] and
    [z ↦ 1 + z y] are contractions of ratio [‖y‖], and their fixed points
    are a right and a left inverse of [x], which agree. The inverse obeys
    [(1 − ‖1 − x‖) ‖x⁻¹‖ ≤ 1] ([balg_neumann_bound]). The invertible
    elements are open: if [a b = b a = 1] and [‖b‖ ‖c − a‖ < 1], then [c]
    is invertible ([balg_invertible_open]).

    Original. This follows Shapiro, MAT520 Lecture Notes (Princeton,
    typeset 2025-12-10), Definition 6.1 (p. 45), Definition 6.4 and
    Lemma 6.5 (p. 46) and the openness half of Claim 6.6 (pp. 46–47),
    read for this file. The differences: the algebra is over any [K]
    with an absolute value, not only [C]; Lemma 6.5's inverse is the
    sum of the series [Σ (1 − x)ⁿ], here the fixed point of a
    contraction, whose iterates from [0] are the partial sums, and its
    bound (6.1) is stated multiplied out; Claim 6.6 is stated for the
    ball [‖c − a‖ < 1 / ‖a⁻¹‖], as [‖a⁻¹‖ ‖c − a‖ < 1], and the
    continuity of inversion is not proved here.

    Contents:
    1. The class
    2. Invertible elements near [1]
    3. The invertible elements are open
    4. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Truncations.Core.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import AlgebraOver.
From Quince.Topology Require Import Contraction.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.

Local Open Scope hierarchy_scope.

(** * 1. The class *)

(** Shapiro's Definition 6.1, over any [K] with an absolute value. *)
Class IsBanachAlgebra {K : Type} (A : Type) `{Plus K, Mult K, Zero K, One K, Neg K}
    `{Plus A, Mult A, Zero A, One A, Neg A, Scalar K A} (abs : K -> R) `{!IsRing K}
    `{!IsAbsValue abs} (nrm : A -> R) := {
  balg_algebra :: IsAlgebra K A ;
  balg_banach :: IsBanachModule A abs nrm ;
  balg_submult : forall a b : A, nrm (a * b) ≤ nrm a * nrm b ;
  balg_norm_one : nrm 1 = 1 }.

Arguments balg_submult {K A _ _ _ _ _ _ _ _ _ _ _} abs {_ _} nrm {_} a b.
Arguments balg_norm_one {K A _ _ _ _ _ _ _ _ _ _ _} abs {_ _} nrm {_}.

(** [a] is invertible: it has a two-sided inverse. *)
Definition balg_invertible {A : Type} `{Mult A, One A} (a : A) : Type
  := {b : A & prod (a * b = 1) (b * a = 1)}.

Section BanachAlgebra.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {K : Type} `{Plus K, Mult K, Zero K, One K, Neg K} `{!IsRing K}
    (abs : K -> R) `{!IsAbsValue abs}.

  Context {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar K A} (nrm : A -> R)
    `{!IsBanachAlgebra A abs nrm}.

  Local Notation d := (norm_dist nrm).

  (** [x (y − z) = x y − x z] and [(y − z) x = y x − z x]. *)
  Lemma balg_mult_minus_l (x y z : A) : x * (y - z) = x * y - x * z.
  Proof. rewrite ring_distr_l, ring_neg_mult_r. reflexivity. Qed.

  Lemma balg_mult_minus_r (x y z : A) : (y - z) * x = y * x - z * x.
  Proof. rewrite ring_distr_r, ring_neg_mult_l. reflexivity. Qed.

  (** [(u + v) − (u + w) = v − w]. *)
  Lemma balg_plus_minus_plus (u v w : A) : (u + v) - (u + w) = v - w.
  Proof.
    refine (abgroup_minus_interchange (op := plus) (unit := zero) (inv := neg) u v u w @ _).
    rewrite (group_inv_r (op := plus) (unit := zero) (inv := neg) u).
    exact (monoid_unit_l (op := plus) (unit := zero) _).
  Qed.

  (** A left and a right inverse agree. *)
  Lemma balg_inverse_unique (a l r : A) (hl : l * a = 1) (hr : a * r = 1) : l = r.
  Proof.
    refine ((monoid_unit_r (op := mult) l)^ @ ap (mult l) hr^ @ _ @ ap (fun w => w * r) hl
            @ monoid_unit_l (op := mult) r).
    exact (sg_assoc (op := mult) l a r).
  Qed.

  (** * 2. Invertible elements near [1] *)

  Section Near.

    Context (y : A) (hy : nrm y < 1).

    Definition neumann_step_r (z : A) : A := 1 + y * z.
    Definition neumann_step_l (z : A) : A := 1 + z * y.

    Lemma iscontraction_neumann_r : IsContraction d (nrm y) neumann_step_r.
    Proof.
      split; [exact (normed_nonneg (abs := abs) y) | exact hy |].
      intros u w. unfold norm_dist, neumann_step_r.
      rewrite balg_plus_minus_plus, <- balg_mult_minus_l. exact (balg_submult abs nrm y _).
    Qed.

    Lemma iscontraction_neumann_l : IsContraction d (nrm y) neumann_step_l.
    Proof.
      split; [exact (normed_nonneg (abs := abs) y) | exact hy |].
      intros u w. unfold norm_dist, neumann_step_l.
      rewrite balg_plus_minus_plus, <- balg_mult_minus_r.
      refine (Rle_trans _ _ _ (balg_submult abs nrm _ y) _). apply Rle_of_eq. cring_paths.
    Qed.

    (** The fixed points of the two steps. *)
    Definition neumann_inv_r : A
      := (banach_fixed_point d (nrm y) neumann_step_r (IsContraction0 := iscontraction_neumann_r)
            (tr 0)).1.

    Definition neumann_inv_l : A
      := (banach_fixed_point d (nrm y) neumann_step_l (IsContraction0 := iscontraction_neumann_l)
            (tr 0)).1.

    Lemma neumann_inv_r_fixed : 1 + y * neumann_inv_r = neumann_inv_r.
    Proof.
      exact (banach_fixed_point d (nrm y) neumann_step_r (IsContraction0 := iscontraction_neumann_r)
               (tr 0)).2.
    Qed.

    Lemma neumann_inv_l_fixed : 1 + neumann_inv_l * y = neumann_inv_l.
    Proof.
      exact (banach_fixed_point d (nrm y) neumann_step_l (IsContraction0 := iscontraction_neumann_l)
               (tr 0)).2.
    Qed.

    (** [z = 1 + w] gives [z − w = 1]. *)
    Lemma minus_of_fixed (z w : A) (e : 1 + w = z) : z - w = 1.
    Proof.
      rewrite <- e. exact (group_op_inv_cancel_r (op := plus) (unit := zero) (inv := neg) _ _).
    Qed.

    Lemma neumann_inv_r_spec : (1 - y) * neumann_inv_r = 1.
    Proof.
      rewrite balg_mult_minus_r, (monoid_unit_l (op := mult)).
      exact (minus_of_fixed _ _ neumann_inv_r_fixed).
    Qed.

    Lemma neumann_inv_l_spec : neumann_inv_l * (1 - y) = 1.
    Proof.
      rewrite balg_mult_minus_l, (monoid_unit_r (op := mult)).
      exact (minus_of_fixed _ _ neumann_inv_l_fixed).
    Qed.

    Lemma neumann_inv_lr : neumann_inv_l = neumann_inv_r.
    Proof. exact (balg_inverse_unique _ _ _ neumann_inv_l_spec neumann_inv_r_spec). Qed.

  End Near.

  (** [1 − (1 − x) = x]. *)
  Lemma one_minus_one_minus (x : A) : 1 - (1 - x) = x.
  Proof.
    rewrite (group_inv_op (op := plus) (unit := zero) (inv := neg) 1 (- x)), ring_neg_neg.
    rewrite (abgroup_comm (op := plus) 1).
    exact (group_inv_op_cancel_r (op := plus) (unit := zero) (inv := neg) _ _).
  Qed.

  (** Shapiro's Lemma 6.5: [‖1 − x‖ < 1] makes [x] invertible. *)
  Theorem neumann_invertible (x : A) (h : nrm (1 - x) < 1) : balg_invertible x.
  Proof.
    pose proof (neumann_inv_r_spec _ h) as r. pose proof (neumann_inv_l_spec _ h) as l.
    rewrite one_minus_one_minus in r, l. rewrite (neumann_inv_lr _ h) in l.
    exact (neumann_inv_r (1 - x) h; (r, l)).
  Qed.

  (** Its bound (6.1): [(1 − ‖1 − x‖) ‖x⁻¹‖ ≤ 1]. *)
  Theorem balg_neumann_bound (x : A) (h : nrm (1 - x) < 1)
    : (1 - nrm (1 - x)) * nrm (neumann_inv_r (1 - x) h) ≤ 1.
  Proof.
    set (z := neumann_inv_r (1 - x) h).
    pose proof (normed_triangle (abs := abs) 1 ((1 - x) * z)) as t.
    rewrite (neumann_inv_r_fixed _ h), (balg_norm_one abs nrm) in t.
    pose proof (balg_submult abs nrm (1 - x) z) as s.
    assert (e : (1 - nrm (1 - x)) * nrm z = nrm z - nrm (1 - x) * nrm z) by cring_paths.
    rewrite e. linarith.
  Qed.

  (** * 3. The invertible elements are open *)

  (** Shapiro's Claim 6.6: if [a b = b a = 1] and [‖b‖ ‖c − a‖ < 1],
      then [c] is invertible: [b c] and [c b] are within [1] of [1]. *)
  Theorem balg_invertible_open (a b c : A) (hab : a * b = 1) (hba : b * a = 1)
      (h : nrm b * nrm (c - a) < 1)
    : balg_invertible c.
  Proof.
    pose proof (normed_neg abs nrm (c - a)) as n.
    rewrite (group_inv_op (op := plus) (unit := zero) (inv := neg) c (- a)), ring_neg_neg in n.
    assert (e1 : 1 - b * c = b * (a - c)) by (rewrite balg_mult_minus_l, hba; reflexivity).
    assert (e2 : 1 - c * b = (a - c) * b) by (rewrite balg_mult_minus_r, hab; reflexivity).
    assert (n1 : nrm (1 - b * c) < 1).
    { rewrite e1. refine (Rle_lt_trans _ _ _ (balg_submult abs nrm b _) _).
      rewrite n. exact h. }
    assert (n2 : nrm (1 - c * b) < 1).
    { rewrite e2. refine (Rle_lt_trans _ _ _ (balg_submult abs nrm _ b) _).
      rewrite n. refine (Rle_lt_trans _ _ _ (Rle_of_eq _ _ _) h).
      cring_paths. }
    destruct (neumann_invertible _ n1) as [u [_ hu]].
    destruct (neumann_invertible _ n2) as [v [hv _]].
    assert (l : (u * b) * c = 1) by (rewrite <- (sg_assoc (op := mult)); exact hu).
    assert (r : c * (b * v) = 1) by (rewrite (sg_assoc (op := mult)); exact hv).
    pose proof (balg_inverse_unique c _ _ l r) as p.
    exact (b * v; (r, ap (fun w => w * c) p^ @ l)).
  Qed.

End BanachAlgebra.

(** * 4. Examples *)

(** The real line is a real Banach algebra, with the absolute value. *)
Example isbanachalgebra_R `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsBanachAlgebra (K := R) (IsRing0 := R_ring) R Rabs Rabs.
Proof.
  snapply Build_IsBanachAlgebra.
  - exact _.
  - exact isbanach_Rabs.
  - intros a b. rewrite Rabs_mult. exact (Rle_refl _).
  - exact Rabs_R1.
Qed.

(** The unit is invertible. *)
Example balg_invertible_one {A : Type} `{IsRing A} : balg_invertible (1 : A).
Proof. exact (1; (monoid_unit_l (op := mult) 1, monoid_unit_l (op := mult) 1)). Qed.
