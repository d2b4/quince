(** Polynomials over a ring. A polynomial is a class of coefficient
    lists under equality of coefficients, so [a x^0] and
    [a x^0 + 0 x^1] are one polynomial and no decision about vanishing
    coefficients is needed. The operations on lists respect the
    identification, so they descend: sums, negatives, scalar
    multiples, the shift by the variable and products. Polynomials
    form an abelian group and a module over the ring, the constant
    polynomials are the lists of length one and the variable is
    [0 :: 1 :: nil]. Every class of a nonempty list is [a + x p]: the
    Horner identity, which with [(a :: p) q = a q + x (p q)] holding
    on the nose drives the proofs of the ring laws in [PolyRing].

    Original. Mathlib's [Polynomial], [Polynomial.C], [Polynomial.X]
    and [Polynomial.coeff] for the statement shapes; the quotient of
    lists by coefficients is not Mathlib's construction, which uses
    finitely supported functions.

    Contents:
    1. The quotient
    2. The operations
    3. The abelian group and the module
    4. Constants, the variable and the Horner identity

    Layer: Algebra.
    Dependencies: Module, PolyList, PolyCongruence; Hierarchy
    Operations, Notations, Monoid, Ring; HoTT Basics, Types, Spaces.Nat,
    Spaces.List, Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import Module PolyList PolyCongruence.

Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

Section Polynomial.

  Context {R : Type} `{IsRing R}.

  (** * 1. The quotient *)

  Definition poly : Type := Quotient (peq (R := R)).

  Definition pclass (p : list R) : poly := class_of peq p.

  Definition pclass_path (p q : list R) (h : peq p q) : pclass p = pclass q := qglue h.

  Example pclass_pad (a : R) : pclass [a] = pclass [a, 0] := pclass_path _ _ (peq_pad a).

  Definition pcoeff (P : poly) (n : nat) : R
    := Quotient_rec peq R (fun p => coeff p n) (fun _ _ h => h n) P.

  Example pcoeff_class (p : list R) (n : nat) : pcoeff (pclass p) n = coeff p n := idpath.

  (** * 2. The operations *)

  Global Instance plus_poly : Plus poly
    := Quotient_rec2 peq poly (fun p q => pclass (padd p q))
         (fun p p' q h => pclass_path _ _ (peq_padd p p' q q h (peq_refl q)))
         (fun p q q' h => pclass_path _ _ (peq_padd p p q q' (peq_refl p) h)).

  Global Instance zero_poly : Zero poly := pclass nil.

  Global Instance neg_poly : Neg poly
    := Quotient_rec peq poly (fun p => pclass (pneg p))
         (fun p p' h => pclass_path _ _ (peq_pneg p p' h)).

  Global Instance scalar_poly : Scalar R poly
    := fun a => Quotient_rec peq poly (fun p => pclass (pscale a p))
                  (fun p p' h => pclass_path _ _ (peq_pscale a p p' h)).

  Definition shift : poly -> poly
    := Quotient_rec peq poly (fun p => pclass (pshift p))
         (fun p p' h => pclass_path _ _ (peq_pshift p p' h)).

  Global Instance mult_poly : Mult poly
    := Quotient_rec2 peq poly (fun p q => pclass (pmul p q))
         (fun p p' q h => pclass_path _ _ (peq_pmul_l p p' q h))
         (fun p q q' h => pclass_path _ _ (peq_pmul_r p q q' h)).

  Global Instance one_poly : One poly := pclass [1].

  Example mult_poly_class (p q : list R) : pclass p * pclass q = pclass (pmul p q) := idpath.

  Example shift_class (p : list R) : shift (pclass p) = pclass (0 :: p) := idpath.

  (** * 3. The abelian group and the module *)

  Global Instance isleftmodule_poly : IsLeftModule R poly.
  Proof.
    snrefine (Build_IsLeftModule _ _ _ _ _ _ _ _ _ (Build_IsAbGroup _ _ _ _
      (Build_IsGroup _ _ _ _ (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _) _)
      _ _ _ _).
    1: exact _.
    - srapply Quotient_ind3_hprop. intros p q r. apply pclass_path. intro n.
      rewrite !coeff_padd. exact (sg_assoc (op := plus) _ _ _).
    - srapply Quotient_ind_hprop. intro p. reflexivity.
    - srapply Quotient_ind_hprop. intro p. apply pclass_path. intro n.
      rewrite coeff_padd. exact (monoid_unit_r (op := plus) _).
    - srapply Quotient_ind_hprop. intro p. apply pclass_path. intro n.
      rewrite coeff_padd, coeff_pneg. exact (group_inv_l (op := plus) _).
    - srapply Quotient_ind_hprop. intro p. apply pclass_path. intro n.
      rewrite coeff_padd, coeff_pneg. exact (group_inv_r (op := plus) _).
    - srapply Quotient_ind2_hprop. intros p q. apply pclass_path. intro n.
      rewrite !coeff_padd. exact (abgroup_comm (op := plus) _ _).
    - intros a b. srapply Quotient_ind_hprop. intro p. apply pclass_path. intro n.
      rewrite coeff_padd, !coeff_pscale. exact (ring_distr_r _ _ _).
    - intro a. srapply Quotient_ind2_hprop. intros p q. apply pclass_path. intro n.
      rewrite coeff_padd, !coeff_pscale, coeff_padd. exact (ring_distr_l _ _ _).
    - intros a b. srapply Quotient_ind_hprop. intro p. apply pclass_path. intro n.
      rewrite !coeff_pscale. exact (sg_assoc (op := mult) _ _ _)^.
    - srapply Quotient_ind_hprop. intro p. apply pclass_path. intro n.
      rewrite coeff_pscale. exact (monoid_unit_l (op := mult) _).
  Defined.

  Lemma pcoeff_plus (P Q : poly) (n : nat) : pcoeff (P + Q) n = pcoeff P n + pcoeff Q n.
  Proof. revert P Q. srapply Quotient_ind2_hprop. intros p q. exact (coeff_padd p q n). Qed.

  Lemma pcoeff_scalar (a : R) (P : poly) (n : nat) : pcoeff (scalar a P) n = a * pcoeff P n.
  Proof. revert P. srapply Quotient_ind_hprop. intro p. exact (coeff_pscale a p n). Qed.

  Lemma pcoeff_neg (P : poly) (n : nat) : pcoeff (- P) n = - pcoeff P n.
  Proof. revert P. srapply Quotient_ind_hprop. intro p. exact (coeff_pneg p n). Qed.

  Lemma pcoeff_shift (P : poly) (n : nat) : pcoeff (shift P) (S n) = pcoeff P n.
  Proof. revert P. srapply Quotient_ind_hprop. intro p. reflexivity. Qed.

  Lemma pcoeff_shift_zero (P : poly) : pcoeff (shift P) O = 0.
  Proof. revert P. srapply Quotient_ind_hprop. intro p. reflexivity. Qed.

  Theorem poly_path `{Funext} (P Q : poly) (h : forall n, pcoeff P n = pcoeff Q n) : P = Q.
  Proof. revert P Q h. srapply Quotient_ind2_hprop. intros p q h. exact (pclass_path p q h). Qed.

  (** * 4. Constants, the variable and the Horner identity *)

  Definition const (a : R) : poly := pclass [a].

  Definition var : poly := pclass [0, 1].

  Example const_plus (a b : R) : const a + const b = const (a + b) := idpath.

  Example var_coeff : pcoeff var 1 = 1 := idpath.

  Theorem horner (a : R) (p : list R) : pclass (a :: p) = const a + shift (pclass p).
  Proof.
    apply pclass_path. intros [| n]; [exact (monoid_unit_r _)^ | reflexivity].
  Qed.

  Definition mult_cons (a : R) (p q : list R)
    : pclass (a :: p) * pclass q = scalar a (pclass q) + shift (pclass p * pclass q) := idpath.

  Lemma shift_plus (P Q : poly) : shift (P + Q) = shift P + shift Q.
  Proof.
    revert P Q. srapply Quotient_ind2_hprop. intros p q. apply pclass_path.
    intros [| n]; [exact (monoid_unit_l _)^ | reflexivity].
  Qed.

  Lemma shift_scalar (a : R) (P : poly) : shift (scalar a P) = scalar a (shift P).
  Proof.
    revert P. srapply Quotient_ind_hprop. intro p. apply pclass_path.
    intros [| n]; [exact (ring_mult_0_r a)^ | reflexivity].
  Qed.

  Lemma shift_zero : shift 0 = 0.
  Proof. apply pclass_path. intros [| n]; reflexivity. Qed.

  Lemma shift_mult (P Q : poly) : shift P * Q = shift (P * Q).
  Proof.
    revert P Q. srapply Quotient_ind2_hprop. intros p q. apply pclass_path. intro n.
    rewrite coeff_pmul_cons, ring_mult_0_l. exact (monoid_unit_l _).
  Qed.

End Polynomial.
