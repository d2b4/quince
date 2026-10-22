(** The ring of polynomials over a commutative ring. On classes of
    lists the product satisfies [(a :: p) q = a q + x (p q)] on the
    nose, so each ring law follows by induction on the first list:
    distributivity on the right, scalars passing through products,
    associativity, and the units. Commutativity needs the companion
    identity [p (b :: q) = b p + x (p q)], proved on coefficients,
    where it is a rearrangement of three terms in the ring. So the
    polynomials form a commutative ring; the constants form a ring
    homomorphism from the ring, multiplication by a constant is the
    scalar action, and multiplication by the variable is the shift.

    Original. Mathlib's [Polynomial.commRing], [Polynomial.C] as a ring
    homomorphism, [Polynomial.C_mul'] and [Polynomial.X_mul] for the
    statement shapes.

    Contents:
    1. Products on classes
    2. The commutative ring
    3. Constants and the variable

    Layer: Algebra.
    Dependencies: AbHom, CRingNormal, CRingTactic, RingHom, Module,
    PolyList, PolyCongruence, Polynomial; Hierarchy Operations,
    Notations, Monoid, Group, Ring, AlgebraStructures; HoTT Basics, Types,
    Spaces.Nat, Spaces.List, Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring AlgebraStructures.
From Quince.Algebra Require Import AbHom CRingNormal CRingTactic RingHom Module PolyList
  PolyCongruence Polynomial.

Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

Section PolyRing.

  Context {R : Type} `{IsCommutativeRing R}.

  Local Notation P := (poly (R := R)).

  (** * 1. Products on classes *)

  Lemma poly_mult_plus_r (p p' q : list R)
    : pclass (padd p p') * pclass q = pclass p * pclass q + pclass p' * pclass q.
  Proof.
    revert p'. induction p as [| a p IH]; intros [| b p'].
    - exact (monoid_unit_l _)^.
    - exact (monoid_unit_l _)^.
    - exact (monoid_unit_r _)^.
    - change (scalar (a + b) (pclass q) + shift (pclass (padd p p') * pclass q)
              = (scalar a (pclass q) + shift (pclass p * pclass q))
                + (scalar b (pclass q) + shift (pclass p' * pclass q))).
      rewrite IH, shift_plus, (scalar_plus_l a b). exact (abgroup_interchange _ _ _ _).
  Qed.

  Lemma poly_scalar_mult (c : R) (p q : list R)
    : scalar c (pclass p * pclass q) = scalar c (pclass p) * pclass q.
  Proof.
    induction p as [| a p IH]; [reflexivity |].
    change (scalar c (scalar a (pclass q) + shift (pclass p * pclass q))
            = scalar (c * a) (pclass q) + shift (scalar c (pclass p) * pclass q)).
    rewrite scalar_plus_r, scalar_mult, <- IH, shift_scalar. reflexivity.
  Qed.

  Lemma poly_mult_assoc (p q r : list R)
    : pclass p * (pclass q * pclass r) = pclass p * pclass q * pclass r.
  Proof.
    induction p as [| a p IH]; [reflexivity |].
    change (scalar a (pclass q * pclass r) + shift (pclass p * (pclass q * pclass r))
            = (scalar a (pclass q) + shift (pclass p * pclass q)) * pclass r).
    rewrite IH, poly_scalar_mult, <- shift_mult.
    exact (poly_mult_plus_r (pscale a q) (pshift (pmul p q)) r)^.
  Qed.

  Lemma poly_mult_one_r (p : list R) : pclass p * 1 = pclass p.
  Proof.
    induction p as [| a p IH]; [reflexivity |].
    change (pclass [a * 1] + shift (pclass p * 1) = pclass (a :: p)).
    rewrite IH. refine (_ @ (horner a p)^). rewrite (monoid_unit_r (op := mult) a). reflexivity.
  Qed.

  Lemma pmul_cons_r (p q : list R) (b : R)
    : peq (pmul p (b :: q)) (padd (pscale b p) (pshift (pmul p q))).
  Proof.
    induction p as [| a p IH]; [intros [| n]; reflexivity |]. intro n.
    rewrite coeff_pmul_cons, coeff_padd, coeff_pscale. destruct n as [| n].
    - change (a * b + 0 = b * a + 0). cring_paths.
    - change (a * coeff q n + coeff (pmul p (b :: q)) n
              = b * coeff p n + coeff (pmul (a :: p) q) n).
      rewrite (IH n), coeff_padd, coeff_pscale, coeff_pmul_cons. cring_paths.
  Qed.

  Lemma pmul_nil_r (p : list R) : peq (pmul p nil) nil.
  Proof.
    induction p as [| a p IH]; [exact (peq_refl nil) |]. intros [| n]; [reflexivity | exact (IH n)].
  Qed.

  Lemma poly_mult_comm (p q : list R) : pclass p * pclass q = pclass q * pclass p.
  Proof.
    induction p as [| a p IH]; [exact (pclass_path _ _ (peq_symm _ _ (pmul_nil_r q))) |].
    change (scalar a (pclass q) + shift (pclass p * pclass q) = pclass (pmul q (a :: p))).
    rewrite IH. exact (pclass_path _ _ (peq_symm _ _ (pmul_cons_r q p a))).
  Qed.

  (** * 2. The commutative ring *)

  Global Instance iscommutativering_poly : IsCommutativeRing P.
  Proof.
    snrefine (Build_IsCommutativeRing _ _ _ _ _ _
      (Build_IsRing _ _ _ _ _ _ _ (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _) _).
    - exact (lmodule_group (R := R)).
    - exact _.
    - srapply Quotient_ind3_hprop. exact poly_mult_assoc.
    - srapply Quotient_ind_hprop. intro q. change (scalar (1 : R) (pclass q) + shift 0 = pclass q).
      rewrite shift_zero, scalar_one. exact (monoid_unit_r _).
    - srapply Quotient_ind_hprop. exact poly_mult_one_r.
    - srapply Quotient_ind3_hprop. intros p q r.
      change (pclass p * pclass (padd q r) = pclass p * pclass q + pclass p * pclass r).
      rewrite !(poly_mult_comm p). exact (poly_mult_plus_r q r p).
    - srapply Quotient_ind3_hprop. exact poly_mult_plus_r.
    - srapply Quotient_ind2_hprop. exact poly_mult_comm.
  Qed.

  Definition poly_ring : Ring := Build_Ring P _ _ _ _ _ cring_ring.

  Example poly_ring_one : @one poly_ring _ = const 1 := idpath.

  (** * 3. Constants and the variable *)

  Global Instance isringhom_const : IsRingHom (const (R := R)).
  Proof.
    constructor.
    - reflexivity.
    - intros a b. apply pclass_path. intros [| n]; [exact (monoid_unit_r _)^ | reflexivity].
    - reflexivity.
  Qed.

  Lemma const_mult (a : R) (Q : P) : const a * Q = scalar a Q.
  Proof.
    revert Q. srapply Quotient_ind_hprop. intro q.
    change (scalar a (pclass q) + shift 0 = scalar a (pclass q)).
    rewrite shift_zero. exact (monoid_unit_r _).
  Qed.

  Lemma var_mult (Q : P) : var * Q = shift Q.
  Proof.
    revert Q. srapply Quotient_ind_hprop. intro q.
    change (scalar (0 : R) (pclass q) + shift (1 * pclass q) = shift (pclass q)).
    rewrite (monoid_unit_l (op := mult)), scalar_zero_l. exact (monoid_unit_l _).
  Qed.

  Theorem horner_var (a : R) (p : list R) : pclass (a :: p) = const a + var * pclass p.
  Proof. rewrite var_mult. exact (horner a p). Qed.

End PolyRing.
