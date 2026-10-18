(** Evaluating polynomials. Given a ring homomorphism [f] from a
    commutative ring into another and an element [b] of the target, a
    coefficient list is evaluated by Horner's rule,
    [a :: p ↦ f a + b · (value of p)]. Lists with the same
    coefficients have the same value, so evaluation descends to
    polynomials. It sends sums, scalar multiples and Horner products
    to sums and products, so it is a ring homomorphism; it extends [f]
    on constants and sends the variable to [b], and it is the only ring
    homomorphism doing both: the universal property of the polynomial
    ring. With [f] the identity this is evaluation at an element.

    Original. Mathlib's [Polynomial.eval₂], [Polynomial.eval₂RingHom],
    [Polynomial.eval₂_C], [Polynomial.eval₂_X], [Polynomial.ringHom_ext]
    and [Polynomial.eval] for the statement shapes.

    Contents:
    1. Horner evaluation of lists
    2. Evaluation of polynomials
    3. Uniqueness and evaluation at an element

    Layer: Algebra.
    Dependencies: CRingNormal, CRingTactic, RingHom, Module, PolyList,
    PolyCongruence, Polynomial, PolyRing; Hierarchy Operations,
    Notations, Monoid, Ring; HoTT Basics, Types, Spaces.Nat,
    Spaces.List, Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import CRingNormal CRingTactic RingHom Module PolyList PolyCongruence
  Polynomial PolyRing.

Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

Section PolyEval.

  Context {R : Type} `{IsCommutativeRing R} {B : Type} `{IsCommutativeRing B}
    (f : R -> B) `{!IsRingHom f} (b : B).

  (** * 1. Horner evaluation of lists *)

  Fixpoint leval (p : list R) : B := match p with nil => 0 | a :: p => f a + b * leval p end.

  Example leval_pair (a c : R) : leval [a, c] = f a + b * (f c + b * 0) := idpath.

  Lemma leval_vanish (p : list R) (h : peq p nil) : leval p = 0.
  Proof.
    induction p as [| a p IH]; [reflexivity |]. cbn [leval].
    rewrite (h O : a = 0), (ringhom_zero f), (IH (fun n => h (S n))). cring_paths.
  Qed.

  Lemma leval_peq (p p' : list R) (h : peq p p') : leval p = leval p'.
  Proof.
    revert p' h. induction p as [| a p IH]; intros [| a' p'] h.
    - reflexivity.
    - exact (leval_vanish (a' :: p') (peq_symm _ _ h))^.
    - exact (leval_vanish (a :: p) h).
    - cbn [leval]. rewrite (peq_head _ _ _ _ h), (IH p' (peq_tail _ _ _ _ h)). reflexivity.
  Qed.

  Lemma leval_padd (p q : list R) : leval (padd p q) = leval p + leval q.
  Proof.
    revert q. induction p as [| a p IH]; intros [| c q].
    - exact (monoid_unit_l _)^.
    - exact (monoid_unit_l _)^.
    - exact (monoid_unit_r _)^.
    - cbn [padd leval]. rewrite (ringhom_plus f), IH. cring_paths.
  Qed.

  Lemma leval_pscale (a : R) (p : list R) : leval (pscale a p) = f a * leval p.
  Proof.
    induction p as [| c p IH]; [exact (ring_mult_0_r _)^ |].
    change (f (a * c) + b * leval (pscale a p) = f a * (f c + b * leval p)).
    rewrite (ringhom_mult f), IH. cring_paths.
  Qed.

  Lemma leval_pmul (p q : list R) : leval (pmul p q) = leval p * leval q.
  Proof.
    induction p as [| a p IH]; [exact (ring_mult_0_l _)^ |].
    change (leval (padd (pscale a q) (0 :: pmul p q)) = (f a + b * leval p) * leval q).
    rewrite leval_padd, leval_pscale. cbn [leval]. rewrite (ringhom_zero f), IH. cring_paths.
  Qed.

  (** * 2. Evaluation of polynomials *)

  Definition peval : poly (R := R) -> B := Quotient_rec peq B leval leval_peq.

  Example peval_class (p : list R) : peval (pclass p) = leval p := idpath.

  Global Instance isringhom_peval : IsRingHom peval.
  Proof.
    constructor.
    - srapply Quotient_ind2_hprop. exact leval_padd.
    - srapply Quotient_ind2_hprop. exact leval_pmul.
    - change (f 1 + b * 0 = 1). rewrite (ringhom_one f). cring_paths.
  Defined.

  Theorem peval_const (a : R) : peval (const a) = f a.
  Proof. change (f a + b * 0 = f a). cring_paths. Qed.

  Theorem peval_var : peval var = b.
  Proof.
    change (f 0 + b * (f 1 + b * 0) = b). rewrite (ringhom_zero f), (ringhom_one f). cring_paths.
  Qed.

  (** * 3. Uniqueness and evaluation at an element *)

  Theorem peval_unique (g : poly (R := R) -> B) `{!IsRingHom g} (hc : forall a, g (const a) = f a)
    (hv : g var = b) (P : poly (R := R)) : g P = peval P.
  Proof.
    revert P. srapply Quotient_ind_hprop. intro p. induction p as [| a p IH].
    - exact (ringhom_zero g).
    - change (g (pclass (a :: p)) = f a + b * leval p).
      rewrite horner_var, (ringhom_plus g), (ringhom_mult g), hc, hv.
      exact (ap (fun w => f a + b * w) IH).
  Qed.

End PolyEval.

Definition eval {R : Type} `{IsCommutativeRing R} (P : poly (R := R)) (x : R) : R
  := peval idmap x P.

Example eval_var {R : Type} `{IsCommutativeRing R} (x : R) : eval var x = x
  := peval_var idmap x.
