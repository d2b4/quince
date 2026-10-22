(** Coefficient lists of polynomials. A list [a0 :: a1 :: ...] over a
    ring stands for [a0 + a1 x + ...], lowest degree first, and its
    [n]-th coefficient is its [n]-th entry, zero past its end. Sums add
    entries, padding the shorter list; negatives and scalar multiples
    act entrywise; the shift [0 :: p] multiplies by the variable; and
    the Horner product sets [(a :: p) q = a q + x (p q)]. Each
    operation has its coefficients computed: those of a sum are sums,
    those of a shift move up by one, and those of a Horner product
    split into a scalar multiple and a shifted product.

    Original. Mathlib's [Polynomial.coeff] and its [coeff_add],
    [coeff_neg], [coeff_smul] for the statement shapes.

    Contents:
    1. Coefficients
    2. Sums, negatives, scalar multiples and shifts
    3. Horner products

    Layer: Algebra.
    Dependencies: Hierarchy Operations, Notations, Monoid, Ring; HoTT
    Basics, Types, Spaces.Nat, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring.

Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

Section PolyList.

  Context {R : Type} `{IsRing R}.

  (** * 1. Coefficients *)

  Fixpoint coeff (p : list R) (n : nat) : R :=
    match p with
    | nil => 0
    | a :: p' => match n with O => a | S n' => coeff p' n' end
    end.

  Example coeff_second (a b : R) : coeff [a, b] 1 = b := idpath.

  (** * 2. Sums, negatives, scalar multiples and shifts *)

  Fixpoint padd (p q : list R) : list R :=
    match p with
    | nil => q
    | a :: p' => match q with nil => p | b :: q' => (a + b) :: padd p' q' end
    end.

  Definition pneg (p : list R) : list R := list_map neg p.

  Definition pscale (a : R) (p : list R) : list R := list_map (mult a) p.

  Definition pshift (p : list R) : list R := 0 :: p.

  Example padd_pad (a b c : R) : padd [a, b] [c] = [a + c, b] := idpath.

  Example pscale_pair (a b c : R) : pscale a [b, c] = [a * b, a * c] := idpath.

  Example pneg_single (a : R) : pneg [a] = [- a] := idpath.

  Example pshift_single (a : R) : pshift [a] = [0, a] := idpath.

  Lemma coeff_padd (p q : list R) (n : nat) : coeff (padd p q) n = coeff p n + coeff q n.
  Proof.
    revert q n. induction p as [| a p IH]; intros q n.
    - exact (monoid_unit_l _)^.
    - destruct q as [| b q].
      + exact (monoid_unit_r _)^.
      + destruct n as [| n]; [reflexivity | exact (IH q n)].
  Qed.

  Lemma coeff_pneg (p : list R) (n : nat) : coeff (pneg p) n = - coeff p n.
  Proof.
    revert n. induction p as [| a p IH]; intro n.
    - exact group_inv_unit^.
    - destruct n as [| n]; [reflexivity | exact (IH n)].
  Qed.

  Lemma coeff_pscale (a : R) (p : list R) (n : nat) : coeff (pscale a p) n = a * coeff p n.
  Proof.
    revert n. induction p as [| b p IH]; intro n.
    - exact (ring_mult_0_r a)^.
    - destruct n as [| n]; [reflexivity | exact (IH n)].
  Qed.

  Definition coeff_pshift_zero (p : list R) : coeff (pshift p) 0 = 0 := idpath.

  Definition coeff_pshift_succ (p : list R) (n : nat) : coeff (pshift p) (S n) = coeff p n
    := idpath.

  Lemma coeff_length (p : list R) (k : nat) : coeff p (length p + k) = 0.
  Proof.
    revert k. induction p as [| a p IH]; intro k; [reflexivity | exact (IH k)].
  Qed.

  (** * 3. Horner products *)

  Fixpoint pmul (p q : list R) : list R :=
    match p with nil => nil | a :: p' => padd (pscale a q) (pshift (pmul p' q)) end.

  Example pmul_single (a : R) (q : list R) : pmul [a] q = padd (pscale a q) [0] := idpath.

  Lemma coeff_pmul_cons (a : R) (p q : list R) (n : nat)
    : coeff (pmul (a :: p) q) n = a * coeff q n + coeff (pshift (pmul p q)) n.
  Proof. exact (coeff_padd _ _ n @ ap (fun w => w + _) (coeff_pscale a q n)). Qed.

End PolyList.
