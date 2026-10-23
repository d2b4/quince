(** The Legendre symbol. For a prime [p] and an integer [a], [(a/p)]
    is [0] when [p] divides [a], [1] when [a] is a non-zero square
    modulo [p], and [−1] otherwise. Being a square is decided by a search
    through the residues below [p] ([IntModFinite]), so the symbol
    computes. It depends only on the class of [a], so it is periodic.

    Adapted from agda-unimath (commit 75518656), module
    [elementary-number-theory.legendre-symbol] (the definition by cases
    on the class, and periodicity); Alec Barreto, Fredrik Bakke and the
    agda-unimath contributors. The statements of section 3 are Mathlib's
    [legendreSym.eq_zero_iff], [eq_one_iff] and [eq_neg_one_iff]
    (NumberTheory.LegendreSymbol.Basic, read at [56a00585]); the proofs
    are original.

    Contents:
    1. The symbol
    2. Signs
    3. The three values

    Layer: NumberTheory.
    Dependencies: IntMod, IntModFinite; Algebra IdealGenerated; Numbers
    Int; Hierarchy Operations, Notations, Monoid, Ring, Power; HoTT
    Basics, Types, Truncations, Spaces.Nat, Spaces.Int, Spaces.List,
    Spaces.Finite.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Spaces.Int
  Spaces.List.Theory Spaces.Finite.FinNat.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Power.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import IdealGenerated.
From Quince.NumberTheory Require Import IntMod IntModFinite.

Local Open Scope hierarchy_scope.

(** * 1. The symbol *)

Section LegendreSymbol.
  Context (p : Prime).

  Local Notation P := (int_of_nat (nat_of_prime p)).

  (** A residue below [p] whose square is [q]. *)
  Definition square_witness (q : zmod P) : Type
    := {k : nat & prod (k < p)%nat
                   (zmod_class P (int_of_nat k) * zmod_class P (int_of_nat k) = q)}.

  Global Instance decidable_square_witness (q : zmod P) : Decidable (square_witness q)
    := decidable_exists_bounded_nat p _ (fun k => _).

  (** The symbol of a class, by cases as agda-unimath defines it. *)
  Definition legendre_zmod (q : zmod P) : Int
    := if zmod_eqb P q 0 then 0 else if dec (square_witness q) then 1 else - 1.

  Definition legendre (a : Int) : Int := legendre_zmod (zmod_class P a).
End LegendreSymbol.

(** Modulo [7], [2 = 3²] is a square, [3] is not, and [7] divides [14]. *)
Example legendre_mod_7
  : (legendre ((7%nat; isprime_7) : Prime) 2%int, legendre ((7%nat; isprime_7) : Prime) 3%int,
     legendre ((7%nat; isprime_7) : Prime) 14%int) = (1%int, (- 1)%int, 0%int) := idpath.

(** * 2. Signs *)

(** The values of the symbol: [0], [1] or [−1]. *)
Definition IsSign (u : Int) : Type := (u = 0) + ((u = 1) + (u = - 1)).

Example issign_neg_one : IsSign (- 1) := inr (inr idpath).

Lemma issign_mult (u v : Int) (hu : IsSign u) (hv : IsSign v) : IsSign (u * v).
Proof.
  destruct hu as [a | [a | a]], hv as [b | [b | b]]; rewrite a, b;
    first [exact (inl idpath) | exact (inr (inl idpath)) | exact (inr (inr idpath))].
Qed.

Lemma issign_npow_neg_one (n : nat) : IsSign (npow (- 1 : Int) n).
Proof.
  induction n as [| n IH]. 1: exact (inr (inl idpath)).
  change (IsSign (- 1 * npow (- 1 : Int) n)).
  exact (issign_mult _ _ (inr (inr idpath)) IH).
Qed.

(** * 3. The three values *)

Section Values.
  Context `{Funext} (p : Prime).

  Local Notation P := (int_of_nat (nat_of_prime p)).

  Local Notation IsSquare q := (merely {y : zmod P & y * y = q}).

  Lemma square_witness_iff (q : zmod P) : square_witness p q <-> IsSquare q.
  Proof.
    split.
    - intros [k [_ e]]. exact (tr (_; e)).
    - intro s. destruct (dec (square_witness p q)) as [w | nw]. 1: exact w.
      apply Empty_rec. strip_truncations. destruct s as [y e]. apply nw.
      pose (r := zmod_residue p (lt_zero_prime p) y). exists r.1. split. 1: exact r.2.
      exact (ap (fun z => z * z) (zmod_of_residue p (lt_zero_prime p) y) @ e).
  Qed.

  Lemma legendre_zmod_spec (q : zmod P)
    : ((q = 0) * (legendre_zmod p q = 0))
      + ((q <> 0) * IsSquare q * (legendre_zmod p q = 1))
      + ((q <> 0) * ~ IsSquare q * (legendre_zmod p q = - 1)).
  Proof.
    unfold legendre_zmod. pose proof (zmod_eqb_spec P q 0) as [t f].
    destruct (zmod_eqb P q 0).
    - left. left. exact (t idpath, idpath).
    - destruct (dec (square_witness p q)) as [w | nw].
      + left. right. exact (f idpath, fst (square_witness_iff q) w, idpath).
      + right. exact (f idpath, fun s => nw (snd (square_witness_iff q) s), idpath).
  Qed.

  Lemma legendre_periodic (a b : Int) (e : multiples_of P (a - b)) : legendre p a = legendre p b.
  Proof. exact (ap (legendre_zmod p) (snd (zmod_path_iff P a b) e)). Qed.

  Lemma legendre_zero_iff (a : Int) : legendre p a = 0 <-> multiples_of P a.
  Proof.
    unfold legendre.
    destruct (legendre_zmod_spec (zmod_class P a)) as [[[z l] | [[nz _] l]] | [[nz _] l]];
      rewrite l; split; intro h.
    - exact (fst (zmod_zero_iff P a) z).
    - reflexivity.
    - discriminate h.
    - elim (nz (snd (zmod_zero_iff P a) h)).
    - discriminate h.
    - elim (nz (snd (zmod_zero_iff P a) h)).
  Qed.

  Lemma legendre_one_iff (a : Int) (na : ~ multiples_of P a)
    : legendre p a = 1 <-> IsSquare (zmod_class P a).
  Proof.
    unfold legendre.
    destruct (legendre_zmod_spec (zmod_class P a)) as [[[z l] | [[nz s] l]] | [[nz ns] l]];
      rewrite l; split; intro h.
    - discriminate h.
    - elim (na (fst (zmod_zero_iff P a) z)).
    - exact s.
    - reflexivity.
    - discriminate h.
    - elim (ns h).
  Qed.

  Lemma legendre_neg_one_iff (a : Int) : legendre p a = - 1 <-> ~ IsSquare (zmod_class P a).
  Proof.
    unfold legendre.
    destruct (legendre_zmod_spec (zmod_class P a)) as [[[z l] | [[nz s] l]] | [[nz ns] l]];
      rewrite l; split; intro h.
    - discriminate h.
    - elim (h (tr (0; ring_mult_0_l 0 @ z^))).
    - discriminate h.
    - elim (h s).
    - exact ns.
    - reflexivity.
  Qed.

  Lemma issign_legendre (a : Int) : IsSign (legendre p a).
  Proof.
    destruct (legendre_zmod_spec (zmod_class P a)) as [[[_ l] | [_ l]] | [_ l]];
      unfold legendre; rewrite l; [exact (inl idpath) | exact (inr (inl idpath))
                                   | exact (inr (inr idpath))].
  Qed.

End Values.

