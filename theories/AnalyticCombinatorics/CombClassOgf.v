(** The ordinary generating function of a combinatorial class: the
    series [Σ_n Aₙ zⁿ] of its counts in a commutative ring ([comb_ogf]),
    with each count mapped by [of_nat], which carries sums over a range
    to sums ([of_nat_sum_range]). Isomorphic classes have the same
    series ([comb_ogf_iso]); the neutral class has [E(z) = 1]
    ([comb_ogf_neutral]) and the atomic class [Z(z) = z]
    ([comb_ogf_atom]); the sum has [B(z) + C(z)] ([comb_ogf_sum]) and the
    product [B(z)·C(z)] ([comb_ogf_prod]), on coefficients and, under
    [Funext], as equations of series.

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book-site PDF
    with headers dated 2008/10/3), chapter I: Definition I.4, p. 19, (7);
    [E(z) = 1] and [Z(z) = z], p. 24; (14) and (18), p. 23; the sum and
    product parts of Theorem I.1, p. 27 (pages rendered 2026-11-17).
    The counts are proved in [nat] ([CombClass]) and mapped to the ring.
    docs/hints/30-analytic-combinatorics.md, Combinatorial classes (a),
    lemmas 3, 5–7, gives the route.

    Contents:
    1. Sums of natural numbers in a semiring
    2. Generating functions
    3. Examples

    Layer: AnalyticCombinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Int.
From Quince.Hierarchy Require Import Notations Ring RangeSum OrderedRing.
From Quince.Numbers Require Import Nat Int.
From Quince.AnalyticCombinatorics Require Import FormalPowerSeries CombClass.

Local Open Scope hierarchy_scope.

#[local] Existing Instance issemiring_isring.

(** * 1. Sums of natural numbers in a semiring *)

(** [of_nat] carries a sum over a range to the sum of the images. *)
Lemma of_nat_sum_range {R : Type} `{IsSemiRing R} (f : nat -> nat) (n : nat)
  : of_nat (sum_range f n) = sum_range (fun k => of_nat (f k) : R) n.
Proof.
  induction n as [| n IH].
  - reflexivity.
  - exact (of_nat_add _ _ @ ap (fun w => w + _) IH).
Qed.

(** * 2. Generating functions *)

Section Ogf.

  Context {R : Type} `{IsCommutativeRing R}.

  Local Notation c := fps_coef.

  (** Definition I.4, (7): [A(z) = Σ_n Aₙ zⁿ]. *)
  Definition comb_ogf {A : Type} (size : A -> nat) `{IsCombClass A size} : fps R
    := Build_fps (fun n => of_nat (comb_count size n)).

  Lemma comb_ogf_iso {A B : Type} {sA : A -> nat} {sB : B -> nat}
    `{IsCombClass A sA} `{IsCombClass B sB} (e : CombIso sA sB) (n : nat)
    : c (comb_ogf sA) n = c (comb_ogf sB) n.
  Proof. exact (ap of_nat (comb_count_iso e n)). Qed.

  (** The neutral class has [E(z) = 1]. *)
  Lemma comb_ogf_neutral (n : nat) : c (comb_ogf (comb_point 0)) n = c 1 n.
  Proof.
    unfold comb_ogf; simpl. rewrite comb_count_point.
    destruct n as [| n].
    - exact of_nat_one.
    - reflexivity.
  Qed.

  (** The atomic class has [Z(z) = z]. *)
  Lemma comb_ogf_atom (n : nat) : c (comb_ogf (comb_point 1)) n = c fps_var n.
  Proof.
    unfold comb_ogf; simpl. rewrite comb_count_point.
    destruct n as [| [| n]].
    - reflexivity.
    - exact of_nat_one.
    - reflexivity.
  Qed.

  (** (15)–(18): [A(z) = B(z) + C(z)]. *)
  Lemma comb_ogf_sum {A B : Type} (sA : A -> nat) (sB : B -> nat)
    `{IsCombClass A sA} `{IsCombClass B sB} (n : nat)
    : c (comb_ogf (comb_sum_size sA sB)) n = c (comb_ogf sA + comb_ogf sB) n.
  Proof. exact (ap of_nat (comb_count_sum sA sB n) @ of_nat_add _ _). Qed.

  (** (14): [A(z) = B(z)·C(z)]. *)
  Lemma comb_ogf_prod {A B : Type} (sA : A -> nat) (sB : B -> nat)
    `{IsCombClass A sA} `{IsCombClass B sB} (n : nat)
    : c (comb_ogf (comb_prod_size sA sB)) n = c (comb_ogf sA * comb_ogf sB) n.
  Proof.
    refine (ap of_nat (comb_count_prod sA sB n) @ of_nat_sum_range _ _ @ _).
    apply sum_range_ext. intros k _.
    exact (of_nat_mul _ _).
  Qed.

  (** The same as equations of series. *)
  Lemma comb_ogf_sum_eq `{Funext} {A B : Type} (sA : A -> nat) (sB : B -> nat)
    `{IsCombClass A sA} `{IsCombClass B sB}
    : comb_ogf (comb_sum_size sA sB) = comb_ogf sA + comb_ogf sB.
  Proof. apply fps_path. exact (comb_ogf_sum sA sB). Qed.

  Lemma comb_ogf_prod_eq `{Funext} {A B : Type} (sA : A -> nat) (sB : B -> nat)
    `{IsCombClass A sA} `{IsCombClass B sB}
    : comb_ogf (comb_prod_size sA sB) = comb_ogf sA * comb_ogf sB.
  Proof. apply fps_path. exact (comb_ogf_prod sA sB). Qed.

End Ogf.


(** * 3. Examples *)

(** The series of [Z × Z] over the integers has [1] at [z²]. *)
Example comb_ogf_atom_pair
  : fps_coef (comb_ogf (R := Int) (comb_prod_size (comb_point 1) (comb_point 1))) 2 = 1
  := idpath.
