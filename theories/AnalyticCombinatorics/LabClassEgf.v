(** The exponential generating function of a labelled class, over a
    decidable field of characteristic zero: the series with
    [[zⁿ] A = Aₙ / n!] ([lab_egf]). Since [n!] is not [0]
    ([of_nat_factorial_neq_zero]), the counts are read back as
    [Aₙ = n! · [zⁿ] A] ([lab_egf_coef]), and a series with
    [n! · [zⁿ] f = Aₙ] for every [n] is the class's
    ([lab_egf_unique]). The neutral class has [E(z) = 1]
    ([lab_egf_neutral]), the atomic class [Z(z) = z] ([lab_egf_atom]),
    the sum the sum of series ([lab_egf_sum]); urns have [U(z) = exp z]
    ([lab_egf_urn]) and permutations [P(z) = 1/(1 − z)], the geometric
    series ([lab_egf_perm]); on coefficients, and under [Funext] as
    equations of series.

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book-site PDF
    with headers dated 2008/10/3), chapter II: Definition II.2 with (1),
    p. 97; [Aₙ = n! · [zⁿ]A(z)], [E(z) = 1] and [Z(z) = z], p. 98;
    Examples II.2 and II.3, pp. 98–99, [P(z) = 1/(1 − z)] and
    [U(z) = exp(z)] (pages rendered 2026-11-17). The book's [1/(1 − z)]
    is the geometric series [fps_geom], and [exp] is [FpsExp.fps_exp];
    [n!] is [of_nat] of [Combinatorics/Factorial]'s [factorial], equal to
    [FpsExp]'s product [1 · 2 ⋯ n] ([of_nat_factorial]).
    docs/hints/30-analytic-combinatorics.md, Combinatorial classes (b),
    lemmas 2, 3 and 11, gives the route.

    Contents:
    1. Factorials in the field
    2. The exponential generating function
    3. Neutral, atom, sum, urns and permutations
    4. Examples over the rationals

    Layer: AnalyticCombinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.Bool Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Monoid Ring Field RangeSum OrderedRing
  CRingTactic.
From Quince.Numbers Require Import Int Rationals RationalsField.
From Quince.Algebra Require Import RationalsToField.
From Quince.Combinatorics Require Import Factorial.
From Quince.AnalyticCombinatorics Require Import FormalPowerSeries FpsExp LabClass.

Local Open Scope hierarchy_scope.

#[local] Existing Instance issemiring_isring.

(** * 1. Factorials in the field *)

(** [n!] is a successor. *)
Lemma factorial_succ_pred (n : nat) : {m : nat & factorial n = S m}.
Proof.
  induction n as [| n [m p]].
  - exact (0%nat; idpath).
  - exact ((m + n * S m)%nat; ap (nat_mul (S n)) p).
Defined. (* data: the predecessor [m] *)

Section Factorials.

  Context {F : Type} `{IsDecField F} `{!IsCharZero F}.

  Lemma of_nat_factorial_neq_zero (n : nat) : of_nat (factorial n) <> (0 : F).
  Proof.
    destruct (factorial_succ_pred n) as [m p]. rewrite p. exact (char_zero m).
  Qed.

  (** [n!] in [F] is the product [1 · 2 ⋯ n]. *)
  Lemma of_nat_factorial (n : nat)
    : of_nat (factorial n) = prod_range (fun i => of_nat (S i)) n :> F.
  Proof.
    induction n as [| n IH].
    - exact of_nat_one.
    - refine (of_nat_mul (S n) (factorial n) @ _).
      rewrite IH. change (of_nat (S n) * prod_range (fun i => of_nat (S i)) n
                          = prod_range (fun i => of_nat (S i)) n * of_nat (S n) :> F).
      cring_paths.
  Qed.

End Factorials.

(** * 2. The exponential generating function *)

Section Egf.

  Context {F : Type} `{IsDecField F} `{!IsCharZero F}.

  Local Notation c := fps_coef.

  (** Definition II.2, (1): [A(z) = Σ_n Aₙ zⁿ/n!]. *)
  Definition lab_egf (G : Type -> Type) `{IsLabClass G} : fps F
    := Build_fps (fun n => / of_nat (factorial n) * of_nat (lab_count G n)).

  (** p. 98: [Aₙ = n! · [zⁿ] A(z)]. *)
  Lemma lab_egf_coef (G : Type -> Type) `{IsLabClass G} (n : nat)
    : of_nat (factorial n) * c (lab_egf G) n = of_nat (lab_count G n).
  Proof.
    change (of_nat (factorial n) * (/ of_nat (factorial n) * of_nat (lab_count G n))
            = of_nat (lab_count G n) :> F).
    set (x := of_nat (factorial n) : F). set (y := of_nat (lab_count G n) : F).
    transitivity (x * / x * y).
    - cring_paths.
    - unfold x. rewrite (decfield_mult_inv _ (of_nat_factorial_neq_zero n)).
      exact (monoid_unit_l _).
  Qed.

  (** A series with [n! · [zⁿ] f = Aₙ] is the egf. *)
  Lemma lab_egf_unique (G : Type -> Type) `{IsLabClass G} (f : fps F)
    (h : forall n, of_nat (factorial n) * c f n = of_nat (lab_count G n)) (n : nat)
    : c (lab_egf G) n = c f n.
  Proof.
    change (/ of_nat (factorial n) * of_nat (lab_count G n) = c f n).
    rewrite <- (h n).
    set (x := of_nat (factorial n) : F). set (y := c f n).
    transitivity (x * / x * y).
    - cring_paths.
    - unfold x. rewrite (decfield_mult_inv _ (of_nat_factorial_neq_zero n)).
      exact (monoid_unit_l _).
  Qed.

End Egf.

(** * 3. Neutral, atom, sum, urns and permutations *)

Section Classes.

  Context {F : Type} `{IsDecField F} `{!IsCharZero F}.

  Local Notation c := fps_coef.

  (** [E(z) = 1]. *)
  Lemma lab_egf_neutral (n : nat) : c (lab_egf lab_neutral) n = c (1 : fps F) n.
  Proof.
    apply lab_egf_unique. intro m. unfold lab_neutral. rewrite lab_count_point.
    destruct m as [| m]; simpl.
    - exact (monoid_unit_r _).
    - change (of_nat (factorial (S m)) * 0 = (0 : F)). cring_paths.
  Qed.

  (** [Z(z) = z]. *)
  Lemma lab_egf_atom (n : nat) : c (lab_egf lab_atom) n = c (fps_var : fps F) n.
  Proof.
    apply lab_egf_unique. intro m. unfold lab_atom. rewrite lab_count_point.
    destruct m as [| [| m]]; simpl.
    - change (of_nat 1 * 0 = (0 : F)). cring_paths.
    - exact (monoid_unit_r _).
    - change (of_nat (factorial (S (S m))) * 0 = (0 : F)). cring_paths.
  Qed.

  (** The sum of classes has the sum of series. *)
  Lemma lab_egf_sum (G K : Type -> Type) `{IsLabClass G} `{IsLabClass K} (n : nat)
    : c (lab_egf (lab_sum G K)) n = c (lab_egf G + lab_egf K : fps F) n.
  Proof.
    change (/ of_nat (factorial n) * of_nat (lab_count (lab_sum G K) n)
            = / of_nat (factorial n) * of_nat (lab_count G n)
              + / of_nat (factorial n) * of_nat (lab_count K n) :> F).
    rewrite lab_count_sum, of_nat_add. cring_paths.
  Qed.

  (** Example II.3: [U(z) = exp z]. *)
  Lemma lab_egf_urn (n : nat) : c (lab_egf lab_urn) n = c (fps_exp : fps F) n.
  Proof.
    apply lab_egf_unique. intro m.
    rewrite of_nat_factorial, fps_exp_coef_factorial. exact of_nat_one^.
  Qed.

  (** Example II.2: [P(z) = Σ_n n! zⁿ/n! = 1/(1 − z)]. *)
  Lemma lab_egf_perm `{Funext} (n : nat) : c (lab_egf lab_perm) n = c (fps_geom : fps F) n.
  Proof.
    apply lab_egf_unique. intro m. rewrite lab_count_perm. exact (monoid_unit_r _).
  Qed.

  (** The same as equations of series. *)
  Lemma lab_egf_urn_eq `{Funext} : lab_egf lab_urn = (fps_exp : fps F).
  Proof. apply fps_path. exact lab_egf_urn. Qed.

  Lemma lab_egf_perm_eq `{Funext} : lab_egf lab_perm = (fps_geom : fps F).
  Proof. apply fps_path. exact lab_egf_perm. Qed.

  Lemma lab_egf_sum_eq `{Funext} (G K : Type -> Type) `{IsLabClass G} `{IsLabClass K}
    : lab_egf (lab_sum G K) = (lab_egf G + lab_egf K : fps F).
  Proof. apply fps_path. exact (lab_egf_sum G K). Qed.

End Classes.

(** * 4. Examples over the rationals *)

(** [[z²] (Z + U) = 1/2!]. *)
Example lab_egf_atom_urn_2
  : Q_eqb (fps_coef (lab_egf (F := Q) (lab_sum lab_atom lab_urn)) 2) (frac 1 2 tt) = true
  := idpath.

(** [[z¹] (Z + U) = 2/1!]. *)
Example lab_egf_atom_urn_1
  : Q_eqb (fps_coef (lab_egf (F := Q) (lab_sum lab_atom lab_urn)) 1) (frac 2 1 tt) = true
  := idpath.
