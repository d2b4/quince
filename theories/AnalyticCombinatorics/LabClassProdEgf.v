(** The exponential generating function of a labelled product. Over a
    decidable field of characteristic zero, [C(n, k) · k! · (n − k)! = n!]
    for [k ≤ n] ([of_nat_choose_factorial]), so the coefficients of a
    product of series, scaled by factorials, are the binomial
    convolution (2) of the scaled coefficients of the factors
    ([fps_mult_binomial_conv]). With the count (7) of the labelled
    product this gives [A(z) = B(z) · C(z)] for [A = B ⋆ C]
    ([lab_egf_prod], [lab_egf_prod_eq]).

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book-site PDF
    with headers dated 2008/10/3), chapter II: the binomial convolution
    (2) and the remark after it, [aₙ/n! = Σ_k (b_k/k!)·(c_(n−k)/(n−k)!)]
    with [C(n, k) = n!/(k!(n − k)!)], p. 100; and the implication
    [A = B ⋆ C ⟹ A(z) = B(z) · C(z)], p. 102 (pages rendered
    2026-11-17). docs/hints/30-analytic-combinatorics.md, Combinatorial
    classes (b), lemmas 6 and 7, gives the route; lemma 6 is stated here
    in the field rather than in [nat].

    Contents:
    1. Binomial coefficients and factorials in the field
    2. The binomial convolution
    3. The labelled product
    4. Examples over the rationals

    Layer: AnalyticCombinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.Bool Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Ring Field RangeSum OrderedRing
  CRingTactic.
From Quince.Numbers Require Import Int Rationals RationalsField.
From Quince.Algebra Require Import RationalsToField.
From Quince.Combinatorics Require Import Factorial BinomialCoefficient.
From Quince.AnalyticCombinatorics Require Import FormalPowerSeries CombClassOgf LabClass
  LabClassEgf LabClassProd.

Local Open Scope hierarchy_scope.

#[local] Existing Instance issemiring_isring.

(** * 1. Binomial coefficients and factorials in the field *)

Section Choose.

  Context {F : Type} `{IsDecField F} `{!IsCharZero F}.

  (** [C(n, k) · k! · (n − k)! = n!] for [k ≤ n]. *)
  Lemma of_nat_choose_factorial (n k : nat) (hk : (k <= n)%nat)
    : of_nat (nat_choose n k) * (of_nat (factorial k) * of_nat (factorial (n - k)))
      = of_nat (factorial n) :> F.
  Proof.
    revert k hk. induction n as [| n IH]; intros [| m] hk.
    - change (of_nat 1 * (of_nat 1 * of_nat 1) = of_nat 1 :> F). rewrite of_nat_one.
      cring_paths.
    - elim (not_lt_zero_r _ hk).
    - change (of_nat 1 * (of_nat 1 * of_nat (factorial (S n))) = of_nat (factorial (S n)) :> F).
      rewrite of_nat_one. cring_paths.
    - change (of_nat (nat_choose n m + nat_choose n (S m))
              * (of_nat (S m * factorial m) * of_nat (factorial (n - m)))
              = of_nat (S n * factorial n) :> F).
      pose proof (IH m (leq_pred' hk)) as a.
      rewrite !of_nat_mul, of_nat_add.
      destruct (dec (m = n)) as [p | np].
      + destruct p. rewrite (nat_choose_lt m (S m) _). change (of_nat 0) with (0 : F).
        refine (_ @ ap (fun x => of_nat (S m) * x) a). cring_paths.
      + assert (lt : (m < n)%nat).
        { destruct (fst neq_iff_lt_or_gt np) as [l | g]; [exact l |].
          elim (lt_irrefl _ (lt_lt_leq_trans g (leq_pred' hk))). }
        pose proof (IH (S m) lt) as b.
        pose proof (nat_factorial_pred (n - m) (equiv_lt_lt_sub _ _ lt)) as f.
        rewrite <- nat_sub_succ_r in f.
        change (factorial (S m)) with (S m * factorial m)%nat in b.
        rewrite of_nat_mul in b.
        refine (_ @ ap011 (fun x y => of_nat (S m) * x + of_nat (n - m) * y) a b @ _).
        * rewrite f, of_nat_mul. cring_paths.
        * pose proof (ap S (nat_add_sub_r_cancel (leq_pred' hk))) as s.
          change ((S m + (n - m))%nat = S n) in s.
          rewrite <- s, of_nat_add. cring_paths.
  Qed.

End Choose.

(** * 2. The binomial convolution *)

Section Conv.

  Context {F : Type} `{IsDecField F} `{!IsCharZero F}.

  Local Notation c := fps_coef.

  (** (2): with [aₙ = n! [zⁿ] a], [b_k = k! [z^k] b] and
      [c_k = k! [z^k] c], [a = b · c] gives
      [aₙ = Σ_(k ≤ n) C(n, k) b_k c_(n−k)]. *)
  Lemma fps_mult_binomial_conv (f g : fps F) (n : nat)
    : of_nat (factorial n) * c (f * g) n
      = sum_range (fun k => of_nat (nat_choose n k)
                            * ((of_nat (factorial k) * c f k)
                               * (of_nat (factorial (n - k)) * c g (n - k)))) (S n).
  Proof.
    rewrite fps_coef_mult, sum_range_mult_l. apply sum_range_ext. intros k hk.
    rewrite <- (of_nat_choose_factorial n k (leq_pred' hk)). cring_paths.
  Qed.

End Conv.

(** * 3. The labelled product *)

Section Prod.

  Context `{Funext} {F : Type} `{IsDecField F} `{!IsCharZero F}.

  Local Notation c := fps_coef.

  (** p. 102: [A = B ⋆ C ⟹ A(z) = B(z) · C(z)]. *)
  Lemma lab_egf_prod (G K : Type -> Type) `{IsLabClass G} `{IsLabClass K} (n : nat)
    : c (lab_egf (lab_prod G K)) n = c (lab_egf G * lab_egf K : fps F) n.
  Proof.
    apply lab_egf_unique. intro m.
    rewrite fps_mult_binomial_conv, lab_count_prod, of_nat_sum_range.
    apply sum_range_ext. intros k _.
    rewrite !lab_egf_coef, !of_nat_mul. reflexivity.
  Qed.

  Lemma lab_egf_prod_eq (G K : Type -> Type) `{IsLabClass G} `{IsLabClass K}
    : lab_egf (lab_prod G K) = (lab_egf G * lab_egf K : fps F).
  Proof. apply fps_path. exact (lab_egf_prod G K). Qed.

End Prod.

(** * 4. Examples over the rationals *)

(** [[z²] (Z ⋆ Z) = 2/2! = 1], the coefficient of [z · z]. *)
Example lab_egf_atom_atom_2 `{Funext}
  : Q_eqb (fps_coef (lab_egf (F := Q) (lab_prod lab_atom lab_atom)) 2) (frac 1 1 tt) = true
  := idpath.

(** [[z³] (Z ⋆ U) = 3/3! = 1/2], the coefficient of [z · exp z]. *)
Example lab_egf_atom_urn_3 `{Funext}
  : Q_eqb (fps_coef (lab_egf (F := Q) (lab_prod lab_atom lab_urn)) 3) (frac 1 2 tt) = true
  := idpath.
