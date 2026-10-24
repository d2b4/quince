(** The variance of a real function under a finitely supported mass
    function, [E[(f - E f)²]], and the total variance of a list of such
    pairs. The variance is non-negative, equals [E[f²] - (E f)²] and so
    is at most [E[f²]]; it vanishes under return, is unchanged by adding
    a constant and scales by [c²] under multiplication by [c]. Under a
    map it is the variance of the composite, and under a bind it obeys
    the law of total variance, [Var = E[Var | a] + Var(E[· | a])]. The total
    variance of a list of mass functions and functions is the sum of the
    second moments less the sum of the squared means, at most the sum of
    the second moments.

    Re-proved from FormalML CertRL/pmf_monad ([variance], [variance_eq],
    [variance_le_expt_value_sqr], [total_variance], [list_sum_sqr_pos],
    [total_variance_eq_sum], [total_variance_le_expt_sqr]; the module
    names no author; IBM's FormalML project).
    Changes: restated: the total variance over one list of pairs of a
    mass function and a function, rather than two lists zipped; the
    variance under return, a shift, a scaling, a map and a bind (the
    law of total variance) added (original).

    Contents:
    1. Variance
    2. Total variance

    Layer: MDP.
    Dependencies: Pmf, PmfFunctor, PmfExpectation, PmfSeries; Combinatorics ListSum,
    ListSumMap; Numbers Linarith; Reals Axioms, Derived, Ring, Order,
    Inequalities; Hierarchy Operations, Notations, Orders, List; HoTT
    Basics, Types.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List ListTheory Operations Notations
  Orders.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Numbers Require Import Linarith.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.MDP Require Import Pmf PmfFunctor PmfExpectation PmfSeries.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Variance *)

Definition pmf_variance {A : Type} (p : Pmf A) (f : A -> R) : R
  := pmf_expect p (fun a => (f a - pmf_expect p f) * (f a - pmf_expect p f)).

Example pmf_variance_ret_compute (a : nat) (f : nat -> R)
  : pmf_variance (pmf_ret a) f = (f a - (f a * 1 + 0)) * (f a - (f a * 1 + 0)) * 1 + 0
  := idpath.

Section Variance.

  Context {A : Type} (p : Pmf A).

  Lemma pmf_variance_nonneg (f : A -> R) : 0 ≤ pmf_variance p f.
  Proof. apply pmf_expect_nonneg. intro a. exact (Rle_0_sqr _). Qed.

  Lemma pmf_variance_ext (f g : A -> R) (h : forall a, f a = g a)
    : pmf_variance p f = pmf_variance p g.
  Proof.
    unfold pmf_variance. rewrite (pmf_expect_ext p f g h).
    apply pmf_expect_ext. intro a. rewrite h. reflexivity.
  Qed.

  Theorem pmf_variance_eq (f : A -> R)
    : pmf_variance p f
      = pmf_expect p (fun a => f a * f a) - pmf_expect p f * pmf_expect p f.
  Proof.
    unfold pmf_variance. set (m := pmf_expect p f).
    rewrite (pmf_expect_ext p (fun a => (f a - m) * (f a - m))
               (fun a => f a * f a + (m * m - (m + m) * f a)) (fun a => ltac:(ring_paths))).
    rewrite pmf_expect_plus, pmf_expect_minus, pmf_expect_const, pmf_expect_scal.
    change (pmf_expect p f) with m. ring_paths.
  Qed.

  Corollary pmf_variance_le_second_moment (f : A -> R)
    : pmf_variance p f ≤ pmf_expect p (fun a => f a * f a).
  Proof.
    rewrite pmf_variance_eq. pose proof (Rle_0_sqr (pmf_expect p f)). linarith.
  Qed.

  Lemma pmf_variance_shift (f : A -> R) (d : R)
    : pmf_variance p (fun a => f a + d) = pmf_variance p f.
  Proof.
    unfold pmf_variance. rewrite pmf_expect_plus, pmf_expect_const.
    apply pmf_expect_ext. intro a. ring_paths.
  Qed.

  Lemma pmf_variance_scal (c : R) (f : A -> R)
    : pmf_variance p (fun a => c * f a) = c * c * pmf_variance p f.
  Proof.
    unfold pmf_variance. refine (_ @ (pmf_expect_scal p (c * c)
      (fun a => (f a - pmf_expect p f) * (f a - pmf_expect p f)))).
    apply pmf_expect_ext. intro a. rewrite pmf_expect_scal. ring_paths.
  Qed.

End Variance.

Theorem pmf_variance_ret {A : Type} (a : A) (f : A -> R) : pmf_variance (pmf_ret a) f = 0.
Proof. unfold pmf_variance. rewrite !pmf_expect_ret. ring_paths. Qed.

Theorem pmf_variance_map {A B : Type} (h : A -> B) (p : Pmf A) (f : B -> R)
  : pmf_variance (pmf_map h p) f = pmf_variance p (fun a => f (h a)).
Proof. unfold pmf_variance. rewrite !pmf_expect_map. reflexivity. Qed.

(** The law of total variance. *)
Theorem pmf_variance_bind {A B : Type} (p : Pmf A) (k : A -> Pmf B) (f : B -> R)
  : pmf_variance (pmf_bind p k) f
    = pmf_expect p (fun a => pmf_variance (k a) f)
      + pmf_variance p (fun a => pmf_expect (k a) f).
Proof.
  rewrite !pmf_variance_eq, !pmf_expect_bind.
  rewrite (pmf_expect_ext p (fun a => pmf_variance (k a) f)
    (fun a => pmf_expect (k a) (fun b => f b * f b) - pmf_expect (k a) f * pmf_expect (k a) f)
    (fun a => pmf_variance_eq (k a) f)).
  rewrite pmf_expect_minus. ring_paths.
Qed.

(** * 2. Total variance *)

Definition pmf_total_variance {A : Type} (l : list (Pmf A * (A -> R))) : R
  := list_sum (list_map (fun pf => pmf_variance (fst pf) (snd pf)) l).

Example pmf_total_variance_nil (A : Type) : pmf_total_variance (A := A) nil = 0 := idpath.

Theorem pmf_total_variance_eq {A : Type} (l : list (Pmf A * (A -> R)))
  : pmf_total_variance l
    = list_sum (list_map (fun pf => pmf_expect (fst pf) (fun a => snd pf a * snd pf a)) l)
      - list_sum (list_map (fun pf => pmf_expect (fst pf) (snd pf)
                                      * pmf_expect (fst pf) (snd pf)) l).
Proof.
  unfold pmf_total_variance.
  induction l as [| pf l IH]; [cbn; ring_paths |].
  change (pmf_variance (fst pf) (snd pf) + list_sum (list_map (fun pf => pmf_variance (fst pf) (snd pf)) l)
    = (pmf_expect (fst pf) (fun a => snd pf a * snd pf a)
       + list_sum (list_map (fun pf => pmf_expect (fst pf) (fun a => snd pf a * snd pf a)) l))
      - (pmf_expect (fst pf) (snd pf) * pmf_expect (fst pf) (snd pf)
         + list_sum (list_map (fun pf => pmf_expect (fst pf) (snd pf)
                                         * pmf_expect (fst pf) (snd pf)) l))).
  rewrite IH, pmf_variance_eq. ring_paths.
Qed.

Corollary pmf_total_variance_le {A : Type} (l : list (Pmf A * (A -> R)))
  : pmf_total_variance l
    ≤ list_sum (list_map (fun pf => pmf_expect (fst pf) (fun a => snd pf a * snd pf a)) l).
Proof.
  rewrite pmf_total_variance_eq.
  assert (h : 0 ≤ list_sum (list_map (fun pf => pmf_expect (fst pf) (snd pf)
                                                * pmf_expect (fst pf) (snd pf)) l))
    by exact (list_sum_map_nonneg _ l (fun pf _ => Rle_0_sqr (pmf_expect (fst pf) (snd pf)))).
  linarith.
Qed.
