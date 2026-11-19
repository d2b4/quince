(** The sums of the powers of power series in several variables. If
    the series of [g_1, …, g_N] converge absolutely at [x], with sums
    [u_1, …, u_N], then the series of [g^β = g_1^(β_1) ⋯ g_N^(β_N)]
    converges absolutely at [x] with sum [u^β] ([mhom_mpower_sum]).
    By induction from the unit family, whose series sums to [1]
    ([mps_sum_mone]), with the sum of a product from
    [MultiCauchyProduct.mps_mult_sum] at each step.

    Original, written in docs/hints/05-analysis.md, Power series (d),
    lemma 6 ([mhom_mpower_sum]); T. Gantumur, MATH 580 Lecture Notes 2:
    The Cauchy-Kovalevskaya theorem (2011), pp. 5 and 7, uses it without
    a statement.

    Contents:
    1. Monomials and the unit family
    2. Powers of one series
    3. Products of powers

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets FinSnoc.
From Quince.Reals Require Import Axioms Derived Abs Pow Sum.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Analysis Require Import Sequences Series MultiIndex MultiPowerSeries
  MultiCauchyProduct MultiPower MultiDelta.
Local Open Scope hierarchy_scope.

(** * 1. Monomials and the unit family *)

Lemma mdelta_sym {n : nat} : forall (β γ : Fin n -> nat), mdelta β γ = mdelta γ β.
Proof.
  induction n as [| n IH]; intros β γ.
  - reflexivity.
  - rewrite !mdelta_succ, IH.
    destruct (dec (β (inr tt) = γ (inr tt))) as [e | ne];
      destruct (dec (γ (inr tt) = β (inr tt))) as [e2 | ne2];
      [reflexivity | destruct (ne2 e^) | destruct (ne e2^) | reflexivity].
Qed.

Lemma mdeg_zero (n : nat) : mdeg (fun _ : Fin n => 0%nat) = 0%nat.
Proof.
  induction n as [| n IH]; [reflexivity |].
  change (mdeg (fun _ : Fin n => 0%nat) + 0 = 0)%nat. rewrite IH. reflexivity.
Qed.

Lemma mpow_zero `{ua : Univalence} {n : nat} (x : Fin n -> R) : mpow x (fun _ => 0%nat) = 1.
Proof.
  induction n as [| n IH]; [reflexivity |].
  rewrite mpow_succ. change (mpow (fun i => x (inl i)) (fun _ => 0%nat) * 1 = 1).
  rewrite IH. cring_paths.
Qed.

(** The series of the monomial [x^β] is [x^β] in degree [|β|] and [0]
    in every other degree. *)
Lemma mhom_mdelta `{ua : Univalence} {n : nat} (β : Fin n -> nat) (d : nat) (x : Fin n -> R)
  : mhom (mdelta β) d x = if dec (mdeg β = d) then mpow x β else 0.
Proof.
  unfold mhom. rewrite <- msum_mdelta.
  - apply msum_ext; intros α _. rewrite mdelta_sym. cring_paths.
  - intros α α' h. apply prod_fin_ext; intros i. rewrite h. reflexivity.
Qed.

Lemma mhom_mone `{ua : Univalence} {n : nat} (d : nat) (x : Fin n -> R)
  : mhom mone d x = if dec (0 = d)%nat then 1 else 0.
Proof.
  transitivity (mhom (mdelta (fun _ => 0%nat)) d x).
  - apply msum_ext; intros α _. rewrite mone_mdelta. reflexivity.
  - rewrite mhom_mdelta, mpow_zero, mdeg_zero. reflexivity.
Qed.

Lemma infinite_sum_first `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : R) : infinite_sum (fun d => if dec (0 = d)%nat then c else 0) c.
Proof.
  refine (Un_cv_ext (fun _ => c) _ _ (fun m => _) (Un_cv_const c)).
  rewrite sum_f_R0_single. destruct (dec (0 <= m)%nat) as [_ | nl];
    [reflexivity | destruct (nl (leq_zero_l _))].
Qed.

(** The constant series [1] sums to [1], absolutely. *)
Lemma mps_sum_mone `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (x : Fin n -> R) : mps_sum mone x 1.
Proof. exact (infinite_sum_ext _ _ _ (fun d => (mhom_mone d x)^) (infinite_sum_first 1)). Qed.

Lemma mps_sum_mone_abs `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (x : Fin n -> R)
  : infinite_sum (fun d => mhom (fun α => Rabs (mone α)) d (fun i => Rabs (x i))) 1.
Proof.
  refine (infinite_sum_ext _ _ _ (fun d => _) (mps_sum_mone (fun i => Rabs (x i)))).
  apply msum_ext; intros α _. unfold mone.
  destruct (dec (mdeg α = 0%nat)); [rewrite Rabs_R1 | rewrite Rabs_R0]; reflexivity.
Qed.

(** * 2. Powers of one series *)

Section Pow.

  Context {n : nat} (a : (Fin n -> nat) -> R) (x : Fin n -> R) (U A' : R).

  (** [a^k] sums to [U^k], absolutely. *)
  Lemma mps_pow_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (hU : mps_sum a x U)
      (hA' : infinite_sum (fun d => mhom (fun α => Rabs (a α)) d (fun i => Rabs (x i))) A')
      (k : nat)
    : mps_sum (mps_pow a k) x (pow U k)
      * {s : R & infinite_sum (fun d => mhom (fun α => Rabs (mps_pow a k α)) d
                                         (fun i => Rabs (x i))) s}.
  Proof.
    induction k as [| k [IH [s hs]]].
    - exact (mps_sum_mone x, (1; mps_sum_mone_abs x)).
    - split.
      + exact (mps_mult_sum a (mps_pow a k) x A' hA' U (pow U k) hU IH).
      + exact (pr1 (mps_mult_abs_cv a (mps_pow a k) x A' s hA' hs);
               fst (pr2 (mps_mult_abs_cv a (mps_pow a k) x A' s hA' hs))).
  Qed.

End Pow.

(** * 3. Products of powers *)

(** [g^β] sums to [u^β], absolutely, when each [g_i] sums to [u_i]
    absolutely. *)
Theorem mhom_mpower_sum `{lem : ExcludedMiddle} `{ua : Univalence}
    (N : nat) {n : nat} (x : Fin n -> R)
  : forall (g : Fin N -> (Fin n -> nat) -> R) (u : Fin N -> R),
    (forall i, mps_sum (g i) x (u i))
    -> (forall i, {s : R & infinite_sum (fun d => mhom (fun α => Rabs (g i α)) d
                                                    (fun j => Rabs (x j))) s})
    -> forall β, mps_sum (mps_mpower N g β) x (mpow u β)
                 * {s : R & infinite_sum (fun d => mhom (fun α => Rabs (mps_mpower N g β α)) d
                                                    (fun j => Rabs (x j))) s}.
Proof.
  induction N as [| N IH]; intros g u hu hg β.
  - exact (mps_sum_mone x, (1; mps_sum_mone_abs x)).
  - destruct (IH (fun i => g (inl i)) (fun i => u (inl i)) (fun i => hu (inl i))
                 (fun i => hg (inl i)) (fun i => β (inl i))) as [h1 [s1 hs1]].
    destruct (hg (inr tt)) as [A' hA'].
    destruct (mps_pow_sum (g (inr tt)) x (u (inr tt)) A' (hu (inr tt)) hA' (β (inr tt)))
      as [h2 [s2 hs2]].
    split.
    + exact (mps_mult_sum _ _ x s1 hs1 _ _ h1 h2).
    + exact (pr1 (mps_mult_abs_cv _ _ x s1 s2 hs1 hs2);
             fst (pr2 (mps_mult_abs_cv _ _ x s1 s2 hs1 hs2))).
Qed.

(** [g^0] is the unit family: its series sums to [1]. *)
Example mhom_mpower_sum_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (g : Fin 1 -> (Fin n -> nat) -> R) (x : Fin n -> R)
  : mps_sum (mps_mpower 0 (fun i => g (inl i)) (fun _ => 0%nat)) x 1
  := mps_sum_mone x.
