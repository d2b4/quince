(** Termwise partial derivatives of power series in several
    variables. The family [∂_i a] has [(∂_i a)_α = (α_i + 1) a_(α + e_i)]
    ([mps_deriv]), defined by recursion on the number of variables so
    that no equality test on [Fin n] is needed: for the last variable
    it is [(k + 1) a_(α', k + 1)], and for an earlier one it is the
    derivative of the family [α' ↦ a_(α', k)]. Along the coordinate line
    [t ↦ y + t e_i] ([mline], the line of [PartialIncrement.rpartial])
    the part of degree [d + 1] of [a] has derivative at [0] the part of
    degree [d] of [∂_i a] at [y] ([mhom_deriv]); the part of degree [0]
    is constant ([mhom_deg0]). This is the finite algebra under
    [MultiPartial.v].

    Original, following Lebl, Tasty Bits of Several Complex Variables,
    version 4.4, Exercise 1.2.1, p. 21 (the term-by-term derivative of a
    power series), and docs/hints/05-analysis.md (Power series (d), form
    G1, route step 1).

    Contents:
    1. The coordinate line
    2. The derivative family
    3. The derivative of one degree part

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets FinSnoc CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Pow Sum Archimedean.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import FreeModule.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Derivatives ChainRule PowerSeriesTerms TaylorPoly MultiIndex MultiPowerSeries
  MultiPolydisc MultiCauchyProduct.
Local Open Scope hierarchy_scope.

(** * 1. The coordinate line *)

(** [y + t e_i]; by [idpath] it is the point of [rpartial]. *)
Definition mline {n : nat} (y : Fin n -> R) (i : Fin n) (t : R) : Fin n -> R
  := fun j => y j + t * kronecker n j i.

Example mline_rpartial {n : nat} (y : fvec (R := R) n) (i : Fin n) (t : R)
  : mline y i t = y + Module.scalar t (fbasis n i)
  := idpath.

Lemma mhom_ext_x {n : nat} (a : (Fin n -> nat) -> R) (d : nat) (x x' : Fin n -> R)
  (h : forall i, x i = x' i)
  : mhom a d x = mhom a d x'.
Proof. unfold mhom. apply msum_ext; intros α _. rewrite (mpow_ext x x' α h). reflexivity. Qed.

Lemma plus_mult_zero_r `{ua : Univalence} (u t : R) : u + t * 0 = u.
Proof. cring_paths. Qed.

(** The line stays in the diamond of radius [|x_1| + ... + |x_n| + |t|]. *)
Lemma sum_fin_abs_mline `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) (x : Fin n -> R) (i : Fin n) (t : R)
  : sum_fin n (fun j => Rabs (mline x i t j)) ≤ sum_fin n (fun j => Rabs (x j)) + Rabs t.
Proof.
  revert x i; induction n as [| n IH]; intros x i; [destruct i |].
  change (sum_fin n (fun j => Rabs (mline x i t (inl j))) + Rabs (mline x i t (inr tt))
          ≤ sum_fin n (fun j => Rabs (x (inl j))) + Rabs (x (inr tt)) + Rabs t).
  destruct i as [i' | []].
  - rewrite (sum_fin_ext n _ (fun j => Rabs (mline (fun j => x (inl j)) i' t j))).
    + pose proof (IH (fun j => x (inl j)) i').
      change (mline x (inl i') t (inr tt)) with (x (inr tt) + t * kronecker (S n) (inr tt) (inl i')).
      rewrite kronecker_inr_inl, plus_mult_zero_r. linarith.
    + intros j. unfold mline. rewrite kronecker_inl_inl. reflexivity.
  - rewrite (sum_fin_ext n _ (fun j => Rabs (x (inl j)))).
    + change (mline x (inr tt) t (inr tt)) with (x (inr tt) + t * kronecker (S n) (inr tt) (inr tt)).
      rewrite kronecker_refl, Rmult_1_r. pose proof (Rabs_triang (x (inr tt)) t). linarith.
    + intros j. unfold mline. rewrite kronecker_inl_inr, plus_mult_zero_r. reflexivity.
Qed.

Lemma plus_zero_mult_l `{ua : Univalence} (u t : R) : u + 0 * t = u.
Proof. cring_paths. Qed.

(** The part of degree [0] does not depend on the point. *)
Lemma mhom_deg0 `{ua : Univalence} {n : nat} (a : (Fin n -> nat) -> R) (x x' : Fin n -> R)
  : mhom a 0 x = mhom a 0 x'.
Proof.
  revert a; induction n as [| n IH]; intros a.
  - reflexivity.
  - rewrite (mhom_succ a 0 x), (mhom_succ a 0 x'). unfold diag.
    change (0 + pow (x (inr tt)) 0 * mhom (fun α => a (fin_snoc α 0%nat)) 0 (fun i => x (inl i))
            = 0 + pow (x' (inr tt)) 0
                  * mhom (fun α => a (fin_snoc α 0%nat)) 0 (fun i => x' (inl i))).
    rewrite !pow_0, (IH (fun i => x (inl i)) (fun i => x' (inl i))). reflexivity.
Qed.

(** * 2. The derivative family *)

Fixpoint mps_deriv (n : nat) : Fin n -> ((Fin n -> nat) -> R) -> (Fin n -> nat) -> R :=
  match n with
  | O => fun i => Empty_rec i
  | S n => fun i a α =>
      match i with
      | inl i' => mps_deriv n i' (fun β => a (fin_snoc β (α (inr tt)))) (fun j => α (inl j))
      | inr _ => INR (S (α (inr tt))) * a (fin_snoc (fun j => α (inl j)) (S (α (inr tt))))
      end
  end.

(** In two variables, [∂_2] at [(1, 0)] reads [a] at [(1, 1)]; [∂_1] at
    [(0, 2)] reads [a] at [(1, 2)]. *)
Example mps_deriv_last (a : (Fin 2 -> nat) -> R)
  : mps_deriv 2 (inr tt) a (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i) 1%nat) 0%nat)
    = INR 1 * a (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i) 1%nat) 1%nat)
  := idpath.

Example mps_deriv_first (a : (Fin 2 -> nat) -> R)
  : mps_deriv 2 (inl (inr tt)) a (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i) 0%nat) 2%nat)
    = INR 1 * a (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i) 1%nat) 2%nat)
  := idpath.

(** * 3. The derivative of one degree part *)

Lemma derivable_pt_lim_sum `{lem : ExcludedMiddle} `{ua : Univalence}
  (f l : nat -> R -> R) (x : R) (N : nat)
  (h : forall k, derivable_pt_lim (f k) x (l k x))
  : derivable_pt_lim (fun t => sum_f_R0 (fun k => f k t) N) x (sum_f_R0 (fun k => l k x) N).
Proof.
  induction N as [| N IH].
  - change (derivable_pt_lim (fun t => 0 + f 0%nat t) x (0 + l 0%nat x)).
    apply derivable_pt_lim_plus; [apply derivable_pt_lim_const | apply h].
  - change (derivable_pt_lim (fun t => sum_f_R0 (fun k => f k t) N + f (S N) t) x
              (sum_f_R0 (fun k => l k x) N + l (S N) x)).
    apply derivable_pt_lim_plus; [exact IH | apply h].
Qed.

Lemma derivable_pt_lim_pow_shift `{lem : ExcludedMiddle} `{ua : Univalence} (s : R) (k : nat)
  : derivable_pt_lim (fun t => pow (s + t) k) 0 (dpow k s).
Proof.
  apply (derivable_pt_lim_shift (fun y => pow y k)). rewrite Rplus_0_r.
  apply derivable_pt_lim_pow_any.
Qed.

Lemma mhom_deriv_last `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (a : (Fin (S n) -> nat) -> R) (d : nat) (y : Fin (S n) -> R)
  : derivable_pt_lim (fun t => mhom a (S d) (mline y (inr tt) t)) 0
      (mhom (mps_deriv (S n) (inr tt) a) d y).
Proof.
  refine (derivable_pt_lim_ext (fun t => sum_f_R0 (fun k =>
            mhom (fun α => a (fin_snoc α k)) (S d - k)%nat (fun j => y (inl j))
            * pow (y (inr tt) + t) k) (S d)) _ _ _ _ _).
  { intros t. rewrite mhom_succ. unfold diag. apply sum_eq; intros k _.
    rewrite (mhom_ext_x _ _ (fun j => mline y (inr tt) t (inl j)) (fun j => y (inl j))).
    - change (mline y (inr tt) t (inr tt))
        with (y (inr tt) + t * kronecker (S n) (inr tt) (inr tt)).
      rewrite kronecker_refl, Rmult_1_r. exact (Rmult_comm _ _).
    - intros j. unfold mline. rewrite kronecker_inl_inr. apply plus_mult_zero_r. }
  refine (derivable_pt_lim_value _ _ (sum_f_R0 (fun k =>
            mhom (fun α => a (fin_snoc α k)) (S d - k)%nat (fun j => y (inl j))
            * dpow k (y (inr tt))) (S d)) _ _ _).
  2: { apply (derivable_pt_lim_sum (fun k t =>
              mhom (fun α => a (fin_snoc α k)) (S d - k)%nat (fun j => y (inl j))
              * pow (y (inr tt) + t) k) (fun k _ =>
              mhom (fun α => a (fin_snoc α k)) (S d - k)%nat (fun j => y (inl j))
              * dpow k (y (inr tt)))).
       intros k. apply derivable_pt_lim_scal, derivable_pt_lim_pow_shift. }
  rewrite (decomp_sum _ (S d) _). cbn [nat_pred].
  rewrite (mhom_succ (mps_deriv (S n) (inr tt) a)). unfold diag.
  change (dpow 0 (y (inr tt))) with 0.
  transitivity (sum_f_R0 (fun j => mhom (fun α => a (fin_snoc α (S j))) (S d - S j)%nat
                  (fun j0 => y (inl j0)) * dpow (S j) (y (inr tt))) d); [cring_paths |].
  apply sum_eq; intros j _.
  change (dpow (S j) (y (inr tt))) with (INR (S j) * pow (y (inr tt)) j).
  change (mhom (fun α => mps_deriv (S n) (inr tt) a (fin_snoc α j)) (d - j)%nat
            (fun i => y (inl i)))
    with (mhom (fun α => INR (S j) * a (fin_snoc α (S j))) (d - j)%nat (fun i => y (inl i))).
  rewrite mhom_scal. change (S d - S j)%nat with (d - j)%nat. cring_paths.
Qed.

(** Along [t ↦ y + t e_i] the part of degree [d + 1] of [a] has
    derivative at [0] the part of degree [d] of [∂_i a] at [y]. *)
Theorem mhom_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) (i : Fin n) (a : (Fin n -> nat) -> R) (d : nat) (y : Fin n -> R)
  : derivable_pt_lim (fun t => mhom a (S d) (mline y i t)) 0 (mhom (mps_deriv n i a) d y).
Proof.
  revert i a d y; induction n as [| n IH]; intros i a d y; [destruct i |].
  destruct i as [i' | []]; [| apply mhom_deriv_last].
  refine (derivable_pt_lim_ext (fun t => sum_f_R0 (fun k => pow (y (inr tt)) k
            * mhom (fun α => a (fin_snoc α k)) (S d - k)%nat (mline (fun j => y (inl j)) i' t))
            (S d)) _ _ _ _ _).
  { intros t. rewrite (mhom_succ a). unfold diag. apply sum_eq; intros k _.
    rewrite (mhom_ext_x _ _ (fun j => mline y (inl i') t (inl j))
               (mline (fun j => y (inl j)) i' t)).
    - change (mline y (inl i') t (inr tt))
        with (y (inr tt) + t * kronecker (S n) (inr tt) (inl i')).
      rewrite kronecker_inr_inl, plus_mult_zero_r. reflexivity.
    - intros j. unfold mline. rewrite kronecker_inl_inl. reflexivity. }
  pose (D := fun k => match (S d - k)%nat with
                      | O => 0
                      | S m => mhom (mps_deriv n i' (fun β => a (fin_snoc β k))) m
                                 (fun j => y (inl j))
                      end).
  refine (derivable_pt_lim_value _ _ (sum_f_R0 (fun k => pow (y (inr tt)) k * D k) (S d)) _ _ _).
  2: { apply (derivable_pt_lim_sum _ (fun k _ => pow (y (inr tt)) k * D k)).
       intros k. apply derivable_pt_lim_scal. unfold D. destruct (S d - k)%nat as [| m].
       - refine (derivable_pt_lim_ext (fun _ => mhom (fun α => a (fin_snoc α k)) 0
                   (fun j => y (inl j))) _ _ _ _ (derivable_pt_lim_const _ _)).
         intros t. apply mhom_deg0.
       - apply IH. }
  rewrite tech5, (mhom_succ (mps_deriv (S n) (inl i') a)). unfold diag.
  assert (e0 : D (S d) = 0). { unfold D. rewrite nat_sub_cancel. reflexivity. }
  rewrite e0. transitivity (sum_f_R0 (fun k => pow (y (inr tt)) k * D k) d); [cring_paths |].
  apply sum_eq; intros k hk. unfold D. rewrite (nat_sub_succ_l d k hk). reflexivity.
Qed.
