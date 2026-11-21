(** Substitution of power series in one variable, and the formal solution of [u' = f (u)].
    The [k]-th Cauchy power of a coefficient sequence [c] is [ps_power c k], with
    [ps_power c 0] the sequence [1, 0, 0, …]; when [c 0 = 0] its coefficients below [k]
    vanish ([ps_power_low]), so [f (u)] for [f = Σ a_k x^k] and [u = Σ c_n t^n] has the
    formal coefficients [ps_subst a c n = Σ_{k ≤ n} a_k · ps_power c k n]. Both read
    [c 0, …, c n] only ([ps_power_ext], [ps_subst_ext]), and both preserve majorants
    ([ps_power_majorises], [ps_subst_majorises]): they are polynomials with non-negative
    coefficients. The equation [u' = f (u)], [u (0) = 0], read on coefficients, is
    [(n + 1) c (n + 1) = ps_subst a c n], a recursion for [c] ([ode_ps_coef],
    [ode_ps_coef_step]), and the solution for a majorant [A ≫ a] majorises the solution
    for [a] ([ode_ps_coef_majorises]): (15)–(17) of the source.

    Original, following T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya
    theorem (McGill, 2011), pp. 4–5: (6) [u' = f (u)], [u (0) = e], taken with [e = 0] as
    on p. 4; (8)–(10), the derivatives [u^{(k)} (0)] as polynomials with non-negative
    integer coefficients in [f (0), …, f^{(k−1)} (0)]; (15)–(17), the comparison
    [|u^{(k)} (0)| ≤ U^{(k)} (0)] for [U' = F (U)], [U (0) = 0]. The source works with
    derivatives at [0]; here every statement is on Taylor coefficients, the derivatives
    divided by [k!], and the polynomials [Q_k] of (10) are not written out: the recursion
    [ode_ps_coef_step] is used in their place.

    Contents:
    1. Cauchy powers
    2. Substitution
    3. The formal solution of [u' = f (u)]

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Spaces.Nat.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import CauchyProduct.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import Majorant.

Local Open Scope hierarchy_scope.

(** * 1. Cauchy powers *)

(** [ps_power c k]: the coefficients of [(Σ c_n t^n)^k], by repeated Cauchy products. *)
Fixpoint ps_power (c : nat -> R) (k : nat) : nat -> R
  := match k with
     | O => fun n => match n with O => 1 | S _ => 0 end
     | S k' => cauchy_coef c (ps_power c k')
     end.

Example ps_power_1_1 `{ua : Univalence} (c : nat -> R) : ps_power c 1 1 = c 1%nat.
Proof. change (0 + c O * 0 + c 1%nat * 1 = c 1%nat). cring_paths. Qed.

(** [ps_power c k n] reads [c 0, …, c n] only. *)
Lemma ps_power_ext (c d : nat -> R) (n : nat) (h : forall j, (j <= n)%nat -> c j = d j)
  : forall k m, (m <= n)%nat -> ps_power c k m = ps_power d k m.
Proof.
  intros k. induction k as [|k IH]; intros m hm; [reflexivity|].
  apply sum_eq. intros i hi.
  exact (ap011 (fun x y => x * y) (h i (leq_trans hi hm))
           (IH (m - i)%nat (leq_trans (leq_sub_l m i) hm))).
Qed.

(** With [c 0 = 0], the coefficients of [(Σ c_n t^n)^k] below [k] vanish. *)
Lemma ps_power_low `{ua : Univalence} (c : nat -> R) (h0 : c O = 0)
  : forall k n, (n < k)%nat -> ps_power c k n = 0.
Proof.
  intros k. induction k as [|k IH]; intros n hn.
  - exact (Empty_rec (not_lt_zero_r _ hn)).
  - refine (sum_eq _ (fun _ => 0) n _ @ _).
    + intros i hi. destruct i as [|i].
      * rewrite h0. cring_paths.
      * destruct n as [|n]; [exact (Empty_rec (not_lt_zero_r _ hi))|].
        change (c (S i) * ps_power c k (n - i)%nat = 0).
        rewrite (IH (n - i)%nat (leq_trans (leq_succ (leq_sub_l n i)) (leq_pred' hn))).
        cring_paths.
    + rewrite sum_cte. cring_paths.
Qed.

(** [C ≫ c] gives [C^k ≫ c^k]. *)
Lemma ps_power_majorises `{lem : ExcludedMiddle} `{ua : Univalence} (C c : nat -> R)
    (h : ps_majorises C c) (k : nat)
  : ps_majorises (ps_power C k) (ps_power c k).
Proof.
  induction k as [|k IH].
  - intros [|n]; cbn; [rewrite Rabs_R1 | rewrite Rabs_R0]; apply Rle_refl.
  - exact (ps_majorises_cauchy _ _ _ _ h IH).
Qed.

(** * 2. Substitution *)

(** The coefficients of [Σ_k a_k (Σ_n c_n t^n)^k] when [c 0 = 0]. *)
Definition ps_subst (a c : nat -> R) (n : nat) : R
  := sum_f_R0 (fun k => a k * ps_power c k n) n.

Example ps_subst_0 `{ua : Univalence} (a c : nat -> R) : ps_subst a c 0 = a O.
Proof. change (0 + a O * 1 = a O). cring_paths. Qed.

Lemma ps_subst_ext (a c d : nat -> R) (n : nat) (h : forall j, (j <= n)%nat -> c j = d j)
  : ps_subst a c n = ps_subst a d n.
Proof.
  apply sum_eq. intros k _. rewrite (ps_power_ext c d n h k n (leq_refl n)). reflexivity.
Qed.

(** [A ≫ a] and [C ≫ c] give [ps_subst A C ≫ ps_subst a c]. *)
Lemma ps_subst_majorises `{lem : ExcludedMiddle} `{ua : Univalence} (A a C c : nat -> R)
    (ha : ps_majorises A a) (hc : ps_majorises C c)
  : ps_majorises (ps_subst A C) (ps_subst a c).
Proof.
  intros n. unfold ps_subst.
  refine (Rle_trans _ _ _ (sum_f_R0_abs_le _ n) _).
  apply sum_Rle. intros k _.
  exact (Rabs_mult_le _ _ _ _ (ha k) (ps_power_majorises C c hc k n)).
Qed.

(** * 3. The formal solution of [u' = f (u)] *)

Section Ode.
  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** [ode_ps_upto a n]: the first [n + 1] coefficients of the solution, and [0] beyond;
    the recursion reads all earlier coefficients, so it runs on these truncations. *)
Fixpoint ode_ps_upto (a : nat -> R) (n : nat) : nat -> R
  := match n with
     | O => fun _ => 0
     | S n' => fun j => if dec (j <= n')%nat then ode_ps_upto a n' j
                        else ps_subst a (ode_ps_upto a n') n' / INR (S n')
     end.

(** The coefficients of the formal solution of [u' = f (u)], [u (0) = 0], where [a] are
    those of [f]: (6) and (8)–(10). *)
Definition ode_ps_coef (a : nat -> R) (n : nat) : R := ode_ps_upto a n n.

Lemma ode_ps_upto_succ (a : nat -> R) (m j : nat) (h : (j <= m)%nat)
  : ode_ps_upto a (S m) j = ode_ps_upto a m j.
Proof. cbn. destruct (dec (j <= m)%nat) as [_|q]; [reflexivity | exact (Empty_rec (q h))]. Qed.

Lemma ode_ps_upto_coef (a : nat -> R) (n j : nat) (h : (j <= n)%nat)
  : ode_ps_upto a n j = ode_ps_coef a j.
Proof.
  unfold ode_ps_coef. induction h as [|n h IH]; [reflexivity|].
  exact (ode_ps_upto_succ a n j h @ IH).
Qed.

Lemma ode_ps_coef_0 (a : nat -> R) : ode_ps_coef a O = 0.
Proof. reflexivity. Qed.

(** The recursion [(n + 1) c (n + 1) = ps_subst a c n]: [u' = f (u)] on coefficients. *)
Lemma ode_ps_coef_succ (a : nat -> R) (n : nat)
  : ode_ps_coef a (S n) = ps_subst a (ode_ps_coef a) n / INR (S n).
Proof.
  unfold ode_ps_coef at 1. cbn.
  destruct (dec (S n <= n)%nat) as [q|_]; [exact (Empty_rec (lt_irrefl n q))|].
  exact (ap (fun x => x / INR (S n)) (ps_subst_ext a _ (ode_ps_coef a) n (ode_ps_upto_coef a n))).
Qed.

Lemma ode_ps_coef_step (a : nat -> R) (n : nat)
  : INR (S n) * ode_ps_coef a (S n) = ps_subst a (ode_ps_coef a) n.
Proof.
  rewrite ode_ps_coef_succ. cfield_paths.
  intros p. pose proof (INR_S_pos n) as X. rewrite p in X. linarith.
Qed.

  Lemma ode_ps_coef_majorises_succ (A a : nat -> R) (ha : ps_majorises A a) (n : nat)
      (h : forall j, (j <= n)%nat -> Rabs (ode_ps_coef a j) ≤ ode_ps_coef A j)
    : Rabs (ode_ps_coef a (S n)) ≤ ode_ps_coef A (S n).
  Proof.
    pose (tr := fun (c : nat -> R) j => if dec (j <= n)%nat then c j else 0).
    assert (ht : forall c j, (j <= n)%nat -> c j = tr c j).
    { intros c j hj. unfold tr.
      destruct (dec (j <= n)%nat) as [_|q]; [reflexivity | exact (Empty_rec (q hj))]. }
    assert (hm : ps_majorises (tr (ode_ps_coef A)) (tr (ode_ps_coef a))).
    { intros j. unfold tr.
      destruct (dec (j <= n)%nat) as [hj|_]; [exact (h j hj) | rewrite Rabs_R0; apply Rle_refl]. }
    rewrite !ode_ps_coef_succ, (ps_subst_ext a _ _ n (ht _)), (ps_subst_ext A _ _ n (ht _)).
    pose proof (ps_subst_majorises A a _ _ ha hm n) as X.
    pose proof (INR_S_pos n) as P.
    revert X. generalize (ps_subst a (tr (ode_ps_coef a)) n) (ps_subst A (tr (ode_ps_coef A)) n).
    intros x y X. change (Rabs (x * / INR n.+1) ≤ y * / INR n.+1).
    rewrite Rabs_mult, (Rabs_right (/ INR n.+1) (Rlt_le_incl _ _ (Rinv_pos _ P))).
    apply Rmult_le_compat_r; [apply Rlt_le_incl, Rinv_pos, P | exact X].
  Qed.

  (** (15)–(17): the solution for a majorant [A ≫ a] majorises the solution for [a]. *)
  Theorem ode_ps_coef_majorises (A a : nat -> R) (ha : ps_majorises A a)
    : ps_majorises (ode_ps_coef A) (ode_ps_coef a).
  Proof.
    assert (h : forall n j, (j <= n)%nat -> Rabs (ode_ps_coef a j) ≤ ode_ps_coef A j).
    { intros n. induction n as [|n IH]; intros [|j] hj.
      - rewrite ode_ps_coef_0, ode_ps_coef_0, Rabs_R0. apply Rle_refl.
      - exact (Empty_rec (not_lt_zero_r _ hj)).
      - exact (IH O (leq_zero_l n)).
      - apply (ode_ps_coef_majorises_succ A a ha j). intros i hi.
        exact (IH i (leq_trans hi (leq_pred' hj))). }
    intros n. exact (h n n (leq_refl n)).
  Qed.

  (** With non-negative coefficients the solution is non-negative. *)
  Corollary ode_ps_coef_nonneg (A : nat -> R) (hA : forall k, 0 ≤ A k) (n : nat)
    : 0 ≤ ode_ps_coef A n.
  Proof.
    refine (ps_majorises_nonneg _ (ode_ps_coef A) (ode_ps_coef_majorises A A _) n).
    intros k. rewrite (Rabs_right _ (hA k)). apply Rle_refl.
  Qed.

  (** Tests. [u' = 1]: [u = t]. *)
  Example ode_ps_coef_const_1
    : ode_ps_coef (fun k => match k with O => 1 | S _ => 0 end) 1%nat = 1.
  Proof.
    rewrite ode_ps_coef_succ. change ((0 + 1 * 1) / (1 + 0) = 1).
    cfield_paths. intros p. pose proof Rlt_0_1. linarith.
  Qed.

  (** [u' = 1 + u²]: [u = tan t = t + t³ / 3 + …]. *)
  Let tan_rhs (k : nat) : R := match k with 0%nat | 2%nat => 1 | _ => 0 end.

  Example ode_ps_coef_tan_1 : ode_ps_coef tan_rhs 1%nat = 1.
  Proof.
    rewrite ode_ps_coef_succ. change ((0 + 1 * 1) / (1 + 0) = 1).
    cfield_paths. intros p. pose proof Rlt_0_1. linarith.
  Qed.

  Example ode_ps_coef_tan_2 : ode_ps_coef tan_rhs 2%nat = 0.
  Proof.
    rewrite ode_ps_coef_succ.
    change ((0 + 1 * 0 + 0 * ps_power (ode_ps_coef tan_rhs) 1 1) / (1 + (1 + 0)) = 0).
    cfield_paths. intros p. pose proof Rlt_0_1. linarith.
  Qed.

  Example ode_ps_coef_tan_3 : INR 3 * ode_ps_coef tan_rhs 3%nat = 1.
  Proof.
    rewrite ode_ps_coef_step. set (c := ode_ps_coef tan_rhs).
    change (0 + 1 * 0 + 0 * ps_power c 1 2
            + 1 * (0 + c O * ps_power c 1 2 + c 1%nat * (0 + c O * 0 + c 1%nat * 1)
                   + c 2%nat * (0 + c O * 1)) = 1).
    unfold c. rewrite ode_ps_coef_0, ode_ps_coef_tan_1, ode_ps_coef_tan_2. cring_paths.
  Qed.

End Ode.
