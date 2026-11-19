(** The Cauchy product of two power series in several variables:
    [(a · b)_γ = Σ_(α ≤ γ) a_α b_(γ - α)] ([mconv]), defined by
    recursion on the number of variables, one [sum_f_R0] in each. Its
    part of degree [d] is the one-variable Cauchy coefficient of the
    parts of [a] and of [b] ([mhom_mult]): splitting off the last
    variable [t], each part is a diagonal sum [Σ_(j ≤ i) t^j C_j (i - j)]
    ([diag], [mhom_succ]), and [cauchy_coef_diag] is the reindexing of
    the four-fold sum over [j + p + l + q = d] that the induction
    needs. With Mertens' theorem the product series has the product of
    the sums, wherever both converge absolutely ([mps_mult_sum]), and
    it converges absolutely there too ([mps_mult_abs_cv]).

    Original, following docs/hints/05-analysis.md (Power series (c),
    form F4, route step 6). Gantumur, MATH 580 Lecture Notes 2 (2011),
    Exercise 3, p. 2, has the product of analytic functions in one
    variable; neither Gantumur nor Lebl states the product of series in
    several variables.

    Contents:
    1. Diagonal sums
    2. The product of two families
    3. The part of each degree
    4. The sum

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets FinSnoc CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Pow Sum.
From Quince.Combinatorics Require Import ListSum.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Series AbsoluteSeries CauchyProduct
  MultiIndex MultiPowerSeries.
Local Open Scope hierarchy_scope.

(** * 1. Diagonal sums *)

Lemma nat_sub_sub_tri (d j k : nat) (h : (j <= k)%nat) : (d - j - (k - j))%nat = (d - k)%nat.
Proof. rewrite <- nat_sub_r_add, (nat_add_comm j), (nat_add_sub_l_cancel h). reflexivity. Qed.

Lemma nat_sub_sub_comm (e p l : nat) : (e - p - l)%nat = (e - l - p)%nat.
Proof. rewrite <- !nat_sub_r_add, nat_add_comm. reflexivity. Qed.

(** The diagonal of a double sequence: [diag C i = Σ_(j ≤ i) C j (i - j)]. *)
Definition diag (C : nat -> nat -> R) (i : nat) : R := sum_f_R0 (fun j => C j (i - j)%nat) i.

Example diag_one (C : nat -> nat -> R) : diag C 1 = 0 + C 0%nat 1%nat + C 1%nat 0%nat
  := idpath.

Lemma cauchy_coef_ext (f f' g g' : nat -> R) (hf : forall i, f i = f' i)
  (hg : forall i, g i = g' i) (d : nat)
  : cauchy_coef f g d = cauchy_coef f' g' d.
Proof. unfold cauchy_coef. apply sum_eq; intros k _. rewrite hf, hg. reflexivity. Qed.

Lemma cauchy_coef_scal `{ua : Univalence} (c c' : R) (f g : nat -> R) (d : nat)
  : cauchy_coef (fun i => c * f i) (fun i => c' * g i) d = c * c' * cauchy_coef f g d.
Proof. unfold cauchy_coef. rewrite <- sum_f_R0_scal. apply sum_eq; intros k _. cring_paths. Qed.

(** Both sides sum [C j p · C' l q] over [j + p + l + q = d]. *)
Lemma cauchy_coef_diag `{ua : Univalence} (C C' : nat -> nat -> R) (d : nat)
  : sum_f_R0 (fun k => sum_f_R0 (fun j => cauchy_coef (C j) (C' (k - j)%nat) (d - k)%nat) k) d
    = cauchy_coef (diag C) (diag C') d.
Proof.
  transitivity (sum_f_R0 (fun j => sum_f_R0 (fun l =>
                  cauchy_coef (C j) (C' l) (d - j - l)%nat) (d - j)%nat) d).
  - rewrite <- (sum_tri (fun j l => cauchy_coef (C j) (C' l) (d - j - l)%nat) d).
    apply sum_eq; intros k _. apply sum_eq; intros j hj.
    rewrite (nat_sub_sub_tri d j k hj). reflexivity.
  - unfold cauchy_coef at 2.
    transitivity (sum_f_R0 (fun i => sum_f_R0 (fun j =>
                    C j (i - j)%nat * diag C' (d - j - (i - j))%nat) i) d).
    + rewrite (sum_tri (fun j p => C j p * diag C' (d - j - p)%nat) d).
      apply sum_eq; intros j _.
      unfold diag, cauchy_coef.
      transitivity (sum_f_R0 (fun p => sum_f_R0 (fun l =>
                      C j p * C' l (d - j - p - l)%nat) (d - j - p)%nat) (d - j)%nat).
      * rewrite (sum_tri_swap (fun p l => C j p * C' l (d - j - p - l)%nat)).
        apply sum_eq; intros l _. apply sum_eq; intros p _.
        rewrite (nat_sub_sub_comm (d - j) p l). reflexivity.
      * apply sum_eq; intros p _. rewrite <- sum_f_R0_scal. reflexivity.
    + apply sum_eq; intros i hi.
      transitivity (sum_f_R0 (fun j => C j (i - j)%nat * diag C' (d - i)%nat) i).
      * apply sum_eq; intros j hj. rewrite (nat_sub_sub_tri d j i hj). reflexivity.
      * change (diag C i) with (sum_f_R0 (fun j => C j (i - j)%nat) i).
        rewrite (Rmult_comm (sum_f_R0 _ i)), scal_sum. reflexivity.
Qed.

Lemma msum_sum `{ua : Univalence} (n d m : nat) (F : nat -> (Fin n -> nat) -> R)
  : msum n d (fun α => sum_f_R0 (fun j => F j α) m) = sum_f_R0 (fun j => msum n d (F j)) m.
Proof.
  induction m as [| m IH].
  - change (msum n d (fun α => 0 + F 0%nat α) = 0 + msum n d (F 0%nat)).
    rewrite msum_plus. apply (ap (fun t => t + _)).
    pose proof (msum_scal n d 0 (fun _ => 0)) as e.
    refine (_ @ e @ _); [apply msum_ext; intros; cring_paths | cring_paths].
  - rewrite tech5, <- IH, <- msum_plus. apply msum_ext; intros α _. rewrite tech5. reflexivity.
Qed.

(** * 2. The product of two families *)

Fixpoint mconv (n : nat)
  : ((Fin n -> nat) -> R) -> ((Fin n -> nat) -> R) -> (Fin n -> nat) -> R :=
  match n with
  | O => fun a b g => a g * b g
  | S n => fun a b g =>
      sum_f_R0 (fun j => mconv n (fun α => a (fin_snoc α j))
                                 (fun β => b (fin_snoc β (g (inr tt) - j)%nat))
                                 (fun i => g (inl i)))
               (g (inr tt))
  end.

(** In one variable it is the Cauchy coefficient:
    [(a · b)_1 = a_0 b_1 + a_1 b_0]. *)
Example mconv_one_variable (a b : (Fin 1 -> nat) -> R)
  : mconv 1 a b (fin_snoc (fun i : Fin 0 => Empty_rec i) 1%nat)
    = 0 + a (fin_snoc (fun i : Fin 0 => Empty_rec i) 0%nat)
          * b (fin_snoc (fun i : Fin 0 => Empty_rec i) 1%nat)
        + a (fin_snoc (fun i : Fin 0 => Empty_rec i) 1%nat)
          * b (fin_snoc (fun i : Fin 0 => Empty_rec i) 0%nat)
  := idpath.

Lemma mconv_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (a b : (Fin n -> nat) -> R) (g : Fin n -> nat)
  : Rabs (mconv n a b g) ≤ mconv n (fun α => Rabs (a α)) (fun β => Rabs (b β)) g.
Proof.
  revert a b g; induction n as [| n IH]; intros a b g.
  - change (Rabs (a g * b g) ≤ Rabs (a g) * Rabs (b g)). rewrite Rabs_mult. exact (Rle_refl _).
  - refine (Rle_trans _ _ _ (sum_f_R0_abs_le _ _) _). apply sum_Rle; intros j _. apply IH.
Qed.

Lemma mconv_nonneg `{ua : Univalence} (n : nat) (a b : (Fin n -> nat) -> R) (ha : forall α, 0 ≤ a α)
  (hb : forall β, 0 ≤ b β) (g : Fin n -> nat)
  : 0 ≤ mconv n a b g.
Proof.
  revert a b ha hb g; induction n as [| n IH]; intros a b ha hb g.
  - exact (Rmult_le_pos _ _ (ha g) (hb g)).
  - apply cond_pos_sum; intros j. apply IH; intros; [apply ha | apply hb].
Qed.

(** * 3. The part of each degree *)

Lemma mhom_succ `{ua : Univalence}
    {n : nat} (a : (Fin (S n) -> nat) -> R) (d : nat) (x : Fin (S n) -> R)
  : mhom a d x
    = diag (fun j p => pow (x (inr tt)) j * mhom (fun α => a (fin_snoc α j)) p (fun i => x (inl i))) d.
Proof.
  unfold mhom, diag. rewrite msum_succ. apply sum_eq; intros j _.
  rewrite <- msum_scal. apply msum_ext; intros α _.
  change (mpow x (fin_snoc α j)) with (mpow (fun i => x (inl i)) α * pow (x (inr tt)) j).
  cring_paths.
Qed.

Theorem mhom_mult `{ua : Univalence}
    (n : nat) (a b : (Fin n -> nat) -> R) (d : nat) (x : Fin n -> R)
  : mhom (mconv n a b) d x = cauchy_coef (fun i => mhom a i x) (fun j => mhom b j x) d.
Proof.
  revert a b d x; induction n as [| n IH]; intros a b d x.
  - destruct d as [| d].
    + change ((a (fun i => Empty_rec i) * b (fun i => Empty_rec i)) * 1
              = 0 + (a (fun i => Empty_rec i) * 1) * (b (fun i => Empty_rec i) * 1)).
      cring_paths.
    + change (0 = cauchy_coef (fun i => mhom a i x) (fun j => mhom b j x) (S d)).
      transitivity (sum_f_R0 (fun _ => 0) (S d)).
      * rewrite sum_cte. cring_paths.
      * unfold cauchy_coef. apply sum_eq; intros k _. destruct k as [| k].
        -- change (0 = mhom a 0 x * 0). cring_paths.
        -- change (0 = 0 * mhom b (S d - S k)%nat x). cring_paths.
  - transitivity (cauchy_coef
      (diag (fun j p => pow (x (inr tt)) j * mhom (fun α => a (fin_snoc α j)) p (fun i => x (inl i))))
      (diag (fun j p => pow (x (inr tt)) j * mhom (fun α => b (fin_snoc α j)) p (fun i => x (inl i))))
      d).
    2: { apply cauchy_coef_ext; intros i; symmetry; apply mhom_succ. }
    rewrite <- cauchy_coef_diag, mhom_succ.
    unfold diag. apply sum_eq; intros k hk.
    transitivity (sum_f_R0 (fun j => pow (x (inr tt)) k
                    * mhom (mconv n (fun α => a (fin_snoc α j)) (fun β => b (fin_snoc β (k - j)%nat)))
                        (d - k)%nat (fun i => x (inl i))) k).
    + rewrite sum_f_R0_scal. apply ap. unfold mhom. rewrite <- msum_sum.
      apply msum_ext; intros γ _. rewrite <- scal_sum.
      change (mconv (S n) a b (fin_snoc γ k))
        with (sum_f_R0 (fun i => mconv n (fun α => a (fin_snoc α i))
                                         (fun β => b (fin_snoc β (k - i)%nat)) γ) k).
      exact (Rmult_comm _ _).
    + apply sum_eq; intros j hj. rewrite IH, cauchy_coef_scal.
      rewrite <- pow_plus, (nat_add_comm j), (nat_add_sub_l_cancel hj). reflexivity.
Qed.

(** * 4. The sum *)

Section Sum.

  Context {n : nat} (a b : (Fin n -> nat) -> R) (x : Fin n -> R) (A' B' : R).

  Let abs_parts_cv `{lem : ExcludedMiddle} `{ua : Univalence} (c : (Fin n -> nat) -> R) (C' : R)
    (hc : infinite_sum (fun d => mhom (fun α => Rabs (c α)) d (fun i => Rabs (x i))) C')
    : infinite_sum (fun d => Rabs (mhom (fun α => Rabs (c α)) d (fun i => Rabs (x i)))) C'.
  Proof.
    exact (infinite_sum_ext _ _ _ (fun d => (Rabs_right _ (mhom_abs_nonneg c d x))^) hc).
  Qed.

  (** F4: the product series has the product of the sums. *)
  Theorem mps_mult_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (ha' : infinite_sum (fun d => mhom (fun α => Rabs (a α)) d (fun i => Rabs (x i))) A')
      (A B : R) (ha : mps_sum a x A) (hb : mps_sum b x B)
    : mps_sum (mconv n a b) x (A * B).
  Proof.
    destruct (sum_cv_compare (fun d => Rabs (mhom a d x)) _
                (fun d => transport (fun t => t ≤ _) (Rabs_Rabsolu _)^ (mhom_abs_le a d x)) A' ha')
      as [A'' hA''].
    refine (infinite_sum_ext _ _ _ (fun d => (mhom_mult n a b d x)^) _).
    exact (cauchy_product _ _ _ _ _ hA'' ha hb).
  Qed.

  Theorem mps_mult_abs_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (ha' : infinite_sum (fun d => mhom (fun α => Rabs (a α)) d (fun i => Rabs (x i))) A')
      (hb' : infinite_sum (fun d => mhom (fun β => Rabs (b β)) d (fun i => Rabs (x i))) B')
    : {s : R & (infinite_sum (fun d => mhom (fun γ => Rabs (mconv n a b γ)) d (fun i => Rabs (x i))) s
                * (s ≤ A' * B'))%type}.
  Proof.
    pose proof (cauchy_product _ _ _ _ _ (abs_parts_cv a A' ha') ha' hb') as P.
    pose proof (infinite_sum_ext _ _ _
                  (fun d => (mhom_mult n (fun α => Rabs (a α)) (fun β => Rabs (b β)) d
                               (fun i => Rabs (x i)))^) P) as Q.
    assert (le : forall d, mhom (fun γ => Rabs (mconv n a b γ)) d (fun i => Rabs (x i))
                   ≤ mhom (mconv n (fun α => Rabs (a α)) (fun β => Rabs (b β))) d (fun i => Rabs (x i))).
    { intros d. apply msum_le; intros γ. apply Rmult_le_compat_r.
      - apply mpow_nonneg; intros i; apply Rabs_pos.
      - apply mconv_abs_le. }
    destruct (sum_cv_compare _ _ (fun d => transport (fun t => t ≤ _)
                (Rabs_right _ (mhom_abs_nonneg (mconv n a b) d x))^ (le d)) _ Q) as [s hs].
    exists s. split; [exact hs |].
    exact (infinite_sum_le _ _ _ _ le hs Q).
  Qed.

End Sum.
