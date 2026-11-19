(** The Akra–Bazzi exponent. For [k ≥ 1] terms with [a i > 0] and
    [0 < b i < 1], the function [p ↦ Σ_{i<k} a i b i^p] is continuous
    and strictly decreasing, since [b i^p = exp (p ln (b i))] with
    [ln (b i) < 0]. It is at least [1] at
    [p_lo = - ln (a 0) / ln (b 0)], where its first term is [1], and at
    most [1] at [p_hi = Σ_i |- ln A / ln (b i)|] with [A = Σ_i a i],
    where every term [a i b i^p] is at most [a i / A]. The intermediate
    value theorem gives a [p] with [Σ a i b i^p = 1], and strict
    decrease makes it unique: the type of such [p] is contractible.

    Original, following Leighton, "Notes on better master theorems for
    divide-and-conquer recurrences" (MIT, 1996-10-09), Theorem 1,
    page 2, read in the rendered page, which takes "the unique real
    number [p] for which [Σ_{i=1}^k a_i b_i^p = 1]" under its
    conditions 3-5 ([a_i > 0], [b_i ∈ (0, 1)], [k ≥ 1]) and does not
    prove that it exists. Here the indices run over [0, ..., k-1], and
    [b i^p] is [Rpower (b i) p], [exp (p ln (b i))], equal to
    [power (b i) p] for [b i > 0] ([ab_sum_power]).

    Contents:
    1. The sum and its terms
    2. Continuity and monotonicity
    3. The two ends
    4. The exponent
    5. Examples

    Layer: Complexity.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum.
From Quince.Reals Require Import Axioms Derived Inequalities MinMax Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity IntermediateValue Exp ExpDerivative Ln
  Rpower RealPower.

Local Open Scope hierarchy_scope.

(** * 1. The sum and its terms *)

(** [Σ_{i<k} a i b i^p]. *)
Definition ab_sum `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (a b : nat -> R) (p : R) : R
  := sum_range (fun i => a i * Rpower (b i) p) k.

Example ab_sum_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) : ab_sum 1 (fun _ => 2) (fun _ => 1) p = 0 + 2 * exp (p * ln 1)
  := idpath.

Lemma ab_sum_power `{lem : ExcludedMiddle} `{ua : Univalence}
    (k : nat) (a b : nat -> R) (hb0 : forall i, (i < k)%nat -> 0 < b i) (p : R)
  : ab_sum k a b p = sum_range (fun i => a i * power (b i) p) k.
Proof.
  exact (fold_range_ext _ _ _ _ k (fun i hi => ap (mult (a i)) (power_pos_base _ _ (hb0 i hi))^)).
Qed.

Lemma ab_term_lt `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b p q : R) (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hpq : p < q)
  : a * Rpower b q < a * Rpower b p.
Proof.
  refine (Rmult_lt_compat_l _ _ _ ha (exp_increasing _ _ _)).
  pose proof (Rmult_lt_compat_l (- ln b) p q ltac:(pose proof (ln_lt_0 b hb0 hb1); linarith) hpq).
  linarith.
Qed.

Lemma ab_term_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b p q : R) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b < 1) (hpq : p ≤ q)
  : a * Rpower b q ≤ a * Rpower b p.
Proof.
  refine (Rmult_le_compat_l _ _ _ ha (exp_le _ _ _)).
  pose proof (Rmult_le_compat_l (- ln b) p q ltac:(pose proof (ln_lt_0 b hb0 hb1); linarith) hpq).
  linarith.
Qed.

(** * 2. Continuity and monotonicity *)

Lemma continuity_ab_sum `{lem : ExcludedMiddle} `{ua : Univalence}
    (k : nat) (a b : nat -> R) (p : R) : continuity_pt (ab_sum k a b) p.
Proof.
  unfold ab_sum. induction k as [| k IH].
  - exact (continuity_pt_const 0 p).
  - refine (continuity_pt_plus _ _ p IH (continuity_pt_scal _ _ p _)).
    exact (continuity_pt_comp (fun q => q * ln (b k)) exp p
             (continuity_pt_mult _ _ p (continuity_pt_id p) (continuity_pt_const _ p)) (continuity_exp _)).
Qed.

Section Exponent.

  Context (k : nat) (hk : (0 < k)%nat) (a b : nat -> R)
    (ha : forall i, (i < k)%nat -> 0 < a i)
    (hb0 : forall i, (i < k)%nat -> 0 < b i)
    (hb1 : forall i, (i < k)%nat -> b i < 1).

  Lemma ab_sum_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (p q : R) (hpq : p ≤ q) : ab_sum k a b q ≤ ab_sum k a b p.
  Proof.
    exact (sum_range_le _ _ k
             (fun i hi => ab_term_le _ _ _ _ (Rlt_le_incl _ _ (ha i hi)) (hb0 i hi) (hb1 i hi) hpq)).
  Qed.

  Lemma ab_sum_lt `{lem : ExcludedMiddle} `{ua : Univalence}
      (p q : R) (hpq : p < q) : ab_sum k a b q < ab_sum k a b p.
  Proof.
    destruct k as [| m].
    - destruct (not_lt_zero_r _ hk).
    - unfold ab_sum; cbn.
      pose proof (sum_range_le (fun i => a i * Rpower (b i) q) (fun i => a i * Rpower (b i) p) m
                    (fun i hi => ab_term_le _ _ _ _ (Rlt_le_incl _ _ (ha i _)) (hb0 i _) (hb1 i _)
                                   (Rlt_le_incl _ _ hpq))).
      pose proof (ab_term_lt _ _ _ _ (ha m _) (hb0 m _) (hb1 m _) hpq).
      linarith.
  Qed.

  Lemma ab_sum_inj `{lem : ExcludedMiddle} `{ua : Univalence}
      (p q : R) (e : ab_sum k a b p = ab_sum k a b q) : p = q.
  Proof.
    destruct (Rle_lt_dec p q) as [h | h].
    - destruct (Rle_lt_dec q p) as [h' | h'].
      + exact (Rle_antisym _ _ h h').
      + destruct (Rlt_irrefl _ (transport (fun w => w < ab_sum k a b p) e^ (ab_sum_lt _ _ h'))).
    - destruct (Rlt_irrefl _ (transport (fun w => w < ab_sum k a b q) e (ab_sum_lt _ _ h))).
  Qed.

  (** * 3. The two ends *)

  Definition ab_lo `{lem : ExcludedMiddle} `{ua : Univalence} : R := - (ln (a 0) * / ln (b 0)).

  Lemma ab_sum_lo `{lem : ExcludedMiddle} `{ua : Univalence} : 1 ≤ ab_sum k a b ab_lo.
  Proof.
    destruct k as [| m]; [destruct (not_lt_zero_r _ hk) |].
    unfold ab_sum. rewrite sum_range_shift.
    assert (hl : ln (b 0) < 0) by exact (ln_lt_0 _ (hb0 0 _) (hb1 0 _)).
    assert (hl0 : ln (b 0) <> 0) by (intro e; rewrite e in hl; exact (Rlt_irrefl _ hl)).
    (* The first term is [a 0 exp (- ln (a 0)) = 1]. *)
    assert (e0 : a 0 * Rpower (b 0) ab_lo = 1).
    { unfold Rpower, ab_lo.
      assert (e1 : - (ln (a 0) * / ln (b 0)) * ln (b 0) = - ln (a 0)).
      { pose proof (ap (mult (ln (a 0))) (Rinv_l _ hl0)). linarith. }
      rewrite e1, exp_Ropp, exp_ln by exact (ha 0 _).
      exact (Rinv_l _ (fun e => Rlt_irrefl _ (transport (fun w => 0 < w) e (ha 0 _)))). }
    pose proof (sum_range_nonneg (fun i => a (S i) * Rpower (b (S i)) ab_lo) m
                  (fun i hi => Rmult_le_pos _ _ (Rlt_le_incl _ _ (ha (S i) _))
                                 (Rlt_le_incl _ _ (Rpower_pos _ _)))).
    linarith.
  Qed.

  Definition ab_hi `{lem : ExcludedMiddle} `{ua : Univalence}
      : R := sum_range (fun i => Rabs (- (ln (sum_range a k) * / ln (b i)))) k.

  Lemma ab_sum_hi `{lem : ExcludedMiddle} `{ua : Univalence} : ab_sum k a b ab_hi ≤ 1.
  Proof.
    assert (hA : 0 < sum_range a k).
    { destruct k as [| m]; [destruct (not_lt_zero_r _ hk) |]. cbn.
      pose proof (sum_range_nonneg a m (fun i hi => Rlt_le_incl _ _ (ha i _))).
      pose proof (ha m _). linarith. }
    set (A := sum_range a k) in *.
    (* Each summand of [ab_hi] is at most [ab_hi]. *)
    assert (hP : forall i, (i < k)%nat -> Rabs (- (ln A * / ln (b i))) ≤ ab_hi).
    { intros i hi. unfold ab_hi.
      pose proof (sum_range_le_length (fun j => Rabs (- (ln A * / ln (b j)))) (fun j => Rabs_pos _)
                    (S i) k hi).
      pose proof (sum_range_nonneg (fun j => Rabs (- (ln A * / ln (b j)))) i (fun j _ => Rabs_pos _)).
      cbn in *. linarith. }
    (* Each term is at most [a i / A], as [ab_hi ln (b i) ≤ - ln A]. *)
    unfold ab_sum.
    refine (Rle_trans _ _ _ (sum_range_le _ (fun i => a i * / A) k (fun i hi => _)) _).
    - refine (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (ha i hi)) _).
      refine (transport (fun w => _ ≤ w) (exp_Ropp _ @ ap inv (exp_ln _ hA)) (exp_le _ _ _)).
      pose proof (ln_lt_0 _ (hb0 i hi) (hb1 i hi)) as hl.
      assert (hl0 : ln (b i) <> 0) by (intro e; rewrite e in hl; exact (Rlt_irrefl _ hl)).
      pose proof (ap (mult (ln A)) (Rinv_l _ hl0)).
      pose proof (hP i hi).
      pose proof (Rle_abs (- (ln A * / ln (b i)))).
      pose proof (Rmult_le_pos (ab_hi - Rabs (- (ln A * / ln (b i)))) (- ln (b i))
                    ltac:(linarith) ltac:(linarith)).
      pose proof (Rmult_le_pos (Rabs (- (ln A * / ln (b i))) + ln A * / ln (b i)) (- ln (b i))
                    ltac:(linarith) ltac:(linarith)).
      linarith.
    - rewrite <- sum_range_mult_r.
      exact (transport (fun w => w ≤ 1)
               (Rinv_l A (fun e => Rlt_irrefl _ (transport (fun w => 0 < w) e hA)))^ (Rle_refl 1)).
  Qed.

  (** * 4. The exponent *)

  Theorem ab_exponent `{lem : ExcludedMiddle} `{ua : Univalence} : {p : R & ab_sum k a b p = 1}.
  Proof.
    destruct (ivt_value_rev (ab_sum k a b) (Rmin ab_lo ab_hi) ab_hi 1 (Rmin_r _ _)
                (fun x _ _ => continuity_ab_sum k a b x)
                (Rle_trans _ _ _ ab_sum_lo (ab_sum_le _ _ (Rmin_l _ _))) ab_sum_hi) as [p [_ e]].
    exact (p; e).
  Qed.

  Theorem contr_ab_exponent `{lem : ExcludedMiddle} `{ua : Univalence}
      : Contr {p : R & ab_sum k a b p = 1}.
  Proof.
    refine (contr_inhabited_hprop _ ab_exponent).
    apply hprop_allpath. intros [p e] [q e'].
    exact (path_sigma_hprop (p; e) (q; e') (ab_sum_inj p q (e @ e'^))).
  Qed.

End Exponent.

(** * 5. Examples *)

Example ab_lo_unit `{lem : ExcludedMiddle} `{ua : Univalence}
    (b : nat -> R) : ab_lo (fun _ => 1) b = - (ln 1 * / ln (b 0)) := idpath.

Example ab_hi_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b : nat -> R) : ab_hi 1 a b = 0 + Rabs (- (ln (0 + a 0) * / ln (b 0)))
  := idpath.

(** Leighton's first example, p. 2: [T(x) = 2 T(x/4) + 3 T(x/6) + Θ(x log x)] has [p = 1]. *)
Definition leighton_a (i : nat) : R := match i with O => 2 | _ => 3 end.

Definition leighton_b `{lem : ExcludedMiddle} `{ua : Univalence}
    (i : nat) : R := match i with O => / 4 | _ => / 6 end.

Example leighton_a_one : leighton_a 1 = 3 := idpath.

Example leighton_b_zero `{lem : ExcludedMiddle} `{ua : Univalence} : leighton_b 0 = / 4 := idpath.

Example leighton_exponent_one `{lem : ExcludedMiddle} `{ua : Univalence}
    : ab_sum 2 leighton_a leighton_b 1 = 1.
Proof.
  unfold ab_sum; cbn.
  rewrite (Rpower_1 (/ 4)), (Rpower_1 (/ 6)) by (apply Rinv_pos; linarith).
  linarith.
Qed.

Example leighton_exponent `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (e : ab_sum 2 leighton_a leighton_b p = 1) : p = 1.
Proof.
  refine (ab_sum_inj 2 _ leighton_a leighton_b _ _ _ p 1 (e @ leighton_exponent_one^)).
  all: intros [| [| i]] hi; cbn; linarith.
Qed.
