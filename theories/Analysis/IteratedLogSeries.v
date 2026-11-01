(** A series of iterated logarithms. For [ε > 0] the partial sums of
    [1/∏_{r<k} ln∘ʳ(x) · (ln∘ᵏ x)^(-1-ε)] along [x = a + 1, a + 2, …]
    are at most [(ln∘ᵏ a)^(-ε)/ε] ([iter_ln_series_le]), by
    telescoping [(ln∘ᵏ x)^(-ε)]: [s^(-ε) - y^(-ε) ≥ ε y^(-ε) (ln y - ln s)]
    ([rpower_neg_sub], from [e^u ≥ 1 + u]) and the increment bound of
    Analysis IteratedLog ([iter_ln_step]), the discrete form of the
    change of variables [y = ln∘ᵏ t] in the proof of Lemma 16 of
    Soudry et al. (Analysis IteratedLogTerm).

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, the proof of Lemma 16 (Appendix C.3,
    pp. 29-30), there by the integral test and integration by parts,
    here by telescoping.

    Layer: Analysis.
    Dependencies: Analysis Exp, Ln, Rpower, IteratedLog; Numbers
    Linarith; Reals Axioms, Derived, Ring, Order, Inequalities;
    Hierarchy Operations, Notations, Orders, RangeSum; HoTT Basics,
    Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Rpower IteratedLog.

Local Open Scope hierarchy_scope.

(** [ε y^(-ε) (ln y - ln s) ≤ s^(-ε) - y^(-ε)]. *)
Lemma rpower_neg_sub (eps s y : R)
  : eps * Rpower y (- eps) * (ln y - ln s) ≤ Rpower s (- eps) - Rpower y (- eps).
Proof.
  unfold Rpower.
  assert (e : exp (- eps * ln s) = exp (- eps * ln y) * exp (eps * (ln y - ln s)))
    by (rewrite <- exp_plus; apply ap; ring_paths).
  rewrite e.
  pose proof (exp_ineq1_le (eps * (ln y - ln s))) as k.
  pose proof (exp_pos (- eps * ln y)) as p.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ p) k) as m.
  assert (e2 : exp (- eps * ln y) * (1 + eps * (ln y - ln s))
               = exp (- eps * ln y) + eps * exp (- eps * ln y) * (ln y - ln s)) by ring_paths.
  rewrite e2 in m. linarith.
Qed.

(** [y^(-1) = 1/y] for [y > 0]. *)
Lemma rpower_neg_one (y : R) (hy : 0 < y) : Rpower y (- 1) = / y.
Proof.
  unfold Rpower.
  assert (e : - 1 * ln y = - ln y) by ring_paths.
  rewrite e, (exp_Ropp (ln y)), (exp_ln y hy). reflexivity.
Qed.

(** One step: [1/∏_{r<k} ln∘ʳ(x+1) · (ln∘ᵏ(x+1))^(-1-ε)
    ≤ ((ln∘ᵏ x)^(-ε) - (ln∘ᵏ(x+1))^(-ε))/ε]. *)
Lemma iter_ln_step (k : nat) (eps : R) (he : 0 < eps) (x : R)
  (hx : forall r, (r <= k)%nat -> 1 ≤ iter_ln r x)
  : / iter_ln_prod k (x + 1) * Rpower (iter_ln k (x + 1)) (- (1 + eps))
    ≤ / eps * (Rpower (iter_ln k x) (- eps) - Rpower (iter_ln k (x + 1)) (- eps)).
Proof.
  pose proof (iter_ln_step_lower k x hx (S k) (leq_refl _)) as d.
  assert (hy : forall r, (r <= k)%nat -> 1 ≤ iter_ln r (x + 1)).
  { intros r hr. pose proof (hx r hr).
    pose proof (iter_ln_mono k x (x + 1) hx ltac:(linarith) r hr). linarith. }
  pose proof (hy k (leq_refl _)) as b1.
  pose proof (iter_ln_prod_ge_1 k (x + 1) (fun r hr => hy r (leq_succ_l hr))) as P1.
  set (a := iter_ln k x) in *. set (b := iter_ln k (x + 1)) in *.
  change (/ (iter_ln_prod k (x + 1) * b) ≤ ln b - ln a) in d.
  assert (b0 : 0 < b) by linarith.
  set (P := iter_ln_prod k (x + 1)) in *.
  assert (P0 : 0 < P) by linarith.
  assert (e : Rpower b (- (1 + eps)) = Rpower b (- eps) * / b)
    by (rewrite <- (rpower_neg_one b b0), <- Rpower_plus; apply ap; ring_paths).
  rewrite e.
  assert (e2 : / (P * b) = / P * / b)
    by (field_paths; split; [exact (Rlt_Req_neq' _ b0) | exact (Rlt_Req_neq' _ P0)]).
  rewrite e2 in d.
  pose proof (rpower_neg_sub eps a b) as s.
  pose proof (Rpower_pos b (- eps)) as q.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ q) d) as m.
  assert (e3 : / P * (Rpower b (- eps) * / b) = Rpower b (- eps) * (/ P * / b)) by ring_paths.
  rewrite e3.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ he)) s) as m2.
  assert (e5 : / eps * (eps * Rpower b (- eps) * (ln b - ln a))
               = Rpower b (- eps) * (ln b - ln a))
    by (field_paths; exact (Rlt_Req_neq' _ he)).
  rewrite e5 in m2. linarith.
Qed.

(** The partial sums along [a + 1, a + 2, …] are at most
    [(ln∘ᵏ a)^(-ε)/ε]. *)
Theorem iter_ln_series_le (k : nat) (eps : R) (he : 0 < eps) (a : R)
  (ha : forall r, (r <= k)%nat -> 1 ≤ iter_ln r a) (T : nat)
  : sum_range (fun t => / iter_ln_prod k (a + INR (S t))
                        * Rpower (iter_ln k (a + INR (S t))) (- (1 + eps))) T
    ≤ / eps * Rpower (iter_ln k a) (- eps).
Proof.
  assert (lv : forall t r, (r <= k)%nat -> 1 ≤ iter_ln r (a + INR t)).
  { intros t r hr. pose proof (ha r hr). pose proof (INR_nonneg t).
    pose proof (iter_ln_mono k a (a + INR t) ha ltac:(linarith) r hr). linarith. }
  assert (st : forall T, sum_range (fun t => / iter_ln_prod k (a + INR (S t))
                          * Rpower (iter_ln k (a + INR (S t))) (- (1 + eps))) T
           ≤ / eps * (Rpower (iter_ln k a) (- eps) - Rpower (iter_ln k (a + INR T)) (- eps))).
  { intro n. induction n as [|n IH].
    - change (0 ≤ / eps * (Rpower (iter_ln k a) (- eps) - Rpower (iter_ln k (a + 0)) (- eps))).
      assert (e : a + 0 = a) by ring_paths. rewrite e.
      apply Rle_of_eq. ring_paths.
    - unfold sum_range in *. rewrite fold_range_succ.
      assert (e : a + INR (S n) = (a + INR n) + 1)
        by (change (a + (1 + INR n) = a + INR n + 1); ring_paths).
      rewrite e.
      pose proof (iter_ln_step k eps he (a + INR n) (lv n)). linarith. }
  pose proof (st T) as s.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ he))
    (Rlt_le_incl _ _ (Rpower_pos (iter_ln k (a + INR T)) (- eps)))) as q.
  assert (e : / eps * 0 = 0) by ring_paths. rewrite e in q.
  assert (e2 : / eps * (Rpower (iter_ln k a) (- eps) - Rpower (iter_ln k (a + INR T)) (- eps))
               = / eps * Rpower (iter_ln k a) (- eps)
                 - / eps * Rpower (iter_ln k (a + INR T)) (- eps)) by ring_paths.
  rewrite e2 in s. linarith.
Qed.

(** At [k = 0] the bound is that of [Σ (a + t + 1)^(-1-ε)]: one term. *)
Example iter_ln_series_one_term (eps a : R)
  : sum_range (fun t => / iter_ln_prod 0 (a + INR (S t))
                        * Rpower (iter_ln 0 (a + INR (S t))) (- (1 + eps))) 1
    = 0 + / 1 * Rpower (a + INR 1) (- (1 + eps))
  := idpath.
