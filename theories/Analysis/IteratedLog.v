(** The iterated logarithm [ln∘ᵏ] ([iter_ln]) and the tower
    [exp∘ʲ(1)] ([iter_exp]). From [x ≥ exp∘ᴹ(1)] every level
    [ln∘ʳ x], [r ≤ M], is at least [1] ([iter_ln_threshold]), and from
    [x ≥ exp∘ᴹ(a)] every such level is at least [a]
    ([iter_ln_from_all]); while
    they are, the levels increase with [x] ([iter_ln_mono]) and
    decrease with [r] ([iter_ln_level_le]), and the increment has the
    lower bound [ln∘ᵏ(x+1) - ln∘ᵏ(x) ≥ 1/∏_{r<k} ln∘ʳ(x+1)]
    ([iter_ln_step_lower]), from [ln b - ln a ≥ (b - a)/b]
    ([ln_sub_lower]). This bound is the discrete form of
    [(ln∘ᵏ)'(x) = 1/∏_{r<k} ln∘ʳ(x)], the change of variables in the
    proof of Lemma 16 of Soudry et al.

    Original, for Soudry, Hoffer, Nacson, Gunasekar and Srebro, "The
    implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Lemma 16 (Appendix C.3, pp. 29-30).

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln.

Local Open Scope hierarchy_scope.

(** [ln∘ᵏ x], with [ln∘⁰ x = x]. *)
Definition iter_ln `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) (x : R) : R := nat_iter k ln x.

(** [∏_{r<k} ln∘ʳ x]. *)
Definition iter_ln_prod `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) (x : R) : R := prod_range (fun r => iter_ln r x) k.

(** The tower [exp∘ʲ(1)]. *)
Definition iter_exp `{lem : ExcludedMiddle} `{ua : Univalence} (j : nat) : R := nat_iter j exp 1.

Example iter_ln_two `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : iter_ln 2 x = ln (ln x) := idpath.

Example iter_ln_prod_two `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : iter_ln_prod 2 x = 1 * x * ln x := idpath.

Example iter_exp_zero `{lem : ExcludedMiddle} `{ua : Univalence} : iter_exp 0 = 1 := idpath.

(** [ln b - ln a ≥ (b - a)/b] for [0 < a] and [0 < b]. *)
Lemma ln_sub_lower `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : R) (ha : 0 < a) (hb : 0 < b) : (b - a) / b ≤ ln b - ln a.
Proof.
  assert (q : 0 < a / b) by (apply Rmult_lt_0_compat; [exact ha | exact (Rinv_pos _ hb)]).
  pose proof (ln_le_sub1 _ q) as k.
  rewrite (ln_div _ _ ha hb) in k.
  assert (e : (b - a) / b = 1 - a / b) by (cfield_paths; exact (Rlt_neq _ hb)).
  rewrite e. linarith.
Qed.

(** [1 ≤ exp∘ʲ(1)]. *)
Lemma iter_exp_ge_1 `{lem : ExcludedMiddle} `{ua : Univalence} (j : nat) : 1 ≤ iter_exp j.
Proof.
  induction j as [|j IH].
  - exact (Rle_refl _).
  - change (1 ≤ exp (iter_exp j)). pose proof (exp_ineq1_le (iter_exp j)). linarith.
Qed.

(** [exp∘ʲ(1) ≤ exp∘ᵐ(1)] for [j ≤ m]. *)
Lemma iter_exp_mono `{lem : ExcludedMiddle} `{ua : Univalence}
  (j m : nat) (h : (j <= m)%nat) : iter_exp j ≤ iter_exp m.
Proof.
  induction h as [|m h IH].
  - exact (Rle_refl _).
  - change (iter_exp j ≤ exp (iter_exp m)). pose proof (exp_ineq1_le (iter_exp m)). linarith.
Qed.

(** [exp∘ʲ(1) ≤ ln∘ʳ x] when [exp∘ʲ⁺ʳ(1) ≤ x]. *)
Lemma iter_ln_tower `{lem : ExcludedMiddle} `{ua : Univalence}
  (r j : nat) (x : R) (h : iter_exp (r + j) ≤ x) : iter_exp j ≤ iter_ln r x.
Proof.
  revert j h. induction r as [|r IH]; intros j h.
  - exact h.
  - change (iter_exp (S (r + j)) ≤ x) in h. rewrite <- nat_add_succ_r in h.
    pose proof (IH (S j) h) as k.
    change (exp (iter_exp j) ≤ iter_ln r x) in k.
    change (iter_exp j ≤ ln (iter_ln r x)).
    rewrite <- (ln_exp (iter_exp j)). exact (ln_le _ _ (exp_pos _) k).
Qed.

(** From [x ≥ exp∘ᴹ(1)], every level [r ≤ M] is at least [1]. *)
Lemma iter_ln_threshold `{lem : ExcludedMiddle} `{ua : Univalence}
  (M : nat) (x : R) (h : iter_exp M ≤ x) (r : nat) (hr : (r <= M)%nat)
  : 1 ≤ iter_ln r x.
Proof.
  apply (iter_ln_tower r 0%nat x). rewrite nat_add_zero_r.
  exact (Rle_trans _ _ _ (iter_exp_mono _ _ hr) h).
Qed.

(** [a ≤ ln∘ʳ x] when [exp∘ʳ(a) ≤ x], from any start [a]. *)
Lemma iter_ln_from `{lem : ExcludedMiddle} `{ua : Univalence}
  (r : nat) (a x : R) (h : nat_iter r exp a ≤ x) : a ≤ iter_ln r x.
Proof.
  revert a h. induction r as [|r IH]; intros a h.
  - exact h.
  - rewrite nat_iter_succ_r in h. pose proof (IH (exp a) h) as k.
    change (a ≤ ln (iter_ln r x)).
    rewrite <- (ln_exp a). exact (ln_le _ _ (exp_pos _) k).
Qed.

(** The tower [exp∘ʳ(a)] increases with [r], since [a ≤ exp a]. *)
Lemma iter_exp_from_mono `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : R) (r M : nat) (h : (r <= M)%nat)
  : nat_iter r exp a ≤ nat_iter M exp a.
Proof.
  induction h as [| M h IH]; [exact (Rle_refl _) |].
  refine (Rle_trans _ _ _ IH _). change (nat_iter M exp a ≤ exp (nat_iter M exp a)).
  pose proof (exp_ineq1_le (nat_iter M exp a)). linarith.
Qed.

(** From [x ≥ exp∘ᴹ(a)], every level [r ≤ M] is at least [a]. *)
Lemma iter_ln_from_all `{lem : ExcludedMiddle} `{ua : Univalence}
  (M : nat) (a x : R) (h : nat_iter M exp a ≤ x) (r : nat)
  (hr : (r <= M)%nat)
  : a ≤ iter_ln r x.
Proof. exact (iter_ln_from r a x (Rle_trans _ _ _ (iter_exp_from_mono a r M hr) h)). Qed.

(** While the levels at [x] are at least [1], they increase with [x]. *)
Lemma iter_ln_mono `{lem : ExcludedMiddle} `{ua : Univalence}
  (M : nat) (x y : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
  (xy : x ≤ y) (r : nat) (hr : (r <= M)%nat)
  : iter_ln r x ≤ iter_ln r y.
Proof.
  induction r as [|r IH].
  - exact xy.
  - assert (hr' : (r <= M)%nat) by exact (leq_succ_l hr).
    pose proof (IH hr') as k. pose proof (hx r hr') as p.
    change (ln (iter_ln r x) ≤ ln (iter_ln r y)).
    apply ln_le; [linarith | exact k].
Qed.

(** [ln∘ʳ⁺ⁱ x ≤ ln∘ʳ x] while the levels are positive. *)
Lemma iter_ln_level_le `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (r i : nat)
  (hx : forall j, (j < r + i)%nat -> 0 < iter_ln j x)
  : iter_ln (r + i) x ≤ iter_ln r x.
Proof.
  induction i as [|i IH].
  - rewrite nat_add_zero_r. exact (Rle_refl _).
  - rewrite nat_add_succ_r in *.
    assert (k : iter_ln (r + i) x ≤ iter_ln r x)
      by (apply IH; intros j hj; apply hx; exact (leq_succ_r hj)).
    pose proof (hx (r + i)%nat (leq_refl _)) as p.
    pose proof (ln_le_sub1 _ p) as q.
    change (ln (iter_ln (r + i) x) ≤ iter_ln r x). linarith.
Qed.

(** [∏_{r<k} ln∘ʳ x ≥ 1] when the levels below [k] are at least [1]. *)
Lemma iter_ln_prod_ge_1 `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) (x : R) (hx : forall r, (r < k)%nat -> 1 ≤ iter_ln r x)
  : 1 ≤ iter_ln_prod k x.
Proof.
  induction k as [|k IH].
  - exact (Rle_refl _).
  - change (1 ≤ iter_ln_prod k x * iter_ln k x).
    assert (a : 1 ≤ iter_ln_prod k x)
      by (apply IH; intros r hr; apply hx; exact (leq_succ_r hr)).
    pose proof (hx k (leq_refl _)) as b.
    assert (a0 : 0 ≤ iter_ln_prod k x) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ a0 b) as m.
    assert (e : iter_ln_prod k x * 1 = iter_ln_prod k x) by cring_paths.
    rewrite e in m. linarith.
Qed.

(** [ln∘ᵏ(x+1) - ln∘ᵏ(x) ≥ 1/∏_{r<k} ln∘ʳ(x+1)] for [k ≤ M + 1], when
    the levels [r ≤ M] at [x] are at least [1]. *)
Lemma iter_ln_step_lower `{lem : ExcludedMiddle} `{ua : Univalence}
  (M : nat) (x : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
  (k : nat) (hk : (k <= S M)%nat)
  : / iter_ln_prod k (x + 1) ≤ iter_ln k (x + 1) - iter_ln k x.
Proof.
  assert (hy : forall r, (r <= M)%nat -> 1 ≤ iter_ln r (x + 1)).
  { intros r hr. pose proof (hx r hr).
    pose proof (iter_ln_mono M x (x + 1) hx ltac:(linarith) r hr). linarith. }
  induction k as [|k IH].
  - change (/ 1 ≤ (x + 1) - x).
    apply Rle_of_eq. rewrite DecField.decfield_inv_one. cring_paths.
  - assert (hk' : (k <= M)%nat) by exact (leq_pred' hk).
    pose proof (IH (leq_succ_r hk')) as d.
    pose proof (hx k hk') as a1. pose proof (hy k hk') as b1.
    set (a := iter_ln k x) in *. set (b := iter_ln k (x + 1)) in *.
    assert (a0 : 0 < a) by linarith. assert (b0 : 0 < b) by linarith.
    pose proof (ln_sub_lower a b a0 b0) as l.
    pose proof (iter_ln_prod_ge_1 k (x + 1)
      (fun r hr => hy r (leq_trans (leq_succ_l hr) hk'))) as P1.
    set (P := iter_ln_prod k (x + 1)) in *.
    change (/ (P * b) ≤ ln b - ln a).
    assert (P0 : 0 < P) by linarith.
    assert (e : / (P * b) = / P / b)
      by (cfield_paths; split; [exact (Rlt_neq _ P0) | exact (Rlt_neq _ b0)]).
    rewrite e.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ b0)) d) as m.
    change (/ P * / b ≤ ln b - ln a). change ((b - a) * / b ≤ ln b - ln a) in l. linarith.
Qed.
