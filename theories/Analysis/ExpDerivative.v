(** The derivative of the exponential: [exp] has derivative [exp x] at
    every [x], hence is continuous, and [exp] after a function with a
    derivative has the derivative the chain rule gives. The proof
    squeezes [exp h - 1] between [h] and [h / (1 - h)]: the lower
    bound is the law [exp_ineq1_le] at [h], the upper bound the
    same law at [- h], so [(1 - h) (exp h - 1 - h) ≤ h * h] and the
    error of the linear approximation is quadratic in [h]. No new
    axiom.

    Original. [derivable_pt_lim_exp] and [derivable_pt_lim_exp_0] are
    named after Rocq Stdlib's Exp_prop.v (rocq-stdlib 9.1.0), which
    derives them from the power series of [exp], which Quince does not
    have; [continuity_exp] and [derivable_pt_lim_exp_comp] follow the
    same pattern; nothing is copied.

    Contents:
    1. Bounds near zero
    2. The derivative and continuity of [exp]

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Continuity Derivatives ChainRule.
Local Open Scope hierarchy_scope.

(** * 1. Bounds near zero *)

(** Within a half of zero, [1 - h] is at least a half. *)
Lemma half_le_1_sub `{lem : ExcludedMiddle} `{ua : Univalence}
  (h : R) : Rabs h < / 2 -> / 2 ≤ 1 - h.
Proof.
  intro H. pose proof Rlt_0_2 as H2. apply Rlt_le_incl.
  refine (Rlt_rewrite_l (y := 1 - h) (x := 1 - / 2) _ _); [cfield_lra |].
  exact (Rplus_lt_compat_l 1 _ _ (Ropp_lt_contravar _ _ (Rle_lt_trans _ _ _ (Rle_abs h) H))).
Qed.

(** A non-negative [a] with [c a ≤ q] for [c] at least a half is at
    most [2 q]. *)
Lemma Rle_double_of_half `{lem : ExcludedMiddle} `{ua : Univalence}
  (a c q : R) : 0 ≤ a -> / 2 ≤ c -> c * a ≤ q -> a ≤ 2 * q.
Proof.
  intros Ha Hc H. pose proof Rlt_0_2 as H2.
  refine (Rle_rewrite_l (x := 2 * (/ 2 * a)) _ _); [cfield_lra |].
  apply (Rmult_le_compat_l 2 _ _ (Rlt_le_incl _ _ H2)).
  exact (Rle_trans _ _ _ (Rmult_le_compat_r a _ _ Ha Hc) H).
Qed.

Lemma exp_mult_1_sub_le `{lem : ExcludedMiddle} `{ua : Univalence} (h : R) : exp h * (1 - h) ≤ 1.
Proof.
  refine (Rle_rewrite_r (exp_mult_opp h) _).
  exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos h)) (exp_ineq1_le (- h))).
Qed.

Lemma exp_ineq_quadratic `{lem : ExcludedMiddle} `{ua : Univalence}
  (h : R) : (1 - h) * (exp h - 1 - h) ≤ h * h.
Proof.
  refine (Rle_rewrite_l (x := exp h * (1 - h) + (h * h - 1)) _ _); [cring_paths |].
  refine (Rle_rewrite_r (y := 1 + (h * h - 1)) _ _); [cring_paths |].
  exact (Rplus_le_compat_r _ _ _ (exp_mult_1_sub_le h)).
Qed.

Lemma exp_sub_lin_bound `{lem : ExcludedMiddle} `{ua : Univalence}
  (h : R) : Rabs h < / 2 -> exp h - 1 - h ≤ 2 * (h * h).
Proof.
  intro H. assert (n : 0 ≤ exp h - 1 - h) by (pose proof (exp_ineq1_le h); linarith).
  exact (Rle_double_of_half _ _ _ n (half_le_1_sub h H)
           (exp_ineq_quadratic h)).
Qed.

Example exp_sub_lin_bound_0 `{lem : ExcludedMiddle} `{ua : Univalence}
  : exp 0 - 1 - 0 ≤ 2 * (0 * 0).
Proof.
  apply exp_sub_lin_bound. refine (Rlt_rewrite_l Rabs_R0^ _).
  exact (Rinv_pos 2 Rlt_0_2).
Qed.

(** * 2. The derivative and continuity of [exp] *)

Lemma derivable_pt_lim_exp `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : derivable_pt_lim exp x (exp x).
Proof.
  pose proof (exp_pos x) as Hx.
  refine (derivable_pt_lim_quadratic exp x (exp x) (/ 2) (exp x * 2)
            (Rinv_pos 2 Rlt_0_2) (Rmult_le_pos _ _ (Rlt_le_incl _ _ Hx)
                                    (Rlt_le_incl _ _ Rlt_0_2)) (fun k _ Hk => _)).
  assert (p : exp (x + k) - exp x - exp x * k = exp x * (exp k - 1 - k)).
  { rewrite exp_plus. cring_paths. }
  assert (q : 0 ≤ exp k - 1 - k) by (pose proof (exp_ineq1_le k); linarith).
  rewrite p, Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ Hx)),
    (Rabs_pos_eq _ q).
  refine (Rle_rewrite_r (y := exp x * (2 * (k * k))) _ _); [cring_paths |].
  exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ Hx) (exp_sub_lin_bound k Hk)).
Qed.

Example derivable_pt_lim_exp_0 `{lem : ExcludedMiddle} `{ua : Univalence} : derivable_pt_lim exp 0 1
  := transport (derivable_pt_lim exp 0) exp_0 (derivable_pt_lim_exp 0).

Lemma continuity_exp `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : continuity_pt exp x.
Proof. exact (derivable_continuous_pt exp x _ (derivable_pt_lim_exp x)). Qed.

Lemma derivable_pt_lim_exp_comp `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (x l : R)
  : derivable_pt_lim f x l -> derivable_pt_lim (fun y => exp (f y)) x (exp (f x) * l).
Proof. intro Hf. exact (derivable_pt_lim_comp f exp x l _ Hf (derivable_pt_lim_exp (f x))). Qed.
