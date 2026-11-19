(** Step sizes for the Robbins-Monro iteration [rₙ₊₁ = rₙ - aₙ f (rₙ)].
    When [f (r) = q r] with [A ≤ q ≤ B], one step multiplies [|r|] by at
    most [max (1 - A a) (B a - 1)]; below [a = 2/(A + B)] the maximum is
    [1 - A a], less than 1 for [a > 0]. For the mean square error
    [(1 - A a)² V² + a² σ²] of a step with gain [A], noise [σ > 0] and
    error [V], the step [a₀ = A V² / (σ² + A² V²)] is a minimum, the
    cost there being [σ² V² / (σ² + (A V)²)]. Examples: the cost of the
    zero step, the optimal step at zero error.

    These are the steps (8.11), (8.12) and (8.13)-(8.15) of Dvoretzky's
    proof of his Result 3, Third Berkeley Symposium, 1956, pp. 53-54,
    at [θ = 0]; Result 3 itself is not stated.

    Re-proved from FormalML QLearn/infprod ([Robbins_Monro_0],
    [Robbins_Monro_1], [Robbins_Monro_1b], [Robbins_Monro_2a],
    [Robbins_Monro_2b], [Robbins_Monro_2c], [Robbins_Monro_2d]; lines
    1913-2035 read; Koundinya Vajjha, Avraham Shinnar, Barry Trager,
    Vasily Pestun, Nathan Fulton; IBM's FormalML project).
    Changes: the ratio [f (u) / u] for [u ≠ 0] is replaced by a factor
    [q] with [f (r) = q r], so no division by [r]; the optimal step is a
    minimum of the cost for every [a], by completing the square, rather
    than a zero of its derivative, so [is_derive_Rsqr] and
    [Robbins_Monro_2a] and [2c] are replaced by [rm_cost_square] and the
    zero of the derivative's formula ([rm_opt_step_stationary]); the
    factor below 1 ([rm_factor_lt_1]) is added (original).

    Contents:
    1. The factor of one step
    2. The optimal step
    3. Examples

    Layer: Analysis.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle MinMax.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** * 1. The factor of one step *)

Section Factor.

  Lemma rm_factor_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (A B a : R) (ha : 0 ≤ a) (q : R) (hq1 : A ≤ q) (hq2 : q ≤ B)
    : Rabs (1 - a * q) ≤ Rmax (1 - A * a) (B * a - 1).
  Proof.
    pose proof (Rmult_le_compat_l _ _ _ ha hq1) as h1.
    pose proof (Rmult_le_compat_l _ _ _ ha hq2) as h2.
    pose proof (Rmax_l (1 - A * a) (B * a - 1)). pose proof (Rmax_r (1 - A * a) (B * a - 1)).
    rewrite (Rmult_comm A), (Rmult_comm B) in *.
    apply Rabs_le; linarith.
  Qed.

  (** One step on [r], where [f (r) = q r]. *)
  Lemma rm_step_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (A B a : R) (ha : 0 ≤ a) (r q : R) (hq1 : A ≤ q) (hq2 : q ≤ B)
    : Rabs (r - a * (q * r)) ≤ Rabs r * Rmax (1 - A * a) (B * a - 1).
  Proof.
    assert (e : r - a * (q * r) = r * (1 - a * q)) by cring_paths.
    rewrite e, Rabs_mult. exact (Rmult_le_compat_l _ _ _ (Rabs_pos r) (rm_factor_bound A B a ha q hq1 hq2)).
  Qed.

  Lemma rm_max_left `{lem : ExcludedMiddle} `{ua : Univalence}
      (A B a : R) (ha : 0 ≤ a) (hAB : 0 < A + B) (h : a < 2 / (A + B))
    : Rmax (1 - A * a) (B * a - 1) = 1 - A * a.
  Proof.
    apply Rmax_left.
    pose proof (Rmult_lt_compat_l _ _ _ hAB h) as k.
    assert (e : (A + B) * (2 / (A + B)) = 2).
    { cfield_paths. exact (Rlt_neq _ hAB). }
    rewrite e, Rmult_plus_distr_r in k. linarith.
  Qed.

  Lemma rm_factor_lt_1 `{lem : ExcludedMiddle} `{ua : Univalence}
      (A a : R) (ha : 0 ≤ a) (hA : 0 < A) (ha' : 0 < a) : 1 - A * a < 1.
  Proof. pose proof (Rmult_lt_0_compat _ _ hA ha'). linarith. Qed.
End Factor.

(** * 2. The optimal step *)

Section Optimal.

  (** The mean square error after a step [a]. *)
  Definition rm_cost
      (A s V : R) (a : R) : R := (1 - A * a) * (1 - A * a) * (V * V) + a * a * (s * s).

  Definition rm_opt_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (A s V : R) : R := A * (V * V) / (s * s + A * A * (V * V)).

  Lemma rm_denom_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (A s V : R) (hs : 0 < s) : 0 < s * s + A * A * (V * V).
  Proof.
    pose proof (Rmult_lt_0_compat _ _ hs hs). pose proof (Rle_0_sqr (A * V)) as k.
    assert (e : A * V * (A * V) = A * A * (V * V)) by cring_paths. rewrite e in k. linarith.
  Qed.

  (** The derivative [2 (1 - A a) (- A) V² + 2 a σ²] vanishes at [a₀]. *)
  Lemma rm_opt_step_stationary `{lem : ExcludedMiddle} `{ua : Univalence} (A s V : R) (hs : 0 < s)
    : 2 * (1 - A * (rm_opt_step A s V)) * (- A) * (V * V) + 2 * (rm_opt_step A s V) * (s * s) = 0.
  Proof. unfold rm_opt_step. cfield_paths. exact (Rlt_neq _ (rm_denom_pos A s V hs)). Qed.

  Lemma rm_cost_square `{lem : ExcludedMiddle} `{ua : Univalence} (A s V : R) (hs : 0 < s) (a : R)
    : rm_cost A s V a = (rm_cost A s V) (rm_opt_step A s V)
                  + (s * s + A * A * (V * V)) * ((a - (rm_opt_step A s V)) * (a - (rm_opt_step A s V))).
  Proof. unfold rm_cost, rm_opt_step. cfield_paths. exact (Rlt_neq _ (rm_denom_pos A s V hs)). Qed.

  Theorem rm_cost_min `{lem : ExcludedMiddle} `{ua : Univalence}
      (A s V : R) (hs : 0 < s) (a : R) : rm_cost A s V (rm_opt_step A s V) ≤ (rm_cost A s V) a.
  Proof.
    rewrite (rm_cost_square A s V hs a).
    pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ (rm_denom_pos A s V hs)) (Rle_0_sqr (a - (rm_opt_step A s V)))).
    linarith.
  Qed.

  Theorem rm_cost_opt `{lem : ExcludedMiddle} `{ua : Univalence}
      (A s V : R) (hs : 0 < s)
      : rm_cost A s V (rm_opt_step A s V) = s * s * (V * V) / (s * s + A * V * (A * V)).
  Proof.
    unfold rm_cost, rm_opt_step. assert (e : A * V * (A * V) = A * A * (V * V)) by cring_paths.
    rewrite e. cfield_paths. exact (Rlt_neq _ (rm_denom_pos A s V hs)).
  Qed.
End Optimal.

(** * 3. Examples *)

Example rm_cost_zero `{ua : Univalence} (A s V : R) : rm_cost A s V 0 = V * V.
Proof. unfold rm_cost. cring_paths. Qed.

Example rm_opt_step_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (A s : R) : rm_opt_step A s 0 = 0.
Proof. unfold rm_opt_step. cring_paths. Qed.
