(** Stirling's formula: the ratio [m! / (mᵐ e⁻ᵐ √m)] of
    StirlingSequence.v converges to [√(2π)], so
    [m! / (mᵐ e⁻ᵐ √(2πm)) → 1]. Let [s] be the ratio and [L] its
    limit, and let [W m = m Γ (m + 1 / 2)² / (m!)²]. GammaHalfInt.v
    puts [W m] between [1 - 1 / m] and [1], so [W → 1]; its closed form
    for [Γ (m + 1 / 2)] makes [W m s_m⁴ = 2π s_{2m}²] an identity. In
    the limit [L⁴ = 2π L²], and [L > 0].

    Original. The route through [Γ (m + 1 / 2)] and Wendel's limit is
    the usual one (it is Wallis's product in other words), written
    fresh; Flajolet and Sedgewick, *Analytic Combinatorics* (2009; the
    book site's PDF dated 2008/10/3), p. 4, for the statement
    [n! ∼ nⁿ e⁻ⁿ √(2πn)].

    Contents:
    1. The square of the ratio
    2. The Wallis ratio, its bounds and its limit
    3. Stirling's formula

    Layer: Analysis.
    Dependencies: Reals Axioms, Ring, Order, Inequalities, Pow; Analysis
    Exp, Sqrt, Pi, TaylorPoly, Sequences, LimitAlgebra, LimitOrder,
    StirlingSequence, GammaHalfInt; Numbers Linarith; Hierarchy
    Operations, Notations, Orders, OrderedRing, Field; HoTT Basics,
    Types, Truncations, ExcludedMiddle, Spaces.Nat.Core; Stdlib Setoid,
    Morphisms, Ring, Field.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing Field.
From Quince.Reals Require Import Axioms Ring Order Inequalities Pow.
From Quince.Analysis Require Import Exp Sqrt Pi TaylorPoly Sequences LimitAlgebra LimitOrder
  StirlingSequence GammaHalfInt.
From Quince.Numbers Require Import Linarith.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. The square of the ratio *)

(** [s_m² = (m!)² / ((mᵐ)² (e⁻ᵐ)² m)] at [m = n + 1]. *)
Lemma stirling_ratio_sq (n : nat)
  : stirling_ratio n * stirling_ratio n
    = Rfact (S n) * Rfact (S n)
      / (pow (INR (S n)) (S n) * pow (INR (S n)) (S n)
         * (exp (- INR (S n)) * exp (- INR (S n))) * INR (S n)).
Proof.
  pose proof (INR_S_pos n) as hm.
  pose proof (Rlt_Req_neq' _ (pow_lt _ (S n) hm)) as hP.
  pose proof (Rlt_Req_neq' _ (exp_pos (- INR (S n)))) as hE.
  pose proof (Rlt_Req_neq' _ (sqrt_lt_pos _ hm)) as hs.
  pose proof (Rlt_Req_neq' _ hm) as hm'.
  unfold stirling_ratio.
  set (m := INR (S n)) in *. set (P := pow m (S n)) in *. set (E := exp (- m)) in *.
  assert (e : m = sqrt m * sqrt m) by exact (sqrt_sqrt m (Rlt_le_incl _ _ hm))^.
  transitivity (Rfact (S n) * Rfact (S n) / (P * P * (E * E) * (sqrt m * sqrt m))).
  { field_paths. repeat split; assumption. }
  rewrite <- e. reflexivity.
Qed.

Section Stirling.

  Context `{ExcludedMiddle}.

  (** * 2. The Wallis ratio *)

  (** [W m = m Γ (m + 1 / 2)² / (m!)²] at [m = n + 1]. *)
  Definition wallis_ratio (n : nat) : R
    := INR (S n) * (gamma_half_int (S n) * gamma_half_int (S n)) / (Rfact (S n) * Rfact (S n)).

  Example wallis_ratio_0 : wallis_ratio 0 = pi / 4.
  Proof.
    unfold wallis_ratio. rewrite gamma_three_halves.
    assert (f : Rfact 1 = 1)
      by (rewrite Rfact_S, Rfact_O; change (INR 1) with (1 + 0 : R); ring_paths).
    rewrite f. change (INR 1) with (1 + 0 : R).
    pose proof (Rlt_Req_neq' _ (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2)) as h4.
    pose proof (Rlt_Req_neq' _ Rlt_0_1) as h1. pose proof (Rlt_Req_neq' _ Rlt_0_2) as h2.
    transitivity (/ 4 * (sqrt pi * sqrt pi)).
    { field_paths. repeat split; assumption. }
    rewrite (sqrt_sqrt pi (Rlt_le_incl _ _ pi_pos)). field_paths. repeat split; assumption.
  Qed.

  (** [W m s_m⁴ = 2π s_{2m}²], by [Γ (m + 1 / 2) 4ᵐ m! = (2m)! √π]. *)
  Lemma stirling_wallis (n : nat)
    : wallis_ratio n
      * ((stirling_ratio n * stirling_ratio n) * (stirling_ratio n * stirling_ratio n))
      = 2 * pi * (stirling_ratio (n + S n)%nat * stirling_ratio (n + S n)%nat).
  Proof.
    rewrite (stirling_ratio_sq n), (stirling_ratio_sq (n + S n)).
    change (S (n + S n)) with (S n + S n)%nat. rewrite INR_add, pow_plus.
    pose proof (gamma_half_int_closed (S n)) as c.
    pose proof (INR_S_pos n) as hm.
    pose proof (Rfact_pos (S n)) as ha.
    set (m := INR (S n)) in *. set (a := Rfact (S n)) in *.
    set (b := Rfact (S n + S n)%nat) in *. set (G := gamma_half_int (S n)) in *.
    assert (e2 : m + m = 2 * m) by ring_paths. rewrite e2, (pow_mult_distrib 2 m (S n)).
    assert (e4 : pow 4 (S n) = pow 2 (S n) * pow 2 (S n))
      by (rewrite <- pow_mult_distrib; apply (ap (fun x => pow x (S n))); ring_paths).
    rewrite e4 in c.
    assert (eE : exp (- (2 * m)) = exp (- m) * exp (- m))
      by (rewrite <- exp_plus; apply ap; ring_paths).
    rewrite eE.
    pose proof (Rlt_Req_neq' _ (pow_lt _ (S n) hm)) as hP.
    pose proof (Rlt_Req_neq' _ (exp_pos (- m))) as hE.
    pose proof (Rlt_Req_neq' _ hm) as hm'.
    pose proof (Rlt_Req_neq' _ ha) as ha'.
    pose proof (Rlt_Req_neq' _ (pow_lt 2 (S n) Rlt_0_2)) as hQ.
    set (P := pow m (S n)) in *. set (E := exp (- m)) in *. set (Q := pow 2 (S n)) in *.
    assert (eG : G * G = b * b * (sqrt pi * sqrt pi) / (Q * Q * a * (Q * Q * a))).
    { transitivity ((b * sqrt pi) * (b * sqrt pi) / (Q * Q * a * (Q * Q * a))).
      2: { field_paths. repeat split; assumption. }
      rewrite <- c. field_paths. repeat split; assumption. }
    unfold wallis_ratio. fold m a G. rewrite eG, (sqrt_sqrt pi (Rlt_le_incl _ _ pi_pos)).
    field_paths. repeat split; try assumption. exact (Rlt_Req_neq' _ Rlt_0_2).
  Qed.

  Lemma wallis_ratio_le_1 (n : nat) : wallis_ratio n ≤ 1.
  Proof.
    pose proof (gamma_half_int_upper n) as u.
    pose proof (Rfact_pos (S n)) as ha.
    unfold wallis_ratio.
    set (m := INR (S n)) in *. set (a := Rfact (S n)) in *. set (G := gamma_half_int (S n)) in *.
    assert (hA : 0 < a * a) by exact (Rmult_lt_0_compat _ _ ha ha).
    assert (e : 1 - m * (G * G) / (a * a) = (a * a - m * (G * G)) * / (a * a))
      by (field_paths; exact (Rlt_Req_neq' _ ha)).
    assert (d : 0 ≤ (a * a - m * (G * G)) * / (a * a))
      by (apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ hA))]).
    rewrite <- e in d. linarith.
  Qed.

  Lemma wallis_ratio_lower (n : nat) : 1 - / INR (S n) ≤ wallis_ratio n.
  Proof.
    pose proof (gamma_half_int_lower n) as l.
    pose proof (Rfact_pos (S n)) as ha.
    pose proof (INR_S_pos n) as hm.
    assert (hm1 : 1 ≤ INR (S n))
      by (pose proof (INR_nonneg n); change (INR (S n)) with (1 + INR n); linarith).
    unfold wallis_ratio.
    set (m := INR (S n)) in *. set (a := Rfact (S n)) in *. set (G := gamma_half_int (S n)) in *.
    assert (hA : 0 < m * (a * a)) by exact (Rmult_lt_0_compat _ _ hm (Rmult_lt_0_compat _ _ ha ha)).
    assert (e : m * (G * G) / (a * a) - (1 - / m)
                = (m * (m * (G * G)) - (m - 1) * (a * a)) * / (m * (a * a)))
      by (field_paths; split; [exact (Rlt_Req_neq' _ ha) | exact (Rlt_Req_neq' _ hm)]).
    assert (s : m * (m * (G * G)) - (m - 1) * (a * a)
                = ((m - 1) * ((m + / 2) * (G * G)) - (m - 1) * (a * a))
                  + / 2 * ((m + 1) * (G * G)))
      by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
    assert (p1 : (m - 1) * (a * a) ≤ (m - 1) * ((m + / 2) * (G * G)))
      by (apply Rmult_le_compat_l; [linarith | exact l]).
    assert (p2 : 0 ≤ / 2 * ((m + 1) * (G * G))).
    { apply Rmult_le_pos; [exact (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2)) |].
      apply Rmult_le_pos; [linarith | exact (Rle_0_sqr _)]. }
    assert (d : 0 ≤ (m * (m * (G * G)) - (m - 1) * (a * a)) * / (m * (a * a))).
    { apply Rmult_le_pos; [rewrite s; linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ hA))]. }
    rewrite <- e in d. linarith.
  Qed.

  (** Wendel's limit at the half-integers, squared. *)
  Lemma wallis_ratio_cv : Un_cv wallis_ratio 1.
  Proof.
    pose proof (CV_minus _ _ _ _ (Un_cv_const 1) Un_cv_inv_INR) as c.
    assert (e : 1 - 0 = (1 : R)) by ring_paths. rewrite e in c.
    exact (Un_cv_squeeze _ _ _ 1 c (Un_cv_const 1) wallis_ratio_lower wallis_ratio_le_1).
  Qed.

  (** * 3. Stirling's formula *)

  (** [m! / (mᵐ e⁻ᵐ √m) → √(2π)]. *)
  Theorem stirling_formula : Un_cv stirling_ratio (sqrt (2 * pi)).
  Proof.
    destruct stirling_ratio_cv as [L [hL cv]].
    assert (hL0 : 0 < L) by (pose proof (exp_pos (/ 2)); linarith).
    pose proof (CV_mult _ _ _ _ cv cv) as t.
    pose proof (CV_mult _ _ _ _ wallis_ratio_cv (CV_mult _ _ _ _ t t)) as lhs.
    pose proof (CV_scal (2 * pi) _ _
                  (Un_cv_subseq _ _ (fun n => (n + S n)%nat) (fun n => leq_add_r n (S n)) t))
      as rhs.
    pose proof (UL_sequence _ _ _ (Un_cv_ext _ _ _ stirling_wallis lhs) rhs) as e.
    assert (eL : L * L = 2 * pi).
    { transitivity (1 * (L * L * (L * L)) / (L * L)).
      - field_paths. exact (Rlt_Req_neq' _ hL0).
      - rewrite e. field_paths. exact (Rlt_Req_neq' _ hL0). }
    assert (s : sqrt (2 * pi) = L).
    { rewrite <- eL, (sqrt_mult _ _ hL0 hL0). exact (sqrt_sqrt L (Rlt_le_incl _ _ hL0)). }
    rewrite s. exact cv.
  Qed.

  (** [m! / (mᵐ e⁻ᵐ √(2πm)) → 1]: [m! ∼ mᵐ e⁻ᵐ √(2πm)]. *)
  Corollary stirling_formula_ratio
    : Un_cv (fun n => Rfact (S n)
                      / (pow (INR (S n)) (S n) * exp (- INR (S n)) * sqrt (2 * pi * INR (S n))))
        1.
  Proof.
    assert (h2p : 0 < 2 * pi) by exact (Rmult_lt_0_compat _ _ Rlt_0_2 pi_pos).
    pose proof (sqrt_lt_pos _ h2p) as hs.
    pose proof (CV_scal (/ sqrt (2 * pi)) _ _ stirling_formula) as c.
    assert (e : / sqrt (2 * pi) * sqrt (2 * pi) = 1) by (field_paths; exact (Rlt_Req_neq' _ hs)).
    rewrite e in c. refine (Un_cv_ext _ _ _ _ c). intro n.
    pose proof (INR_S_pos n) as hm.
    unfold stirling_ratio. rewrite (sqrt_mult _ _ h2p hm).
    pose proof (Rlt_Req_neq' _ (sqrt_lt_pos _ hm)).
    pose proof (Rlt_Req_neq' _ (exp_pos (- INR (S n)))).
    pose proof (Rlt_Req_neq' _ (pow_lt _ (S n) hm)). pose proof (Rlt_Req_neq' _ hs).
    field_paths. repeat split; assumption.
  Qed.

End Stirling.
