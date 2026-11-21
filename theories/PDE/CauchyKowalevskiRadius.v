(** The Cauchy–Kowalevski theorem when [f_j (0) = 0], with the radius computed from [M] and
    [r] alone (CK2 of docs/hints/28-pde.md, step 7's constants): for a bijective slot map
    [σ], [0 < M], [0 < r] and [f_j] with [(f_j)_0 = 0] and [|(f_j)_β| r^|β| ≤ M], the
    constants [ρ = r / (r + 3 n' m M)], [ω = M] and [s = r² / (6 (r + m M (r + 3 n')))] meet
    the hypotheses of [CauchyKowalevskiZero.cauchy_kowalevski_zero]
    ([ck_radius_rho_pos], [ck_radius_aM], [ck_radius_xi]), so the formal solution solves
    (40) with zero data on the diamond [Σ |x_i| < s / (2 (n' + 1) + 2)]
    ([cauchy_kowalevski_zero_radius]), with coefficients bounded at that radius
    ([cauchy_kowalevski_zero_radius_bounded]).

    Written here, following T. Gantumur, MATH 580 Lecture Notes 2: The
    Cauchy–Kovalevskaya theorem (McGill, 2011), Theorem 18, p. 9, existence for
    [f_j (0) = 0]. Differences: real variables in place of complex ones; [f_j] is a
    family of coefficients with [|(f_j)_β| r^|β| ≤ M] in place of a function analytic at
    [0]; the majorant is one geometric series in place of the product (46), p. 10; and
    the source asks only that [ρ ∈ (0, 1]] make [1 − (n − 1) m M ρ / r] positive, p. 10,
    while the constants here, and the radius they give, are written here. Uniqueness
    and general [f_j (0)] are not proved here.

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import PartialIncrement.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiZero.
Local Open Scope hierarchy_scope.

(** * 1. Step 7's constants *)

Section Constants.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (M r : R) (n' m : nat) (hM : 0 < M) (hr : 0 < r).

  Local Notation K := (INR n' * INR m * M).
  Local Notation ρ := (r / (r + 3 * K)).
  Local Notation s := (r * r / (6 * (r + INR m * M * (r + 3 * INR n')))).

  Let hK : 0 ≤ K.
  Proof.
    apply Rmult_le_pos; [apply Rmult_le_pos; apply INR_nonneg|exact (Rlt_le_incl _ _ hM)].
  Qed.

  Let hrK : 0 < r + 3 * K.
  Proof. linarith. Qed.

  Let hD : 0 < r + INR m * M * (r + 3 * INR n').
  Proof.
    pose proof (INR_nonneg n'). pose proof (INR_nonneg m).
    assert (h3 : 0 ≤ r + 3 * INR n') by linarith.
    pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ (INR_nonneg m) (Rlt_le_incl _ _ hM)) h3).
    linarith.
  Qed.

  (** [0 < ρ ≤ 1]. *)
  Lemma ck_radius_rho_pos : 0 < ρ.
  Proof. exact (Rmult_lt_0_compat _ _ hr (Rinv_pos _ hrK)). Qed.

  Lemma ck_radius_rho_le : ρ ≤ 1.
  Proof. refine (OrderedSquares.div_le_of_le_mult r 1 _ hrK _). linarith. Qed.

  (** [3 a' M ≤ r], with [a' = n' m ρ]. *)
  Lemma ck_radius_aM : 3 * (INR n' * INR m * ρ * M) ≤ r.
  Proof.
    assert (e : 3 * (INR n' * INR m * ρ * M) = (3 * K * r) / (r + 3 * K)).
    { cfield_paths. intros p. rewrite p in hrK. linarith. }
    rewrite e. refine (OrderedSquares.div_le_of_le_mult _ _ _ hrK _).
    pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hr) (Rlt_le_incl _ _ hr)).
    assert (e2 : r * (r + 3 * K) = r * r + 3 * K * r) by cring_paths.
    rewrite e2. linarith.
  Qed.

  (** [(1 / ρ + m M) s = r / 6]. *)
  Lemma ck_radius_xi : (1 / ρ + INR m * M) * s = r / 6.
  Proof.
    cfield_paths.
    refine (_, (_, (_, _))); intros p; [rewrite p in hrK|rewrite p in hr| |rewrite p in hD];
      linarith.
  Qed.

  Lemma ck_radius_s_pos : 0 < s.
  Proof.
    refine (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ hr hr) (Rinv_pos _ _)).
    refine (Rmult_lt_0_compat _ _ _ hD). linarith.
  Qed.

  (** The hypothesis [hξ] of [cauchy_kowalevski_zero] at [ω = M]. *)
  Lemma ck_radius_hxi
    : 2 * ((M + M) * (1 / ρ + INR m * M) * s) ≤ M * (r - INR n' * INR m * ρ * M).
  Proof.
    pose proof ck_radius_aM as hA.
    set (A := INR n' * INR m * ρ * M) in *.
    assert (e : 2 * ((M + M) * (1 / ρ + INR m * M) * s)
                = 4 * M * ((1 / ρ + INR m * M) * s)) by cring_paths.
    rewrite e, ck_radius_xi.
    assert (h : 0 ≤ M * (r - 3 * A)).
    { refine (Rmult_le_pos _ _ (Rlt_le_incl _ _ hM) _). linarith. }
    assert (e2 : M * (r - A) = 4 * M * (r / 6) + M * (r - 3 * A) / 3).
    { clearbody A. cfield_paths.
      split; intros p; [assert (q : (0:R) < 6) by linarith|assert (q : (0:R) < 3) by linarith];
        rewrite p in q; linarith. }
    rewrite e2.
    pose proof (Rmult_le_pos _ _ h (Rlt_le_incl _ _ (Rinv_pos 3 ltac:(linarith)))).
    change (M * (r - 3 * A) / 3) with (M * (r - 3 * A) * / 3). linarith.
  Qed.

End Constants.

(** * 2. The theorem with the radius from [M] and [r] *)

Section Radius.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m N : nat}
    (σ : Fin N <~> ck_slot n' m) (M r : R) (hM : 0 < M) (hr : 0 < r)
    (f : Fin m -> (Fin N -> nat) -> R)
    (hf0 : forall j β, mdeg β = 0%nat -> f j β = 0)
    (hfM : forall j β, Rabs (f j β) * pow r (mdeg β) ≤ M).

  Local Notation ρ := (r / (r + 3 * (INR n' * INR m * M))).
  Local Notation s := (r * r / (6 * (r + INR m * M * (r + 3 * INR n')))).
  Local Notation u := (ck_coef σ f).
  Local Notation D x := (sum_fin (S n') (fun i => Rabs (x i))).
  Local Notation ε := (s / (2 * INR (S n') + 2)).

  (** CK2 for [f_j (0) = 0], with [ρ], [ω = M] and [s] of step 7: on the diamond
      [Σ |x_i| < ε] the formal solution sums to functions [u_j] with partial derivatives
      [p_ij], which solve (40) with [u_j (x', 0) = 0]. *)
  Theorem cauchy_kowalevski_zero_radius
    : {uf : Fin m -> (Fin (S n') -> R) -> R &
       {pf : Fin m -> Fin (S n') -> (Fin (S n') -> R) -> R &
        ((forall j x, D x < ε -> mps_sum (u j) x (uf j x))
         * (forall j i x, D x < ε -> rpartial (uf j) x i (pf j i x))
         * (forall j x, D x < ε ->
              mps_sum (f j)
                (fun t => ck_arg x (fun k => uf k x) (fun l k => pf k (inl l) x) (σ t))
                (pf j (inr tt) x))
         * (forall j x, D x < ε -> x (inr tt) = 0 -> uf j x = 0))%type}}.
  Proof.
    pose proof (ck_radius_aM M r n' m hM hr) as hA.
    refine (cauchy_kowalevski_zero σ M r ρ hM (ck_radius_rho_pos M r n' m hM hr)
              (ck_radius_rho_le M r n' m hM hr) _ M s (Rlt_le_incl _ _ hM)
              (ck_radius_s_pos M r n' m hM hr) _ _ f hf0 hfM).
    - linarith.
    - linarith.
    - exact (ck_radius_hxi M r n' m hM hr).
  Qed.

  (** The coefficients of that solution are bounded at the radius [ε]. *)
  Theorem cauchy_kowalevski_zero_radius_bounded
    : {C : R & forall j α, Rabs (u j α) * pow ε (mdeg α) ≤ C}.
  Proof.
    pose proof (ck_radius_aM M r n' m hM hr) as hA.
    refine (cauchy_kowalevski_zero_bounded σ M r ρ hM (ck_radius_rho_pos M r n' m hM hr)
              (ck_radius_rho_le M r n' m hM hr) _ M s (Rlt_le_incl _ _ hM)
              (ck_radius_s_pos M r n' m hM hr) _ (ck_radius_hxi M r n' m hM hr) f hf0 hfM);
      linarith.
  Qed.

End Radius.
