(** Power series in several variables on a polydisc. The geometric
    series in [n] variables: for [0 ≤ q_i < 1],
    [Σ_d Σ_(|α| = d) q^α = Π_i 1 / (1 - q_i)] ([msum_mpow_geom]). In
    [n + 1] variables the part of degree [d] is the Cauchy coefficient
    of [k ↦ t^k] and the parts in [n] variables, so the sum follows by
    induction from Mertens' theorem ([cauchy_product]). Then the bound
    as Gantumur states it: if [ρ_i > 0], [|a_α| ρ^α ≤ M] for every [α]
    and [|x_i| < ρ_i] for each [i], the series converges absolutely at
    [x], with sum at most [M Π_i 1 / (1 - |x_i| / ρ_i)]
    ([mps_abs_cv_polydisc], [mps_cv_polydisc]).

    Original, following Gantumur, MATH 580 Lecture Notes 2 (2011), the
    paragraph before Exercise 11, pp. 6–7 (the series converges
    absolutely where [|z_i - c_i| < r_i]); Lebl, Tasty Bits of Several
    Complex Variables, version 4.4, p. 20, for the geometric series in
    several variables; and docs/hints/05-analysis.md (Power series (c),
    form F3, route step 5).

    Contents:
    1. Monomials, pointwise
    2. The geometric series
    3. Convergence on the polydisc

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets FinSnoc CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Pow Sum.
From Quince.Combinatorics Require Import ListSum.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Series AbsoluteSeries GeometricSeries
  CauchyProduct MultiIndex MultiPowerSeries.
Local Open Scope hierarchy_scope.

(** * 1. Monomials, pointwise *)

Lemma mpow_ext {n : nat} (x y : Fin n -> R) (a : Fin n -> nat) (h : forall i, x i = y i)
  : mpow x a = mpow y a.
Proof. apply prod_fin_ext; intros i. rewrite h. reflexivity. Qed.

(** * 2. The geometric series *)

(** The part of degree [d] in [n + 1] variables is a Cauchy coefficient. *)
Lemma msum_mpow_succ `{ua : Univalence} (n d : nat) (q : Fin (S n) -> R)
  : msum (S n) d (mpow q)
    = cauchy_coef (pow (q (inr tt))) (fun j => msum n j (mpow (fun i => q (inl i)))) d.
Proof.
  rewrite msum_succ. unfold cauchy_coef. apply sum_eq; intros k _.
  rewrite <- msum_scal. apply msum_ext; intros α _.
  change (mpow q (fin_snoc α k))
    with (mpow (fun i => q (inl i)) α * pow (q (inr tt)) k).
  cring_paths.
Qed.

Lemma msum_zero_vars_sum `{lem : ExcludedMiddle} `{ua : Univalence} (F : (Fin 0 -> nat) -> R)
  : infinite_sum (fun d => msum 0 d F) (F (fun i => Empty_rec i)).
Proof.
  apply (Un_cv_ext (fun _ => F (fun i => Empty_rec i))); [| apply Un_cv_const].
  intros N. induction N as [| N IH].
  - change (F (fun i => Empty_rec i) = 0 + F (fun i => Empty_rec i)). cring_paths.
  - rewrite tech5, <- IH. change (F (fun i => Empty_rec i) = F (fun i => Empty_rec i) + 0).
    cring_paths.
Qed.

Theorem msum_mpow_geom `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (q : Fin n -> R)
  (h0 : forall i, 0 ≤ q i) (h1 : forall i, q i < 1)
  : infinite_sum (fun d => msum n d (mpow q)) (prod_fin n (fun i => / (1 - q i))).
Proof.
  induction n as [| n IH].
  - exact (msum_zero_vars_sum (mpow q)).
  - rewrite prod_fin_succ.
    refine (infinite_sum_ext _ _ _ (fun d => (msum_mpow_succ n d q)^) _).
    assert (ht : Rabs (q (inr tt)) < 1) by (rewrite (Rabs_right _ (h0 _)); apply h1).
    pose proof (cauchy_product _ _ _ _ _ (geometric_abs _ ht) (GP_infinite _ ht)
                  (IH (fun i => q (inl i)) (fun i => h0 _) (fun i => h1 _))) as P.
    rewrite Rmult_comm in P. exact P.
Qed.

(** * 3. Convergence on the polydisc *)

Section Polydisc.

  Context {n : nat} (a : (Fin n -> nat) -> R) (rho : Fin n -> R) (M : R) (hrho : forall i, 0 < rho i)
    (x : Fin n -> R).

  Let q `{lem : ExcludedMiddle} `{ua : Univalence} : Fin n -> R := fun i => Rabs (x i) / rho i.

  Let q0 `{lem : ExcludedMiddle} `{ua : Univalence} (i : Fin n) : 0 ≤ q i.
  Proof. apply Rmult_le_pos; [apply Rabs_pos | apply Rlt_le_incl, Rinv_pos, hrho]. Qed.

  Let q1 `{lem : ExcludedMiddle} `{ua : Univalence} (hx : forall i, Rabs (x i) < rho i) (i : Fin n) : q i < 1.
  Proof.
    assert (rn : rho i <> 0). { intros e. pose proof (hrho i). rewrite e in X. linarith. }
    assert (e : q i = 1 - (rho i - Rabs (x i)) * / rho i).
    { unfold q. cfield_paths. exact rn. }
    rewrite e. pose proof (Rmult_lt_0_compat _ _ (Rlt_minus_pos _ _ (hx i)) (Rinv_pos _ (hrho i))).
    linarith.
  Qed.

  Lemma mhom_abs_bound_polydisc `{lem : ExcludedMiddle} `{ua : Univalence}
      (hM : forall α, Rabs (a α) * mpow rho α ≤ M) (d : nat)
    : mhom (fun α => Rabs (a α)) d (fun i => Rabs (x i)) ≤ M * msum n d (mpow q).
  Proof.
    unfold mhom. rewrite <- msum_scal. apply msum_le; intros α.
    rewrite (mpow_ext (fun i => Rabs (x i)) (fun i => rho i * q i) α).
    - rewrite mpow_mult, Rmult_assoc. apply Rmult_le_compat_r; [| exact (hM α)].
      apply mpow_nonneg; exact q0.
    - intros i. assert (rn : rho i <> 0).
      { intros e. pose proof (hrho i). rewrite e in X. linarith. }
      unfold q. cfield_paths. exact rn.
  Qed.

  Theorem mps_abs_cv_polydisc `{lem : ExcludedMiddle} `{ua : Univalence}
      (hM : forall α, Rabs (a α) * mpow rho α ≤ M) (hx : forall i, Rabs (x i) < rho i)
    : {s : R & (infinite_sum (fun d => mhom (fun α => Rabs (a α)) d (fun i => Rabs (x i))) s
                * (s ≤ M * prod_fin n (fun i => / (1 - Rabs (x i) / rho i))))%type}.
  Proof.
    pose proof (infinite_sum_scal M _ _ (msum_mpow_geom n q q0 (q1 hx))) as G.
    destruct (sum_cv_compare _ _ (fun d => transport (fun t => t ≤ _)
                (Rabs_right _ (mhom_abs_nonneg a d x))^ (mhom_abs_bound_polydisc hM d)) _ G)
      as [s hs].
    exists s. split; [exact hs |].
    exact (infinite_sum_le _ _ _ _ (mhom_abs_bound_polydisc hM) hs G).
  Qed.

  Theorem mps_cv_polydisc `{lem : ExcludedMiddle} `{ua : Univalence}
      (hM : forall α, Rabs (a α) * mpow rho α ≤ M) (hx : forall i, Rabs (x i) < rho i)
      : {s : R & mps_sum a x s}.
  Proof.
    destruct (mps_abs_cv_polydisc hM hx) as [l [hl _]].
    exact (sum_cv_compare _ _ (fun d => mhom_abs_le a d x) l hl).
  Qed.

End Polydisc.
