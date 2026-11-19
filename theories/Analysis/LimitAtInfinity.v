(** Limits of real functions at [+∞] and [-∞]. [limit_top F l] says
    [F y] is within any [ε] of [l] for all large [y]; [limit_bot F l]
    is the same for [y ↦ F (- y)]. A limit at [+∞] is unique, and keeps
    a bound on [|F y - F x|] for [y ≥ x]. A Cauchy criterion: if
    [|F y - F x| ≤ e x] for [0 ≤ x ≤ y] and [e x] tends to [0], then
    [F] has a limit at [+∞], the limit of [F n] over the naturals by the
    completeness of [R].

    Original; textbook statements.

    Contents:
    1. Limits at infinity
    2. A Cauchy criterion
    3. Examples

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived Order Inequalities Dist MinMax Archimedean.
From Quince.Analysis Require Import Sequences CauchyComplete ImproperComparison.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** * 1. Limits at infinity *)

Definition limit_top `{lem : ExcludedMiddle} `{ua : Univalence} (F : R -> R) (l : R) : Type
  := forall eps, 0 < eps -> merely {B : R & forall y, B ≤ y -> Rdist (F y) l < eps}.

Definition limit_bot `{lem : ExcludedMiddle} `{ua : Univalence}
    (F : R -> R) (l : R) : Type := limit_top (fun y => F (- y)) l.

Lemma limit_top_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (F : R -> R) (l x c : R) (h : limit_top F l)
  (hb : forall y, x ≤ y -> Rdist (F y) (F x) ≤ c)
  : Rdist l (F x) ≤ c.
Proof.
  apply Rle_of_lt_plus. intros eps he.
  refine (Trunc_rec _ (h eps he)). intros [B hB].
  pose proof (Rmax_l x B) as m1. pose proof (Rmax_r x B) as m2.
  pose proof (Rdist_tri l (F x) (F (Rmax x B))) as t.
  pose proof (hB _ m2) as u. rewrite Rdist_sym in u.
  pose proof (hb _ m1). linarith.
Qed.

Lemma limit_top_unique `{lem : ExcludedMiddle} `{ua : Univalence}
    (F : R -> R) (l m : R) : limit_top F l -> limit_top F m -> l = m.
Proof.
  intros hl hm. apply (fst (Rdist_refl l m)). apply Rle_antisym; [| exact (Rdist_pos l m)].
  apply Rle_of_lt_plus. intros eps he.
  refine (Trunc_rec _ (hl (eps / 2) (Rhalf_pos eps he))). intros [B1 h1].
  refine (Trunc_rec _ (hm (eps / 2) (Rhalf_pos eps he))). intros [B2 h2].
  pose proof (h1 _ (Rmax_l B1 B2)) as u1. pose proof (h2 _ (Rmax_r B1 B2)) as u2.
  rewrite Rdist_sym in u1. pose proof (Rdist_tri l m (F (Rmax B1 B2))). linarith.
Qed.

(** * 2. A Cauchy criterion *)

Section Cauchy.

  Lemma cauchy_nat `{lem : ExcludedMiddle} `{ua : Univalence}
      (F e : R -> R) (he : forall x y, 0 ≤ x -> x ≤ y -> Rdist (F y) (F x) ≤ e x)
      (hv : forall eps, 0 < eps -> merely {K : R & forall x, K ≤ x -> e x < eps})
      : Cauchy_crit (fun n => F (INR n)).
  Proof.
    intros eps hp.
    refine (Trunc_rec _ (hv (eps / 2) (Rhalf_pos eps hp))). intros [K hK].
    refine (Trunc_functor (-1) _ (archimedes K)). intros [N hN].
    exists N. intros n m hn hm.
    pose proof (he _ _ (INR_nonneg N) (INR_le _ _ hn)) as a.
    pose proof (he _ _ (INR_nonneg N) (INR_le _ _ hm)) as b.
    pose proof (hK _ (Rlt_le_incl _ _ hN)) as c.
    rewrite Rdist_sym in b. pose proof (Rdist_tri (F (INR n)) (F (INR m)) (F (INR N))). linarith.
  Qed.

  Theorem limit_top_of_cauchy `{lem : ExcludedMiddle} `{ua : Univalence}
      (F e : R -> R) (he : forall x y, 0 ≤ x -> x ≤ y -> Rdist (F y) (F x) ≤ e x)
      (hv : forall eps, 0 < eps -> merely {K : R & forall x, K ≤ x -> e x < eps})
      : {l : R & limit_top F l}.
  Proof.
    destruct (R_complete _ (cauchy_nat F e he hv)) as [l hl]. exists l.
    intros eps hp.
    refine (Trunc_rec _ (hl (eps / 2) (Rhalf_pos eps hp))). intros [N1 h1].
    refine (Trunc_rec _ (hv (eps / 2) (Rhalf_pos eps hp))). intros [K hK].
    refine (Trunc_functor (-1) _ (archimedes K)). intros [N2 hN2].
    set (N := nat_max N1 N2).
    exists (INR N). intros y hy.
    pose proof (INR_le _ _ (leq_nat_max_r N1 N2) : INR N2 ≤ INR N) as n2.
    pose proof (he _ _ (INR_nonneg N) hy) as a.
    pose proof (hK (INR N) ltac:(linarith)) as b.
    pose proof (h1 N (leq_nat_max_l N1 N2)) as c.
    pose proof (Rdist_tri (F y) l (F (INR N))). linarith.
  Qed.

End Cauchy.

(** * 3. Examples *)

(** A constant function tends to its value at both ends. *)
Example limit_top_const `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : R) : limit_top (fun _ => c) c
  := fun eps he => tr (0; fun y _ => Rlt_rewrite_l (Rdist_eq c)^ he).

Example limit_bot_const `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : R) : limit_bot (fun _ => c) c := limit_top_const c.
