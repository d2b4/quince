(** Improper integrals over the whole line: [is_improper f l] holds when
    [f] is integrable on every [[A, B]] and the integrals tend to [l]
    as [A] falls and [B] grows together; [is_improper_to f b l] is the
    half-line [(-∞, b]]. The whole-line integral is unique, and a
    function with improper integrals over [(-∞, a]] and [[a, ∞)] has
    their sum over the line. Along [[-n, n]] the integrals tend to the
    improper integral.

    Original; the joint limit is the textbook definition; nothing is
    copied.

    Contents:
    1. The left half-line and the whole line
    2. Uniqueness
    3. From the two half-lines

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Order Inequalities Dist MinMax Archimedean.
From Quince.Analysis Require Import Sequences UniformContinuity Integral IntegralAdditive Improper.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** * 1. The left half-line and the whole line *)

Definition is_improper_to `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (b l : R) : Type
  := prod (forall A, A ≤ b -> Riemann_integrable f A b)
          (forall eps, 0 < eps -> merely {K : R & forall A (pr : Riemann_integrable f A b),
                                           A ≤ K -> Rdist (RiemannInt f A b pr) l < eps}).

Definition is_improper `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (l : R) : Type
  := prod (forall A B, A ≤ B -> Riemann_integrable f A B)
          (forall eps, 0 < eps -> merely {K : R & forall A B (pr : Riemann_integrable f A B),
                                           A ≤ - K -> K ≤ B -> Rdist (RiemannInt f A B pr) l < eps}).

Lemma Ropp_le_swap `{lem : ExcludedMiddle} `{ua : Univalence} (x K : R) : - x ≤ K -> - K ≤ x.
Proof. intro. linarith. Qed.

(** * 2. Uniqueness *)

Lemma improper_unique `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (l m : R) : is_improper f l -> is_improper f m -> l = m.
Proof.
  intros [pf hl] [_ hm]. apply cond_eq. intros eps he.
  refine (Trunc_rec _ (hl _ (Rhalf_pos eps he))). intros [K1 h1].
  refine (Trunc_rec _ (hm _ (Rhalf_pos eps he))). intros [K2 h2].
  set (K := past 0 K1 K2).
  assert (AB : - K ≤ K).
  { exact (Rle_trans _ _ _ (Ropp_le_0 _ (past_a 0 K1 K2)) (past_a 0 K1 K2)). }
  pose proof (pf (- K) K AB) as pr.
  refine (Rdist_halves l (RiemannInt f (- K) K pr) m eps _ _).
  - refine (Rlt_rewrite_l (Rdist_sym _ _) (h1 _ _ pr _ (past_1 0 K1 K2))).
    exact (Ropp_le_contravar _ _ (past_1 0 K1 K2)).
  - refine (h2 _ _ pr _ (past_2 0 K1 K2)).
    exact (Ropp_le_contravar _ _ (past_2 0 K1 K2)).
Qed.

(** Along the symmetric intervals [[-n, n]] the integrals tend to the
    improper integral. *)
Lemma improper_sym_cv `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (l : R) (h : is_improper f l)
  (pr : forall n : nat, Riemann_integrable f (- INR n) (INR n))
  : Un_cv (fun n => RiemannInt f (- INR n) (INR n) (pr n)) l.
Proof.
  intros eps pe. pose proof (snd h eps pe) as w. strip_truncations. destruct w as [K hK].
  pose proof (archimedes K) as a. strip_truncations. destruct a as [N hN].
  refine (tr (N; fun n p => hK _ _ (pr n) _ _)); pose proof (INR_le N n p); linarith.
Qed.

(** * 3. From the two half-lines *)

Lemma integrable_around `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a : R)
  (pl : forall A, A ≤ a -> Riemann_integrable f A a)
  (pr : forall B, a ≤ B -> Riemann_integrable f a B)
  : forall A B, A ≤ B -> Riemann_integrable f A B.
Proof.
  intros A B AB. destruct (Rle_lt_dec A a) as [Aa | aA].
  - destruct (Rle_lt_dec a B) as [aB | Ba].
    + exact (Riemann_integrable_concat f A a B (pl A Aa) (pr B aB)).
    + exact (Riemann_integrable_sub_l f A a B AB (Rlt_le_incl _ _ Ba) (pl A Aa)).
  - pose proof (Rlt_le_incl _ _ aA) as aA'.
    exact (Riemann_integrable_sub_r f a B A aA' AB (pr B (Rle_trans _ _ _ aA' AB))).
Qed.

Theorem improper_of_halves `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a l1 l2 : R)
  : is_improper_to f a l1 -> is_improper_from f a l2 -> is_improper f (l1 + l2).
Proof.
  intros [pl h1] [pr h2].
  refine (integrable_around f a pl pr, fun eps he => _).
  refine (Trunc_rec _ (h1 _ (Rhalf_pos eps he))). intros [K1 hK1].
  refine (Trunc_functor (-1) _ (h2 _ (Rhalf_pos eps he))). intros [B1 hB1].
  set (K := Rmax (Rmax (- K1) B1) (Rmax a (- a))).
  exists K. intros A B p hA hB.
  pose proof (Rle_trans _ _ _ (Rmax_l _ _) (Rmax_l _ _) : - K1 ≤ K) as k1.
  pose proof (Rle_trans _ _ _ (Rmax_r _ _) (Rmax_l _ _) : B1 ≤ K) as k2.
  pose proof (Rle_trans _ _ _ (Rmax_l _ _) (Rmax_r _ _) : a ≤ K) as k3.
  pose proof (Rle_trans _ _ _ (Rmax_r _ _) (Rmax_r _ _) : - a ≤ K) as k4.
  pose proof (Rle_trans _ _ _ hA (Ropp_le_swap _ _ k4)) as Aa.
  pose proof (Rle_trans _ _ _ k3 hB) as aB.
  rewrite <- (RiemannInt_Chasles f A a B (pl A Aa) (pr B aB) p).
  refine (Rle_lt_trans _ _ _ (Rdist_plus _ _ _ _) _).
  refine (Rlt_rewrite_r (Rhalf_sum eps) (Rplus_lt_compat _ _ _ _ _ _)).
  - exact (hK1 A _ (Rle_trans _ _ _ hA (Ropp_le_swap _ _ k1))).
  - exact (hB1 B _ (Rle_trans _ _ _ k2 hB)).
Qed.

Example is_improper_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (l : R)
  : is_improper f l
    = prod (forall A B, A ≤ B -> Riemann_integrable f A B)
           (forall eps, 0 < eps -> merely {K : R & forall A B (pr : Riemann_integrable f A B),
                                            A ≤ - K -> K ≤ B -> Rdist (RiemannInt f A B pr) l < eps})
  := idpath.
