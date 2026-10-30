(** Polynomial bounds on functions [nat -> nat]. [poly_bounded f] says
    [f = O(n^d)] for some [d]. Then [f n ≤ b + c n^d] for every [n],
    with [b] the largest value of [f] below the start of the bound, and
    polynomial bounds compose: [g (f n) ≤ b + c₂ (c₁ n^d₁)^d₂], which is
    [O(n^(d₁ d₂))]. No monotonicity of [f] or [g] is needed.

    Original, following Balbach, "The Cook-Levin theorem" (Archive of
    Formal Proofs, release 2026-02-06), section 2.1.4, [big-oh-poly],
    [big-oh-poly-offset] and [big-oh-poly-composition]. Statements
    only; the proofs are written here.

    Contents:
    1. The largest value below a bound
    2. Polynomial bounds

    Layer: Complexity.
    Dependencies: Complexity Asymptotic, AsymptoticSmall; Hierarchy
    Operations, Notations; HoTT Basics, Types, Truncations,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Complexity Require Import Asymptotic AsymptoticSmall.

Local Open Scope hierarchy_scope.

(** * 1. The largest value below a bound *)

(** The largest of [f 0], ..., [f (m - 1)], and [0] for [m = 0]. *)
Fixpoint max_below (f : nat -> nat) (m : nat) : nat
  := match m with
     | O => O
     | S m => nat_max (max_below f m) (f m)
     end.

Example max_below_id : max_below (fun n => n) 3 = 2%nat := idpath.

Lemma le_max_below (f : nat -> nat) (m n : nat) : (n < m)%nat -> (f n <= max_below f m)%nat.
Proof.
  induction m as [|m IH]; intro h.
  - contradiction (not_lt_zero_r _ h).
  - cbn. destruct (leq_succ_dichotomy h) as [p | l].
    + rewrite (ap nat_pred p : n = m). exact (leq_nat_max_r _ _).
    + exact (leq_trans (IH l) (leq_nat_max_l _ _)).
Qed.

(** * 2. Polynomial bounds *)

(** [f] is polynomially bounded: [f = O(n^d)] for some [d] (Balbach's
    [big-oh-poly]). *)
Definition poly_bounded (f : nat -> nat) : HProp
  := Build_HProp (merely {d : nat & big_o_nat f (fun n => nat_pow n d)}).

(** A constant is polynomially bounded, at [d = 0]. *)
Example poly_bounded_const (c : nat) : poly_bounded (fun _ => c).
Proof.
  refine (tr (0%nat; snd (big_o_nat_iff _ _) (tr (c; eventually_always _ (fun n => _))))).
  cbn. rewrite nat_mul_one_r. exact (leq_refl c).
Qed.

(** A polynomial bound holds everywhere, up to an added constant. *)
Lemma poly_bounded_offset (f : nat -> nat)
  : poly_bounded f
    -> merely {b : nat & {c : nat & {d : nat & forall n, (f n <= b + c * nat_pow n d)%nat}}}.
Proof.
  intro p. strip_truncations. destruct p as [d p].
  pose proof (fst (big_o_nat_iff _ _) p) as q. clear p. strip_truncations. destruct q as [c q].
  strip_truncations. destruct q as [N q].
  refine (tr (max_below f N; c; d; fun n => _)).
  destruct (leq_dichotomy N n) as [l | l].
  - exact (leq_trans (q n l) (leq_add_l _ _)).
  - exact (leq_trans (le_max_below f N n l) (leq_add_r _ _)).
Qed.

(** Polynomial bounds compose (Balbach's [big-oh-poly-composition]). *)
Lemma poly_bounded_compose (f g : nat -> nat)
  : poly_bounded f -> poly_bounded g -> poly_bounded (fun n => g (f n)).
Proof.
  intros pf pg. pose proof (poly_bounded_offset g pg) as og. clear pg.
  strip_truncations. destruct pf as [d1 pf], og as [b [c2 [d2 og]]].
  pose proof (fst (big_o_nat_iff _ _) pf) as q. clear pf. strip_truncations. destruct q as [c1 q].
  refine (tr (d1 * d2; snd (big_o_nat_iff _ _) (tr (b + c2 * nat_pow c1 d2; _))))%nat.
  refine (eventually_map2 _ (fun n => Build_HProp (1 <= n)%nat) _ (fun n h1 h2 => _) q
            (tr (1%nat; fun n hn => hn))); cbn in h1, h2 |- *.
  set (P := nat_pow n (d1 * d2)).
  assert (hP : (1 <= P)%nat).
  { rewrite <- (nat_pow_one_l (d1 * d2)). exact (nat_pow_r_monotone _ h2). }
  assert (h3 : (nat_pow (f n) d2 <= nat_pow c1 d2 * P)%nat).
  { unfold P. rewrite nat_pow_mul_r, <- nat_pow_mul_l. exact (nat_pow_r_monotone _ h1). }
  refine (leq_trans (og (f n)) _).
  refine (leq_trans (nat_add_l_monotone b (nat_mul_l_monotone c2 h3)) _).
  rewrite nat_mul_assoc, nat_dist_r.
  exact (nat_add_r_monotone _ (leq_mul_r b P 0 hP)).
Qed.
