(** Polynomial bounds on functions [nat -> nat]. [poly_bounded f] says
    [f = O(n^d)] for some [d]. Then [f n ≤ b + c n^d] for every [n],
    with [b] the largest value of [f] below the start of the bound, and
    polynomial bounds compose: [g (f n) ≤ b + c₂ (c₁ n^d₁)^d₂], which is
    [O(n^(d₁ d₂))]. No monotonicity of [f] or [g] is needed. Every
    polynomial bound is one by a monotone polynomial [c (n + 1)^d], and
    polynomial bounds are closed under sums and lower functions.

    Original, following Balbach, "The Cook-Levin theorem" (Archive of
    Formal Proofs, release 2026-02-06), section 2.1.4, [big-oh-poly],
    [big-oh-poly-offset] and [big-oh-poly-composition]. Balbach's
    [big-oh-poly-offset] also gives [d > 0]: [poly_bounded_offset]
    leaves it out, and [poly_bounded_offset_pos] adds it. Statements only; the proofs are written here. The monotone bound of section 3
    is the form of Gäher and Kunze, "Mechanising complexity theory: the
    Cook-Levin theorem in Coq", ITP 2021, Definition 1 (p. 5).

    Contents:
    1. The largest value below a bound
    2. Polynomial bounds
    3. Bounds by a monotone polynomial

    Layer: Complexity.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Combinatorics Require Import ChoiceBelow.
From Quince.Complexity Require Import Asymptotic AsymptoticSmall.

Local Open Scope hierarchy_scope.

(** * 1. The largest value below a bound

    [max_below] and [le_max_below] are in [Combinatorics/ChoiceBelow]. *)

(** * 2. Polynomial bounds *)

(** [f] is polynomially bounded: [f = O(n^d)] for some [d] (Balbach's
    [big-oh-poly]). *)
Definition poly_bounded `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> nat) : HProp
  := Build_HProp (merely {d : nat & big_o_nat f (fun n => nat_pow n d)}).

(** A constant is polynomially bounded, at [d = 0]. *)
Example poly_bounded_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : nat) : poly_bounded (fun _ => c).
Proof.
  refine (tr (0%nat; snd (big_o_nat_iff _ _) (tr (c; eventually_always _ (fun n => _))))).
  cbn. rewrite nat_mul_one_r. exact (leq_refl c).
Qed.

(** A polynomial bound holds everywhere, up to an added constant
    (Balbach's [big-oh-poly-offset], without its [d > 0]). *)
Lemma poly_bounded_offset `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> nat)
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

(** The same with a positive exponent, as Balbach's [big-oh-poly-offset]
    states it: [n^d ≤ 1 + n^(d+1)]. *)
Lemma poly_bounded_offset_pos `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> nat)
  : poly_bounded f
    -> merely {b : nat & {c : nat & {d : nat
         & ((0 < d)%nat * forall n, (f n <= b + c * nat_pow n d)%nat)%type}}}.
Proof.
  intro p. pose proof (poly_bounded_offset f p) as q. clear p. strip_truncations.
  destruct q as [b [c [d q]]].
  refine (tr (b + c; c; S d; (_, fun n => leq_trans (q n) _)))%nat.
  rewrite <- nat_add_assoc. apply nat_add_l_monotone.
  destruct n as [|m].
  - refine (leq_trans (nat_mul_l_monotone c (_ : (nat_pow 0 d <= 1)%nat)) _).
    rewrite nat_pow_zero_l. destruct (dec (d = 0%nat)); [exact (leq_refl _) | exact (leq_zero_l _)].
  - exact (leq_trans (nat_mul_l_monotone c (nat_pow_l_monotone m (leq_succ_r (leq_refl d))))
             (leq_add_l _ _)).
Qed.

(** Polynomial bounds compose (Balbach's [big-oh-poly-composition]). *)
Lemma poly_bounded_compose `{lem : ExcludedMiddle} `{ua : Univalence} (f g : nat -> nat)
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

(** * 3. Bounds by a monotone polynomial *)

(** [c (n + 1)^d], monotone in [n] and positive at [0]. *)
Definition poly_bound (c d n : nat) : nat := (c * nat_pow (S n) d)%nat.

Example poly_bound_2_1_3 : poly_bound 2 1 3 = 8%nat := idpath.

Lemma poly_bound_monotone (c d : nat) {n m : nat} (h : (n <= m)%nat)
  : (poly_bound c d n <= poly_bound c d m)%nat.
Proof.
  exact (nat_mul_l_monotone c (nat_pow_r_monotone d (leq_succ h))).
Qed.

(** A function below [c (n + 1)^d] is polynomially bounded: for
    [n ≥ 1], [(n + 1)^d ≤ 2^d n^d]. *)
Lemma poly_bounded_of_le `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> nat) (c d : nat)
  (h : forall n, (f n <= poly_bound c d n)%nat) : poly_bounded f.
Proof.
  refine (tr (d; snd (big_o_nat_iff _ _) (tr (c * nat_pow 2 d; tr (1%nat; fun n hn => _)))))%nat.
  cbn. refine (leq_trans (h n) _).
  unfold poly_bound. rewrite <- nat_mul_assoc. refine (nat_mul_l_monotone c _).
  rewrite <- nat_pow_mul_l. refine (nat_pow_r_monotone d _).
  cbn. rewrite nat_add_zero_r. exact (nat_add_r_monotone n hn).
Qed.

Lemma poly_bounded_poly_bound `{lem : ExcludedMiddle} `{ua : Univalence}
  (c d : nat) : poly_bounded (poly_bound c d).
Proof. exact (poly_bounded_of_le _ c d (fun n => leq_refl _)). Qed.

(** Every polynomial bound is one by a monotone polynomial (Gäher and
    Kunze's form of Definition 1). *)
Lemma poly_bounded_le_poly_bound `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> nat)
  : poly_bounded f -> merely {c : nat & {d : nat & forall n, (f n <= poly_bound c d n)%nat}}.
Proof.
  intro p. pose proof (poly_bounded_offset f p) as q. clear p. strip_truncations.
  destruct q as [b [c [d q]]]. refine (tr (b + c; d; fun n => leq_trans (q n) _))%nat.
  unfold poly_bound. rewrite nat_dist_r.
  assert (h1 : (1 <= nat_pow (S n) d)%nat).
  { rewrite <- (nat_pow_one_l d). exact (nat_pow_r_monotone d (leq_succ (leq_zero_l n))). }
  exact (nat_add_monotone (leq_mul_r b _ 0 h1)
           (nat_mul_l_monotone c (nat_pow_r_monotone d (leq_succ_r (leq_refl n))))).
Qed.

Lemma poly_bounded_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : nat -> nat) (h : forall n, (f n <= g n)%nat)
  : poly_bounded g -> poly_bounded f.
Proof.
  intro p. pose proof (poly_bounded_le_poly_bound g p) as q. clear p. strip_truncations.
  destruct q as [c [d q]]. exact (poly_bounded_of_le f c d (fun n => leq_trans (h n) (q n))).
Qed.

Lemma poly_bounded_id `{lem : ExcludedMiddle} `{ua : Univalence} : poly_bounded idmap.
Proof.
  refine (poly_bounded_of_le _ 1 1 (fun n => _)).
  unfold poly_bound. rewrite nat_mul_one_l, nat_pow_one_r. exact (leq_succ_r (leq_refl n)).
Qed.

Lemma poly_bounded_add `{lem : ExcludedMiddle} `{ua : Univalence} (f g : nat -> nat)
  : poly_bounded f -> poly_bounded g -> poly_bounded (fun n => f n + g n)%nat.
Proof.
  intros pf pg. pose proof (poly_bounded_le_poly_bound f pf) as qf.
  pose proof (poly_bounded_le_poly_bound g pg) as qg. clear pf pg. strip_truncations.
  destruct qf as [c1 [d1 qf]], qg as [c2 [d2 qg]].
  refine (poly_bounded_of_le _ (c1 + c2) (d1 + d2) (fun n => _)).
  refine (leq_trans (nat_add_monotone (qf n) (qg n)) _). unfold poly_bound. rewrite nat_dist_r.
  refine (nat_add_monotone (nat_mul_l_monotone c1 (nat_pow_l_monotone _ (leq_add_r _ _)))
            (nat_mul_l_monotone c2 (nat_pow_l_monotone _ (leq_add_l _ _)))).
Qed.
