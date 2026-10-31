(** Two equations over ℕ merged into one. A conjunction [p₁ = q₁ ∧
    p₂ = q₂] holds exactly when [2p₁q₁ + 2p₂q₂ = p₁² + q₁² + p₂² + q₂²]
    ([nat_sq_and]), Proposition 4.1 for two pairs: over ℤ this is
    [(p₁ - q₁)² + (p₂ - q₂)² = 0], which ℕ's truncated subtraction
    cannot state. A disjunction [p₁ = q₁ ∨ p₂ = q₂] holds exactly when
    [p₁p₂ + q₁q₂ = p₁q₂ + q₁p₂] ([nat_prod_or]), over ℤ
    [(p₁ - q₁)(p₂ - q₂) = 0]. [DioSingle] uses both to reduce a formula
    of Diophantine logic to one equation.

    Original, following Larchey-Wendling and Forster, "Hilbert's
    tenth problem in Coq (extended version)", LMCS 18:1 (2022),
    section 4, Proposition 4.1, pp. 35:12-35:13. The source proves it
    in its Appendix D, not read here; these proofs write the larger
    side as the smaller plus a gap and expand by hand, since [Logic/]
    has no [ring] tactic.

    Contents:
    1. Sums of squares
    2. Products

    Layer: Logic.
    Dependencies: Combinatorics NatDivModLaws; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivModLaws.

Local Open Scope nat_scope.

(** * 1. Sums of squares *)

Local Lemma nat_add_sq_aux (a b c : nat)
  : a + ((a + b) + (b + c)) = ((a + b) + (a + b)) + c.
Proof.
  rewrite (nat_add_assoc a), (nat_add_assoc _ b c), (nat_add_assoc (a + b) a b).
  rewrite (nat_add_comm (a + b) a). reflexivity.
Qed.

(** [p² + (p + d)² = 2p(p + d) + d²]. *)
Lemma nat_sq_gap (p d : nat)
  : p * p + (p + d) * (p + d) = (p * (p + d) + p * (p + d)) + d * d.
Proof.
  rewrite nat_dist_r, !nat_dist_l, (nat_mul_comm d p). apply nat_add_sq_aux.
Qed.

Example nat_sq_gap_two_five : 2 * 2 + 5 * 5 = (2 * 5 + 2 * 5) + 3 * 3 := nat_sq_gap 2 3.

(** [p² + q²] exceeds [2pq] by a square, which is [0] only when [p = q]. *)
Lemma nat_sq_split (p q : nat)
  : {d : nat & prod (p * p + q * q = (p * q + p * q) + d * d) (d = 0 -> p = q)}.
Proof.
  destruct (leq_dichotomy p q) as [l | l].
  - destruct (equiv_leq_add p q l) as [k hk]. destruct hk, (nat_add_comm p k).
    exists k. split; [exact (nat_sq_gap p k) | intro h; destruct h^; exact (nat_add_zero_r p)^].
  - destruct (equiv_leq_add q p (leq_succ_l l)) as [k hk]. destruct hk, (nat_add_comm q k).
    exists k. split.
    + rewrite (nat_add_comm ((q + k) * (q + k))), (nat_mul_comm (q + k) q).
      exact (nat_sq_gap q k).
    + intro h; destruct h^; exact (nat_add_zero_r q).
Qed.

Local Lemma nat_sq_zero (d : nat) : d * d = 0 -> d = 0.
Proof.
  destruct d as [|d]; [exact idmap |].
  intro h; cbn in h; exact (Empty_rec (neq_nat_zero_succ _ h^)).
Qed.

Local Lemma nat_add_zero_l_inv (a b : nat) : a + b = 0 -> a = 0.
Proof.
  destruct a as [|a]; [exact (fun _ => idpath) |].
  intro h; exact (Empty_rec (neq_nat_zero_succ _ h^)).
Qed.

Local Lemma nat_add_cancel_zero (x y : nat) : x = x + y -> y = 0.
Proof.
  intro h. apply (isinj_nat_add_l x). exact (h^ @ (nat_add_zero_r x)^).
Qed.

Local Lemma nat_add_gap (t1 t2 e1 e2 : nat)
  : t1 + t2 = (t1 + e1) + (t2 + e2) -> e1 + e2 = 0.
Proof.
  intro h. apply (nat_add_cancel_zero (t1 + t2)). refine (h @ _).
  rewrite <- !nat_add_assoc. apply ap. rewrite !nat_add_assoc.
  apply (ap (fun x => x + e2)). apply nat_add_comm.
Qed.

(** Proposition 4.1 for two pairs. *)
Theorem nat_sq_and (p1 q1 p2 q2 : nat)
  : (p1 * q1 + p1 * q1) + (p2 * q2 + p2 * q2) = (p1 * p1 + q1 * q1) + (p2 * p2 + q2 * q2)
    <-> prod (p1 = q1) (p2 = q2).
Proof.
  split.
  - destruct (nat_sq_split p1 q1) as [d1 [e1 h1]], (nat_sq_split p2 q2) as [d2 [e2 h2]].
    rewrite e1, e2. intro h. pose (z := nat_add_gap _ _ _ _ h).
    split; [apply h1, nat_sq_zero, (nat_add_zero_l_inv _ _ z)
           | apply h2, nat_sq_zero, (nat_add_zero_l_inv _ _ (nat_add_comm _ _ @ z))].
  - intros [[] []]. reflexivity.
Qed.

(** * 2. Products *)

Local Lemma nat_prod_gap (a d x y : nat)
  : a * x + (d + a) * y = a * y + (d + a) * x -> d * y = d * x.
Proof.
  rewrite !nat_dist_r. intro h. apply (isinj_nat_add_l (a * x + a * y)).
  refine (_ @ h @ _).
  - rewrite <- !nat_add_assoc. apply ap. apply nat_add_comm.
  - rewrite (nat_add_comm (a * x)), <- !nat_add_assoc. apply ap.
    rewrite nat_add_comm. reflexivity.
Qed.

(** With [a ≠ d + a], [d] is positive and cancels. *)
Local Lemma nat_prod_cancel (a d x y : nat) (h : a * x + (d + a) * y = a * y + (d + a) * x)
  (n : d + a <> a)
  : y = x.
Proof.
  destruct d as [|d]; [exact (Empty_rec (n idpath)) |].
  exact (isinj_nat_mul_l d.+1 _ y x (nat_prod_gap a d.+1 x y h)).
Qed.

Theorem nat_prod_or (p1 q1 p2 q2 : nat)
  : p1 * p2 + q1 * q2 = p1 * q2 + q1 * p2 <-> (p1 = q1) + (p2 = q2).
Proof.
  split.
  - intro h. destruct (dec_paths p1 q1) as [e | n]; [exact (inl e) | right].
    destruct (leq_dichotomy p1 q1) as [l | l].
    + destruct (equiv_leq_add p1 q1 l) as [k hk]. destruct hk.
      exact (nat_prod_cancel p1 k p2 q2 h (fun e => n e^))^.
    + destruct (equiv_leq_add q1 p1 (leq_succ_l l)) as [k hk]. destruct hk.
      refine (nat_prod_cancel q1 k q2 p2 _ n).
      exact (nat_add_comm _ _ @ h @ nat_add_comm _ _).
  - intros [[] | []]; [apply nat_add_comm | reflexivity].
Qed.
