(** Congruence over ℕ without subtraction. [u ≡ v (mod k)] is
    witnessed by [i], [j] with [u + k·i = v + k·j] ([nat_cong]), which
    agrees with equal remainders but needs neither division nor
    truncated subtraction, and is one polynomial equation. It is an
    equivalence relation ([nat_cong_refl], [nat_cong_sym],
    [nat_cong_trans]) compatible with [+], [×] and powers, it can be
    cancelled from sums ([nat_cong_add_cancel]), its modulus can be
    replaced by a divisor ([nat_cong_divisor]) or scaled with both
    sides ([nat_cong_scale]), and [u ≡ 0] says [k ∣ u]
    ([nat_cong_zero_iff]). A number whose square is [1] modulo [k] can
    be cancelled from a multiple of [k] ([nat_cong_unit_divides]).
    Congruent numbers below the modulus are equal ([nat_cong_lt_eq]).

    Original: the congruence laws of any textbook of elementary number
    theory, stated additively for ℕ. Written for the Pell sequences of
    [Logic/PellDivides], after the statements of Mathlib's
    [Nat.ModEq] as used in [Mathlib/NumberTheory/PellMatiyasevic.lean].

    Contents:
    1. The relation
    2. Arithmetic
    3. Divisibility
    4. Below the modulus

    Layer: Combinatorics.
    Dependencies: Combinatorics NatDivides, NatNormalize; HoTT Basics,
    Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivides NatNormalize.

Local Open Scope nat_scope.

(** * 1. The relation *)

Definition nat_cong (k u v : nat) : Type0 := {i : nat & {j : nat & u + k * i = v + k * j}}.

(** [2 ≡ 8 (mod 3)]: [2 + 3·2 = 8 + 3·0]. *)
Example nat_cong_three : nat_cong 3 2 8 := (2; (0; idpath)).

Definition nat_cong_refl (k u : nat) : nat_cong k u u := (0; (0; idpath)).

Definition nat_cong_sym {k u v : nat} : nat_cong k u v -> nat_cong k v u
  := fun c => (c.2.1; (c.1; c.2.2^)).

Definition nat_cong_trans {k u v w : nat}
  : nat_cong k u v -> nat_cong k v w -> nat_cong k u w.
Proof.
  intros [i [j e]] [i' [j' e']]. exists (i + i'), (j + j').
  apply (isinj_nat_add_r v).
  refine ((_ : _ = (u + k * i) + (v + k * i')) @ _); [nat_norm |].
  rewrite e, e'. nat_norm.
Defined. (* data: the witnesses [i], [j] *)

(** [u + k·m ≡ u]. *)
Definition nat_cong_add_mul (k u m : nat) : nat_cong k (u + k * m) u.
Proof. exists 0, m. nat_norm. Defined. (* data: the witnesses [i], [j] *)

(** * 2. Arithmetic *)

Definition nat_cong_add {k u v u' v' : nat}
  : nat_cong k u v -> nat_cong k u' v' -> nat_cong k (u + u') (v + v').
Proof.
  intros [i [j e]] [i' [j' e']]. exists (i + i'), (j + j').
  refine ((_ : _ = (u + k * i) + (u' + k * i')) @ _); [nat_norm |].
  rewrite e, e'. nat_norm.
Defined. (* data: the witnesses [i], [j] *)

Definition nat_cong_add_cancel {k u v w : nat}
  : nat_cong k (u + w) (v + w) -> nat_cong k u v.
Proof.
  intros [i [j e]]. exists i, j. apply (isinj_nat_add_r w).
  refine ((_ : _ = u + w + k * i) @ e @ _); nat_norm.
Defined. (* data: the witnesses [i], [j] *)

Definition nat_cong_mul_r {k u v : nat} (c : nat)
  : nat_cong k u v -> nat_cong k (u * c) (v * c).
Proof.
  intros [i [j e]]. exists (i * c), (j * c).
  refine ((_ : _ = (u + k * i) * c) @ _); [nat_norm |].
  rewrite e. nat_norm.
Defined. (* data: the witnesses [i], [j] *)

Definition nat_cong_mul {k u v u' v' : nat}
  : nat_cong k u v -> nat_cong k u' v' -> nat_cong k (u * u') (v * v').
Proof.
  intros c c'. refine (nat_cong_trans (nat_cong_mul_r u' c) _).
  rewrite (nat_mul_comm v u'), (nat_mul_comm v v'). exact (nat_cong_mul_r v c').
Defined. (* data: the witnesses [i], [j] *)

Definition nat_cong_pow {k u v : nat} (n : nat)
  : nat_cong k u v -> nat_cong k (nat_pow u n) (nat_pow v n).
Proof.
  intro c. induction n as [|n IH]; [exact (nat_cong_refl k 1) |].
  exact (nat_cong_mul c IH).
Defined. (* data: the witnesses [i], [j] *)

Example nat_cong_pow_two : nat_cong 3 (nat_pow 2 2) (nat_pow 8 2)
  := nat_cong_pow 2 nat_cong_three.

(** Both sides and the modulus multiplied by [c]. *)
Definition nat_cong_scale {k u v : nat} (c : nat)
  : nat_cong k u v -> nat_cong (k * c) (u * c) (v * c).
Proof.
  intros [i [j e]]. exists i, j.
  refine ((_ : _ = (u + k * i) * c) @ _); [nat_norm |].
  rewrite e. nat_norm.
Defined. (* data: the witnesses [i], [j] *)

(** * 3. Divisibility *)

(** A congruence modulo [k] holds modulo every divisor of [k]. *)
Definition nat_cong_divisor {k k' u v : nat}
  : (k' | k) -> nat_cong k u v -> nat_cong k' u v.
Proof.
  intros [c ec] [i [j e]]. exists (c * i), (c * j). destruct ec.
  refine ((_ : _ = u + c * k' * i) @ e @ _); nat_norm.
Defined. (* data: the witnesses [i], [j] *)

(** Congruent numbers are divisible by the same divisors of [k]. *)
Definition nat_cong_divides {k u v : nat}
  : nat_cong k u v -> (k | u) -> (k | v).
Proof.
  intros [i [j e]] d. apply (nat_divides_add_l _ _ (k * j)); [exact _ |].
  rewrite <- e. exact _.
Defined. (* data: the witnesses [i], [j] *)

Definition nat_cong_zero_iff (k u : nat) : nat_cong k u 0 <-> (k | u).
Proof.
  split.
  - intro c. exact (nat_cong_divides (nat_cong_sym c) (nat_divides_zero_r k)).
  - intros [c e]. exists 0, c. destruct e. nat_norm.
Defined. (* data: the witnesses [i], [j] *)

(** If [x² ≡ 1 (mod k)] and [k ∣ x·z], then [k ∣ z]. *)
Definition nat_cong_unit_divides {k x z : nat}
  : nat_cong k (x * x) 1 -> (k | x * z) -> (k | z).
Proof.
  intros c d. refine (nat_cong_divides _ (nat_divides_mul_r x d)).
  assert (E : x * (x * z) = x * x * z) by nat_norm; rewrite E; clear E.
  exact (transport (nat_cong k (x * x * z)) (nat_mul_one_l z) (nat_cong_mul_r z c)).
Defined. (* data: the witnesses [i], [j] *)

(** * 4. Below the modulus *)

Lemma nat_cong_lt_le {k u v i j : nat} (e : u + k * i = v + k * j) (hv : v < k) : i <= j.
Proof.
  destruct (leq_dichotomy i j) as [l | l]; [exact l |].
  destruct (equiv_leq_add _ _ l) as [m em]. destruct em.
  assert (E : v = u + k * m + k).
  { apply (isinj_nat_add_r (k * j)). refine (e^ @ _). nat_norm. }
  destruct (lt_irrefl _ (lt_lt_leq_trans hv (transport (fun s => k <= s) E^
    ((equiv_leq_add k _)^-1 (u + k * m; idpath))))).
Qed.

(** Mathlib's [Nat.ModEq] reduced by [Nat.mod_eq_of_lt] on both sides. *)
Theorem nat_cong_lt_eq {k u v : nat} (c : nat_cong k u v) (hu : u < k) (hv : v < k) : u = v.
Proof.
  destruct c as [i [j e]].
  assert (E : i = j) by exact (leq_antisym (nat_cong_lt_le e hv) (nat_cong_lt_le e^ hu)).
  destruct E. exact (isinj_nat_add_r _ _ _ e).
Qed.
