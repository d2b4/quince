(** Which indices the residue of [x_j] modulo [x_n] determines. For
    [a > 1], [0 < i ≤ n] and [j ≤ 2n], [x_j ≡ x_i (mod x_n)] forces
    [j = i] ([pell_x_cong_eq]); with [j ≤ 4n] it forces [j = i] or
    [j + i = 4n] ([pell_x_cong_eq4]), and for any [j] it forces
    [j ≡ i] or [j + i ≡ 0] modulo [4n] ([pell_x_cong_index]). This is
    the step of Matiyasevic's proof that recovers an index from its
    Pell value modulo a larger one.

    Original, following the statements of Mathlib's [eq_of_xn_modEq'] and
    [modEq_of_xn_modEq] in [Mathlib/NumberTheory/PellMatiyasevic.lean]
    (Apache-2.0, at commit 56a005855ea1). Mathlib compares remainders
    under [%] through three lemmas and an exceptional case at
    [a = 2, n = 1]; here [0 < i ≤ n] from the start, residues are
    compared with [nat_cong_lt_eq], and the one case left, [x_n =
    x_i + x_m] with [i, m < n], is ruled out by [x_{n'+1} > 2x_{n'}]
    ([pell_x_two_lt]).

    Contents:
    1. Order and injectivity of [x]
    2. Indices from residues

    Layer: Logic.
    Dependencies: Logic Pell, PellCongruence; Combinatorics
    NatCongruence, NatDivides, NatDivMod, NatNormalize; HoTT Basics,
    Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivides NatDivMod NatNormalize NatCongruence.
From Quince.Logic Require Import Pell PellCongruence.

Local Open Scope nat_scope.

(** * 1. Order and injectivity of [x] *)

Lemma pell_x_inj (a i j : nat) (ha : 1 < a) : pell_x a i = pell_x a j -> i = j.
Proof.
  intro e. destruct (nat_trichotomy i j) as [[l | l] | l]; [| exact l |].
  - destruct (lt_irrefl _ (transport (fun s => s < pell_x a j) e (pell_x_strict a i j ha l))).
  - destruct (lt_irrefl _ (transport (fun s => pell_x a j < s) e (pell_x_strict a j i ha l))).
Qed.

Lemma pell_x_mono (a i j : nat) (ha : 1 < a) : i <= j -> pell_x a i <= pell_x a j.
Proof.
  intro l. destruct (nat_trichotomy i j) as [[l' | l'] | l'].
  - exact (leq_succ_l (pell_x_strict a i j ha l')).
  - destruct l'. exact (leq_refl _).
  - destruct (lt_irrefl _ (lt_lt_leq_trans l' l)).
Qed.

(** [x_i + x_m < x_{n+1}] for [0 < i ≤ n] and [m ≤ n], since
    [x_{n+1} = a·x_n + d·y_n] with [a ≥ 2] and [d·y_n ≥ 1]. *)
Lemma pell_x_two_lt (a n i m : nat) (ha : 1 < a) (hi0 : 0 < i) (hi : i <= n) (hm : m <= n)
  : pell_x a i + pell_x a m < pell_x a (S n).
Proof.
  refine (leq_trans (leq_succ (nat_add_monotone (pell_x_mono a i n ha hi)
    (pell_x_mono a m n ha hm))) _).
  destruct a as [|[|b]]; [destruct (not_lt_zero_r _ ha) | destruct (lt_irrefl _ ha) |].
  destruct (equiv_leq_add 1 (pell_y (S (S b)) n)
    (leq_trans hi0 (leq_trans hi (pell_y_ge _ n (leq_trans _ ha))))) as [y ey].
  rewrite pell_x_succ, pell_d_succ, <- ey.
  apply (equiv_leq_add _ _)^-1.
  exists (pell_x (S (S b)) n * b + y + (b + S b * S (S b)) * S y). nat_norm.
Qed.

(** * 2. Indices from residues *)

(** For [n < j ≤ 2n], the reflected index [m = 2n − j] lies below [n]. *)
Definition nat_reflect_index (n j : nat) (hj : j <= n + n) (gj : n < j)
  : {m : nat & prod (j + m = n + n) (m < n)}.
Proof.
  destruct (equiv_leq_add _ _ hj) as [m em]. exists m. split; [rewrite nat_add_comm; exact em |].
  destruct (equiv_leq_add _ _ gj) as [p ep]. destruct ep.
  apply (equiv_leq_add (S m) n)^-1. exists p. apply (isinj_nat_add_r n).
  refine (_ @ em). nat_norm.
Defined. (* data: the reflected index [m] *)

Example nat_reflect_index_three : (nat_reflect_index 3 4 _ _).1 = 2 := idpath.

Lemma pell_x_cong_zero_lt (a n k : nat) (ha : 1 < a) (hk : k < n)
  : nat_cong (pell_x a n) (pell_x a k) 0 -> Empty.
Proof.
  intro c. assert (ha' : 0 < a) by exact (leq_trans _ ha).
  assert (E := nat_cong_lt_eq c (pell_x_strict a k n ha hk) (pell_x_pos a n ha')).
  exact (lt_irrefl 0 (transport (fun s => 0 < s) E (pell_x_pos a k ha'))).
Qed.

(** Mathlib's [eq_of_xn_modEq] for [0 < i ≤ n], where its exception
    cannot occur. *)
Theorem pell_x_cong_eq (a n i j : nat) (ha : 1 < a) (hi0 : 0 < i) (hin : i <= n)
    (hj : j <= n + n) (h : nat_cong (pell_x a n) (pell_x a j) (pell_x a i))
  : j = i.
Proof.
  assert (ha' : 0 < a) by exact (leq_trans _ ha).
  assert (hn0 : nat_cong (pell_x a n) (pell_x a n) 0)
    by exact (snd (nat_cong_zero_iff _ _) (nat_divides_refl _)).
  destruct (nat_trichotomy i n) as [[li | ei] | gi];
    [| | destruct (lt_irrefl _ (lt_lt_leq_trans gi hin))].
  - destruct (nat_trichotomy j n) as [[lj | ej] | gj].
    + exact (pell_x_inj a j i ha (nat_cong_lt_eq h (pell_x_strict a j n ha lj)
        (pell_x_strict a i n ha li))).
    + destruct ej.
      destruct (pell_x_cong_zero_lt a j i ha li (nat_cong_trans (nat_cong_sym h) hn0)).
    + destruct (nat_reflect_index n j hj gj) as [m [em lm]].
      assert (c : nat_cong (pell_x a n) (pell_x a i + pell_x a m) 0).
      { exact (nat_cong_trans (nat_cong_add (nat_cong_sym h) (nat_cong_refl _ _))
          (snd (nat_cong_zero_iff _ _) (pell_x_reflect a n j m ha' em))). }
      destruct n as [|n]; [destruct (not_lt_zero_r _ li) |].
      assert (E := nat_cong_lt_eq c
        (pell_x_two_lt a n i m ha hi0 (leq_pred' li) (leq_pred' lm)) (pell_x_pos a _ ha')).
      destruct (lt_irrefl 0 (transport (fun s => 0 < s) E
        (lt_lt_leq_trans (pell_x_pos a i ha') (leq_add_r _ _)))).
  - destruct ei. destruct (nat_trichotomy j i) as [[lj | ej] | gj]; [| exact ej |].
    + destruct (pell_x_cong_zero_lt a i j ha lj (nat_cong_trans h hn0)).
    + destruct (nat_reflect_index i j hj gj) as [m [em lm]].
      refine (Empty_rec (pell_x_cong_zero_lt a i m ha lm _)).
      apply (nat_cong_add_cancel (w := pell_x a j)). rewrite nat_add_comm.
      refine (nat_cong_trans (snd (nat_cong_zero_iff _ _) (pell_x_reflect a i j m ha' em)) _).
      exact (nat_cong_sym (nat_cong_trans h hn0)).
Qed.

(** Mathlib's [eq_of_xn_modEq']. *)
Theorem pell_x_cong_eq4 (a n i j : nat) (ha : 1 < a) (hi0 : 0 < i) (hin : i <= n)
    (hj : j <= 4 * n) (h : nat_cong (pell_x a n) (pell_x a j) (pell_x a i))
  : (j = i) + (j + i = 4 * n).
Proof.
  destruct (leq_dichotomy j (n + n)) as [l | l];
    [exact (inl (pell_x_cong_eq a n i j ha hi0 hin l h)) |].
  right. destruct (equiv_leq_add _ _ hj) as [m em].
  assert (hm : m <= n + n).
  { destruct (equiv_leq_add _ _ l) as [p ep]. destruct ep.
    apply (equiv_leq_add m (n + n))^-1. exists (S p). apply (isinj_nat_add_r (S (n + n))).
    refine ((_ : _ = m + (p + S (n + n)) + 1) @ _); [nat_norm |]. rewrite em. nat_norm. }
  assert (E : m = i).
  { refine (pell_x_cong_eq a n i m ha hi0 hin hm (nat_cong_trans _ h)).
    exact (pell_x_reflect4 a n m j (leq_trans _ ha) em). }
  destruct E. rewrite nat_add_comm. exact em.
Qed.

(** Mathlib's [modEq_of_xn_modEq]: [j ≡ i] or [j + i ≡ 0] modulo [4n]. *)
Theorem pell_x_cong_index (a n i j : nat) (ha : 1 < a) (hi0 : 0 < i) (hin : i <= n)
    (h : nat_cong (pell_x a n) (pell_x a j) (pell_x a i))
  : nat_cong (4 * n) j i + nat_cong (4 * n) (j + i) 0.
Proof.
  assert (hn : 0 < 4 * n) by exact (lt_lt_leq_trans hi0 (leq_trans hin _)).
  assert (hr : j mod (4 * n) < 4 * n) by exact (nat_mod_lt_r _ _ hn).
  assert (ej : j = j mod (4 * n) + 4 * n * (j / (4 * n)))
    by exact (nat_div_mod_spec j (4 * n) @ nat_add_comm _ _).
  set (q := j / (4 * n)) in *. set (r := j mod (4 * n)) in *.
  clearbody q r. destruct ej^.
  assert (hx := nat_cong_trans (nat_cong_sym (pell_x_period_mul a n r q (leq_trans _ ha))) h).
  destruct (pell_x_cong_eq4 a n i r ha hi0 hin (leq_succ_l hr) hx) as [e | e]; destruct e.
  - left. exact (nat_cong_add_mul _ _ _).
  - right. apply (snd (nat_cong_zero_iff _ _)). exists (S q). nat_norm.
Qed.
