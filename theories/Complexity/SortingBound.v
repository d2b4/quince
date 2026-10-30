(** Comparison sorting needs [log₂ n!] comparisons: a decision tree
    whose queries compare the keys at two positions and whose leaves
    name the positions in increasing order of key sorts [n] distinct
    keys only if [n! ≤ 2^k], where [k] bounds its comparisons; and some
    order of the keys forces at least [log₂ n!] of them. Then the
    elementary bounds [n! ≤ nⁿ ≤ (n!)⁴] that put [ln n!] in
    [Θ(n ln n)] (in [Complexity/LogFactorial]).

    Original, following Morin, *Open Data Structures (in Java)*,
    edition 0.1G, section 11.1.4, Theorem 11.5, p. 237 (the comparison
    tree has at least [n!] leaves, so some input costs [log(n!)]
    comparisons), and its Exercise 11.11 ([log(n!) = n log n - O(n)]).
    Statements only; the proofs are original. The keys are a
    permutation [s : Fin n <~> Fin n], the relative order of [n]
    distinct keys, as in the source; the leaf reached on [s] must be
    the inverse of [s].

    Contents:
    1. Sorting trees
    2. The lower bound
    3. Factorial bounds

    Layer: Complexity.
    Dependencies: Complexity DecisionTree; Combinatorics FiniteType,
    FiniteClosure, Factorial, Counting; Hierarchy Fin; HoTT Basics,
    Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin.
From Quince.Combinatorics Require Import FiniteType FiniteClosure Factorial Counting.
From Quince.Complexity Require Import DecisionTree.

Local Open Scope nat_scope.

(** * 1. Sorting trees *)

Section Sorting.
  Context `{Funext} (n : nat).

  (** The query [(i, j)] asks whether the key at [i] is below the key
      at [j]. *)
  Definition cmp (q : Fin n * Fin n) (s : Fin n <~> Fin n) : Bool
    := if dec (fin_to_nat (s (fst q)) < fin_to_nat (s (snd q))) then true else false.

  (** A tree sorts when the leaf reached on [s] lists, for each rank
      [k], the position whose key has rank [k]. *)
  Definition IsSortingTree (t : DTree (Fin n * Fin n) (Fin n -> Fin n)) : Type
    := forall (s : Fin n <~> Fin n) (k : Fin n), s (deval cmp t s k) = k.

  (** A sorting tree tells every two orders apart. *)
  Lemma sorting_tree_inj (t : DTree (Fin n * Fin n) (Fin n -> Fin n))
    (ht : IsSortingTree t)
    : forall s s' : Fin n <~> Fin n, deval cmp t s = deval cmp t s' -> s = s'.
  Proof.
    intros s s' p.
    apply path_equiv, path_forall. intro i.
    assert (h1 : deval cmp t s (s i) = i).
    { apply (equiv_inj s). exact (ht s (s i)). }
    pose proof (ht s' (s i)) as h2.
    rewrite <- p, h1 in h2.
    exact h2^.
  Qed.

  (** * 2. The lower bound *)

  (** A sorting tree with at most [k] comparisons on every input has
      [n! ≤ 2^k]: [k ≥ ⌈log₂ n!⌉]. *)
  Theorem sorting_lower_bound (t : DTree (Fin n * Fin n) (Fin n -> Fin n))
    (ht : IsSortingTree t) (k : nat) (hk : forall s, ddepth cmp t s <= k)
    : factorial n <= nat_pow 2 k.
  Proof.
    pose proof (dtree_count cmp t (sorting_tree_inj t ht) k hk) as h.
    rewrite fcard_aut, fcard_fin in h.
    exact h.
  Qed.

  (** Some order of the keys makes a sorting tree compare at least
      [log₂ n!] times. *)
  Corollary sorting_worst_case (t : DTree (Fin n * Fin n) (Fin n -> Fin n))
    (ht : IsSortingTree t)
    : merely {s : Fin n <~> Fin n & factorial n <= nat_pow 2 (ddepth cmp t s)}.
  Proof.
    pose proof (dtree_worst cmp t (sorting_tree_inj t ht) (tr equiv_idmap)) as w.
    strip_truncations. apply tr.
    destruct w as [s hs].
    rewrite fcard_aut, fcard_fin in hs.
    exact (s; hs).
  Qed.
End Sorting.

(** On the identity order, the key at position [0] is below the key at
    position [1]. *)
Example cmp_example `{Funext} : cmp 2 (inl (inr tt), inr tt) equiv_idmap = true
  := idpath.

(** The tree with one comparison sorts two keys. *)
Example sorting_tree_two `{Funext}
  : IsSortingTree 2
      (dnode (inl (inr tt), inr tt) (dleaf idmap)
         (dleaf (fun k => match k with inl _ => inr tt | inr _ => inl (inr tt) end))).
Proof.
  intros s k. unfold cmp; cbn.
  pose proof (equiv_inj s (x := inl (inr tt)) (y := inr tt)) as hne.
  assert (c : forall x : Fin 2, sum (x = inl (inr tt)) (x = inr tt))
    by (intros [[[]|[]]|[]]; [left|right]; reflexivity).
  destruct (c (s (inl (inr tt)))) as [ea|ea], (c (s (inr tt))) as [eb|eb];
    try destruct (inl_ne_inr _ _ (hne (ea @ eb^)));
    destruct k as [[[]|[]]|[]]; rewrite ?ea, ?eb; cbn; rewrite ?ea, ?eb; reflexivity.
Qed.

(** * 3. Factorial bounds *)

Lemma factorial_le_pow (n : nat) : factorial n <= nat_pow n n.
Proof.
  induction n as [|n IH].
  - exact _.
  - rewrite nat_factorial_succ.
    apply nat_mul_l_monotone.
    exact (leq_trans IH (nat_pow_r_monotone n (leq_succ_r (leq_refl n)))).
Qed.

(** [(a + 1)^m a! ≤ (a + m)!]: the top [m] factors of [(a + m)!] are
    each at least [a + 1]. *)
Lemma pow_succ_le_factorial (a m : nat)
  : nat_pow (S a) m * factorial a <= factorial (a + m).
Proof.
  induction m as [|m IH].
  - cbn. rewrite nat_add_zero_r, nat_add_zero_r. exact _.
  - rewrite nat_add_succ_r, nat_factorial_succ.
    change (nat_pow (S a) (S m)) with (S a * nat_pow (S a) m).
    rewrite <- nat_mul_assoc.
    exact (nat_mul_monotone (leq_succ (leq_add_r a m)) IH).
Qed.

(** Every [n] is [h + h] or [h + h + 1]. *)
Lemma nat_half_split (n : nat) : {h : nat & sum (n = h + h) (n = S (h + h))}.
Proof.
  induction n as [|n [h [e|e]]].
  - exact (0; inl idpath).
  - exact (h; inr (ap S e)).
  - exists (S h). left. exact (ap S e @ (nat_add_succ_r (S h) h)^).
Defined. (* data: the half, which nat_half_split_example computes *)

Example nat_half_split_example : (nat_half_split 7).1 = 3 := idpath.

(** [nⁿ ≤ (n!)⁴]: with [n = h + m], [m] the upper half, [(h + 1)^m ≤
    n!], [n ≤ (h + 1)²] and [n ≤ 2 m]. *)
Lemma pow_le_factorial_pow4 (n : nat) : nat_pow n n <= nat_pow (factorial n) 4.
Proof.
  destruct (nat_half_split n) as [h e].
  assert (hh : h <= h * S h) by exact (leq_mul_r h (S h) 0 _).
  assert (hm : {m : nat & prod (prod (h + m = n) (n <= m + m)) (n <= S h * S h)}).
  { destruct e as [e|e].
    - refine (h; ((e^, _), _)); rewrite e.
      + exact (leq_refl _).
      + change (S h * S h) with (S h + h * S h).
        exact (leq_trans (leq_succ_r (leq_refl _)) (nat_add_l_monotone (S h) hh)).
    - refine (S h; ((nat_add_succ_r h h @ e^, _), _)); rewrite e.
      + change (S h + S h) with (S (h + S h)). apply leq_succ.
        exact (nat_add_l_monotone h (leq_succ_r (leq_refl h))).
      + change (S h * S h) with (S h + h * S h).
        exact (nat_add_l_monotone (S h) hh). }
  destruct hm as [m [[e1 e2] e3]].
  assert (hP : nat_pow (S h) m <= factorial n).
  { refine (leq_trans (leq_mul_r _ (factorial h) 0 (lt_zero_factorial h)) _).
    rewrite <- e1. exact (pow_succ_le_factorial h m). }
  refine (leq_trans (nat_pow_r_monotone n e3) _).
  rewrite nat_pow_mul_l.
  refine (leq_trans (nat_mul_monotone (nat_pow_l_monotone h e2) (nat_pow_l_monotone h e2)) _).
  rewrite nat_pow_add_r.
  change (nat_pow (factorial n) 4)
    with (factorial n * (factorial n * (factorial n * (factorial n * 1)))).
  rewrite nat_mul_one_r, <- nat_mul_assoc.
  exact (nat_mul_monotone hP (nat_mul_monotone hP (nat_mul_monotone hP hP))).
Qed.

Example pow_le_factorial_pow4_three : nat_pow 3 3 <= nat_pow (factorial 3) 4
  := pow_le_factorial_pow4 3.
