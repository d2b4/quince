(** Two steps of [Complexity/AkraBazziNat], the Akra–Bazzi theorem
    over the naturals. First, [ln L ≤ L / 2] for [L > 0]: with
    [s = √L], [ln L = 2 ln s ≤ 2 s - 2 ≤ s² / 2]; so
    [x / ln² x ≥ 1] for every [x > 1], which is Leighton's bound on
    [|h i x|] with [ε = 1] once [|h i x| < 1]. Second, a recurrence
    [T n = Σ_{i<k} a i T (y i n) + g n] over the naturals, past [n₀],
    with every argument in [[1, n - 1]], lies between positive
    constants on each [[1, N]] when it does on [[1, n₀]]: the natural
    counterpart of [Complexity/AkraBazziTheorem2]'s
    [recurrence_bounded].

    Original.

    Contents:
    1. [ln² x ≤ x]
    2. A recurrence over the naturals is bounded on [[1, N]]

    Layer: Complexity.
    Dependencies: Analysis Exp, Ln, Rpower; Numbers Linarith; Reals
    Axioms, Derived, Ring, Order, Inequalities, MinMax; Hierarchy
    Operations, Notations, Ring, OrderedRing, RangeSum; HoTT Basics,
    Types, Truncations.Core, Spaces.Nat.Core; Stdlib Setoid,
    Morphisms, Ring, Field.

    License: MIT (this repository's LICENSE). *)

From Stdlib Require Import Setoid Morphisms Ring Field.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Ring OrderedRing RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Rpower.

Local Open Scope hierarchy_scope.

(** * 1. [ln² x ≤ x] *)

(** [ln L ≤ L / 2]: with [s = √L], [ln L = 2 ln s ≤ 2 s - 2 ≤ s² / 2]. *)
Lemma ln_le_half (L : R) (hL : 0 < L) : ln L ≤ L / 2.
Proof.
  pose (s := Rpower L (1 / 2)).
  assert (hs : 0 < s) by exact (Rpower_pos _ _).
  assert (e : s * s = L).
  { unfold s. rewrite <- Rpower_plus.
    assert (h2 : 1 / 2 + 1 / 2 = (1 : R)) by linarith.
    rewrite h2. exact (Rpower_1 L hL). }
  assert (k : ln s = 1 / 2 * ln L) by exact (ln_Rpower _ _).
  pose proof (ln_le_sub1 s hs).
  pose proof (Rle_0_sqr (s - 2)).
  linarith.
Qed.

(** Leighton's bound with [ε = 1] is at least [1] past [1]. *)
Lemma one_le_ln_sq (x : R) (hx : 1 < x) : 1 ≤ x * Rpower (ln x) (- (1 + 1)).
Proof.
  pose proof (ln_increasing 1 x Rlt_0_1 hx) as hL. rewrite ln_1 in hL.
  pose proof (ln_le_half (ln x) hL) as q.
  refine (Rle_trans _ _ _ (Rle_of_eq _ _ exp_0^) _).
  rewrite Rpower_unfold, <- (exp_ln x ltac:(linarith)), <- exp_plus, ln_exp.
  refine (exp_le _ _ _). linarith.
Qed.

(** * 2. A recurrence over the naturals is bounded on [[1, N]] *)

Section NatBounded.
  Context (k : nat) (a : nat -> R) (y : nat -> nat -> nat) (gn : nat -> R) (T : nat -> R)
    (n0 Y : nat) (m0 M0 Mg : R)
    (ha : forall i, (i < k)%nat -> 0 < a i) (hA : 0 < sum_range a k)
    (hg0 : forall n, (n0 < n)%nat -> 0 ≤ gn n)
    (hgY : forall n, (n0 < n)%nat -> (n <= Y)%nat -> gn n ≤ Mg)
    (hm0 : 0 < m0) (hbase : forall n, (1 <= n)%nat -> (n <= n0)%nat -> prod (m0 ≤ T n) (T n ≤ M0))
    (hy : forall n i, (n0 < n)%nat -> (i < k)%nat -> prod (1 <= y i n)%nat (y i n < n)%nat)
    (hrec : forall n, (n0 < n)%nat -> T n = sum_range (fun i => a i * T (y i n)) k + gn n).

  (** On [[1, j] ∩ [0, Y]], [T] lies between positive constants. *)
  Lemma nat_recurrence_bounded (j : nat)
    : {m : R & {M : R & prod (0 < m) (forall n, (1 <= n)%nat -> (n <= j)%nat -> (n <= Y)%nat
        -> prod (m ≤ T n) (T n ≤ M))}}.
  Proof.
    induction j as [|j [m [M [hm IH]]]].
    - exists m0, M0. refine (hm0, fun n h1 h2 _ => _).
      destruct (lt_irrefl 0 (leq_trans h1 h2)).
    - exists (Rmin (Rmin m m0) (sum_range a k * m)), (Rmax (Rmax M M0) (sum_range a k * M + Mg)).
      refine (Rmin_case (fun t => 0 < t) _ _ (Rmin_case (fun t => 0 < t) _ _ hm hm0)
                (Rmult_lt_0_compat _ _ hA hm), _).
      intros n h1 h2 hY.
      pose proof (Rmin_l (Rmin m m0) (sum_range a k * m)) as l1.
      pose proof (Rmin_r (Rmin m m0) (sum_range a k * m)) as l2.
      pose proof (Rmin_l m m0) as l3. pose proof (Rmin_r m m0) as l4.
      pose proof (Rmax_l (Rmax M M0) (sum_range a k * M + Mg)) as u1.
      pose proof (Rmax_r (Rmax M M0) (sum_range a k * M + Mg)) as u2.
      pose proof (Rmax_l M M0) as u3. pose proof (Rmax_r M M0) as u4.
      destruct (leq_dichotomy n j) as [l | l].
      + destruct (IH n h1 l hY) as [t1 t2]. split; linarith.
      + destruct (leq_dichotomy n n0) as [b | b].
        * destruct (hbase n h1 b) as [t1 t2]. split; linarith.
        * assert (term : forall i, (i < k)%nat
            -> prod (a i * m ≤ a i * T (y i n)) (a i * T (y i n) ≤ a i * M)).
          { intros i hi. destruct (hy n i b hi) as [r1 r2].
            destruct (IH (y i n) r1 (leq_pred' (leq_trans r2 h2))
                        (leq_trans (leq_succ_r (leq_refl _)) (leq_trans r2 hY))) as [t1 t2].
            exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (ha i hi)) t1,
                   Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (ha i hi)) t2). }
          pose proof (sum_range_le _ _ k (fun i hi => fst (term i hi))) as s1.
          pose proof (sum_range_le _ _ k (fun i hi => snd (term i hi))) as s2.
          rewrite <- sum_range_mult_r in s1, s2.
          pose proof (hg0 n b). pose proof (hgY n b hY).
          rewrite (hrec n b). split; linarith.
  Qed.
End NatBounded.
