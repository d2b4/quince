(** The Main Lemma of Kneser's proof of the fundamental theorem of algebra
    ([kneser_main]).

    Original, following H. Geuvers, F. Wiedijk and J. Zwanenburg, "A Constructive
    Proof of the Fundamental Theorem of Algebra without Using the Rationals",
    authors' preprint of the TYPES 2000 paper, Lemma 3 (Main Lemma, p. 8), read on
    the rendered page. [kneser_main_exact] has no [eps], since the maximum in
    Complex/KneserTop is exact; [kneser_main], their Lemma 3, is its instance at
    [a O - eps].

    Contents:
    1. The two geometric bounds
    2. The Main Lemma

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Pow Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import NatNormalize.
From Quince.Complex Require Import KneserTop.
Local Open Scope hierarchy_scope.

(** * 1. The two geometric bounds *)

Lemma div_pow3_S `{lem : ExcludedMiddle} `{ua : Univalence}
  (A : R) (p : nat) : A / pow 3 (S p) = (A / 3) / pow 3 p.
Proof.
  rewrite pow_S. cfield_paths.
  exact (Rlt_neq _ Rlt_0_3, Rlt_neq _ (pow3_pos p)).
Qed.

Lemma div_pow3_0 `{lem : ExcludedMiddle} `{ua : Univalence} (A : R) : A / pow 3 0 = A.
Proof.
  rewrite pow_0. cfield_paths.
Qed.

(** The indices below [k], each at least one step from it. *)
Lemma sum_below `{lem : ExcludedMiddle} `{ua : Univalence} (p : nat)
  : forall (g : nat -> R) (A : R), (forall i d, (i + S d)%nat = p -> pow 3 (S d) * g i ≤ A)
    -> 2 * sum_range g p + A / pow 3 p ≤ A.
Proof.
  induction p as [| p IH]; intros g A h.
  - rewrite div_pow3_0. change (2 * 0 + A ≤ A). linarith.
  - assert (hg : 3 * g p ≤ A).
    { pose proof (h p 0%nat (nat_add_succ_r _ _ @ ap S (nat_add_zero_r _))) as K.
      rewrite pow_1 in K. exact K. }
    assert (hrec : forall i d, (i + S d)%nat = p -> pow 3 (S d) * g i ≤ A / 3).
    { intros i d e.
      pose proof (h i (S d) (nat_add_succ_r _ _ @ ap S e)) as K.
      rewrite pow_S in K.
      assert (e3 : 3 * (pow 3 (S d) * g i) ≤ A).
      { refine (Rle_rewrite_l _ K). cring_paths. }
      linarith. }
    pose proof (IH g (A / 3) hrec) as K.
    rewrite div_pow3_S.
    change (2 * (sum_range g p + g p) + A / 3 / pow 3 p ≤ A).
    linarith.
Qed.

(** The indices above [k]. *)
Lemma sum_above `{lem : ExcludedMiddle} `{ua : Univalence} (q : nat)
  : forall (g : nat -> R) (A : R), (forall i, (i < q)%nat -> pow 3 (S i) * g i ≤ A)
    -> 2 * sum_range g q + A / pow 3 q ≤ A.
Proof.
  induction q as [| q IH]; intros g A h.
  - rewrite div_pow3_0. change (2 * 0 + A ≤ A). linarith.
  - pose proof (IH g A (fun i l => h i (leq_succ_r l))) as K.
    pose proof (h q (leq_refl _)) as T.
    assert (E : A / pow 3 q = 3 * (A / pow 3 (S q))).
    { rewrite pow_S. cfield_paths.
      exact (Rlt_neq _ (pow3_pos q), Rlt_neq _ Rlt_0_3). }
    assert (hg : g q ≤ A / pow 3 (S q)).
    { refine (Rmult_le_reg_l _ _ _ (pow3_pos (S q)) _).
      refine (Rle_rewrite_r _ T). cfield_paths.
      exact (Rlt_neq _ (pow3_pos (S q))). }
    rewrite E in K.
    change (2 * (sum_range g q + g q) + A / pow 3 (S q) ≤ A).
    linarith.
Qed.

Lemma div_pow3_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (A : R) (hA : 0 ≤ A) (p d : nat) : A / pow 3 (p + d)%nat ≤ A / pow 3 p.
Proof.
  refine (Rmult_le_compat_l _ _ _ hA (Rinv_le_contravar _ _ (pow3_pos p) _)).
  rewrite pow_plus.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (pow3_pos p)) (one_le_pow3 d)) as K.
  rewrite Rmult_1_r in K. exact K.
Qed.

Lemma div_pow3_le' `{lem : ExcludedMiddle} `{ua : Univalence}
  (A : R) (hA : 0 ≤ A) (p n : nat) (l : (p <= n)%nat)
  : A / pow 3 n ≤ A / pow 3 p.
Proof.
  destruct (leq_witness l) as [d e]. destruct e. exact (div_pow3_le A hA p d).
Qed.

(** Every term but the one at [S k], against that one. *)
Lemma sum_skip `{lem : ExcludedMiddle} `{ua : Univalence}
  (T : nat -> R) (A : R) (hA : 0 ≤ A) (k q : nat) (eA : T (S k) = A)
    (hlo : forall i d, (i + S d)%nat = k -> pow 3 (S d) * T (S i) ≤ A)
    (hhi : forall i, (i < q)%nat -> pow 3 (S i) * T (S (S k + i)%nat) ≤ A)
  : sum_range (fun i => T (S i)) (S k + q)%nat - A ≤ (1 - / pow 3 (S k + q)%nat) * A.
Proof.
  rewrite sum_range_add.
  pose proof (sum_below k (fun i => T (S i)) A hlo) as K1.
  pose proof (sum_above q (fun i => T (S (S k + i)%nat)) A hhi) as K2.
  pose proof (div_pow3_le' A hA k (S k + q)%nat
                (leq_succ_l (leq_add_r (S k) q))) as M1.
  pose proof (div_pow3_le' A hA q (S k + q)%nat (leq_add_l _ _)) as M2.
  assert (E : (1 - / pow 3 (S k + q)%nat) * A = A - A / pow 3 (S k + q)%nat).
  { cring_paths. }
  rewrite E.
  change (sum_range (fun i => T (S i)) k + T (S k)
          + sum_range (fun i => T (S (S k + i)%nat)) q - A
          ≤ A - A / pow 3 (S k + q)%nat).
  rewrite eA. linarith.
Qed.

(** * 2. The Main Lemma *)

(** The Main Lemma with an exact maximum: no [eps], and [a O] replaced by any
    positive [b]. *)
Theorem kneser_main_exact `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} (m : nat) (b : R) (a : nat -> R) (hb : 0 < b)
    (hpos : forall i, 0 ≤ a i) (han : a (S m) = 1)
  : {r : R & {k : nat & ((0 < r) * (1 <= k)%nat * (k <= S m)%nat * (pow r (S m) ≤ b)
      * (b / pow 3 (2 * (S m * S m))%nat ≤ a k * pow r k)%hierarchy
      * (a k * pow r k ≤ b)%hierarchy
      * (sum_range (fun i => a (S i) * pow r (S i)) (S m) - a k * pow r k
         ≤ (1 - / pow 3 (S m)) * (a k * pow r k))%hierarchy)%type}}.
Proof.
  destruct (top_init a hpos m han b hb m 1%nat idpath (leq_refl _))
    as [r0 [k0 [[[[hr0 h1] h2] e0] B]]].
  assert (T0 : IsTop a (S m) r0 k0).
  { refine (h1, h2, fun i hi hn => _). rewrite e0. exact (B i hi hn). }
  destruct (top_stable a hpos (S m) m r0 k0 hr0 T0 h2)
    as [u [J [k [[[[hu hJ] eJ] t1] t3]]]].
  assert (hr : 0 < 3 * u) by exact (Rmult_lt_0_compat _ _ Rlt_0_3 hu).
  assert (lr : 3 * u ≤ r0).
  { rewrite <- eJ.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Rlt_0_3 hr))
                  (one_le_pow3 J)) as K.
    linarith. }
  assert (Term : forall l, (1 <= l)%nat -> (l <= S m)%nat -> a l * pow (3 * u) l ≤ b).
  { intros l l1 l2.
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (hpos l) _) (B l l1 l2)).
    exact (pow_incr _ _ _ (Rlt_le_incl _ _ hr) lr). }
  destruct t1 as [[k1 k2] M1].
  destruct t3 as [_ M3].
  refine (3 * u; (k; (hr, k1, k2, _, _, Term k k1 k2, _))).
  - pose proof (Term (S m) (leq_succ (leq_zero_l _)) (leq_refl _)) as K.
    rewrite han, Rmult_1_l in K. exact K.
  - assert (hJ2 : (2 + J <= S m + S m)%nat).
    { change (S (S J) <= S (m + S m))%nat. rewrite nat_add_succ_r.
      exact (leq_succ (leq_succ hJ)). }
    assert (hE : (k0 * (2 + J) <= 2 * (S m * S m))%nat).
    { refine (leq_trans (nat_mul_r_monotone _ h2) _).
      refine (leq_trans (nat_mul_l_monotone _ hJ2) _).
      assert (e : (S m * (S m + S m) = 2 * (S m * S m))%nat) by nat_norm.
      rewrite e. exact (leq_refl _). }
    refine (Rle_trans _ _ _ (div_pow3_le' b (Rlt_le_incl _ _ hb) _ _ hE) _).
    assert (er : r0 = pow 3 (2 + J)%nat * u).
    { rewrite <- eJ, pow_plus, pow_S, pow_1. cring_paths. }
    assert (ek : b / pow 3 (k0 * (2 + J))%nat = a k0 * pow u k0).
    { rewrite <- e0, er, pow_mult_distrib, pow_mult. cfield_paths.
      rewrite <- pow_mult. exact (Rlt_neq _ (pow3_pos _)). }
    rewrite ek.
    refine (Rle_trans _ _ _ (M1 k0 h1 h2) _).
    refine (Rmult_le_compat_l _ _ _ (hpos k) (pow_incr _ _ _ (Rlt_le_incl _ _ hu) _)).
    pose proof (Rlt_le_incl _ _ hu). linarith.
  - destruct k as [| k'].
    { destruct (not_lt_zero_r _ k1). }
    destruct (leq_witness k2) as [q eq].
    pose proof (sum_skip (fun i => a i * pow (3 * u) i) (a (S k') * pow (3 * u) (S k'))
      (term_nonneg a hpos _ hr _) k' q idpath) as S0.
    rewrite eq in S0.
    refine (S0 _ _).
    + intros i d e. destruct e.
      refine (top_below a u (S i) (S d) _).
      exact (M1 (S i) (leq_succ (leq_zero_l _)) (leq_trans (leq_add_r (S i) (S d)) k2)).
    + intros i l.
      assert (e : (S (S k' + i) = S k' + S i)%nat) by exact (nat_add_succ_r _ _)^.
      rewrite e.
      refine (top_above a (3 * u) (S k') (S i) _).
      refine (M3 _ (leq_succ (leq_zero_l _)) _).
      rewrite <- eq.
      exact (nat_add_l_monotone (S k') l).
Qed.

(** Geuvers, Wiedijk and Zwanenburg's Lemma 3, for degree [S n]. *)
Theorem kneser_main `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} (n : nat) (eps : R) (a : nat -> R) (he : 0 < eps) (h0 : eps < a O)
    (hpos : forall i, 0 ≤ a i) (hn : a (S n) = 1)
  : {r : R & {k : nat & ((0 < r) * (1 <= k)%nat * (k <= S n)%nat * (pow r (S n) < a O)
      * (a O / pow 3 (2 * (S n * S n))%nat - 2 * eps < a k * pow r k)%hierarchy
      * (a k * pow r k < a O)%hierarchy
      * (sum_range (fun i => a (S i) * pow r (S i)) (S n) - a k * pow r k
         < (1 - / pow 3 (S n)) * (a k * pow r k) + pow 3 (S n) * eps)%hierarchy)%type}}.
Proof.
  assert (hb : 0 < a O - eps) by linarith.
  destruct (kneser_main_exact n (a O - eps) a hb hpos hn) as [r [k [[[[[[hr h1] h2] h3] h4] h5] h6]]].
  refine (r; (k; (hr, h1, h2, _, _, _, _))).
  - linarith.
  - pose proof (pow3_pos (2 * (S n * S n))%nat) as P.
    pose proof (one_le_pow3 (2 * (S n * S n))%nat) as P1.
    set (p := pow 3 (2 * (S n * S n))%nat) in *.
    assert (E : (a O - eps) / p = a O / p - eps / p) by cring_paths.
    assert (L : eps / p ≤ eps).
    { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rdiv_pos _ _ he P)) P1) as K.
      assert (e : eps / p * p = eps) by (cfield_paths; exact (Rlt_neq _ P)).
      rewrite e, Rmult_1_r in K. exact K. }
    rewrite E in h4. linarith.
  - linarith.
  - pose proof (Rmult_lt_0_compat _ _ (pow3_pos (S n)) he). linarith.
Qed.
