(** Geometrically growing indices, for the strong law of large numbers
    with a finite mean. A telescoping bound over an up-closed set of
    indices: if [cₙ ≤ bₙ - bₙ₊₁] where [Q n] holds, [cₙ = 0] where it
    fails, [b ≥ 0], and [bₙ ≤ B] on [Q], then every partial sum of [c] is
    at most [B]. The indices [k(0) = 1],
    [k(n + 1) = k(n) + k(n) / (j + 1) + 1] grow by the ratio
    [β = 1 + 1/(j + 1)] up to one: [β k(n) ≤ k(n + 1) ≤ β k(n) + 1].
    Hence [Σ_{n : k(n) > m} 1/k(n)² ≤ C / (m + 1)²] with
    [C = 1 / (1 - 1/β²)], and every [m ≥ 1] lies in some
    [[k(n), k(n + 1))].

    Original; Etemadi, "An elementary proof of the strong law of large
    numbers", 1981, for the use of geometric indices.

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. Telescoping over an up-closed set *)

Lemma upset_telescope `{lem : ExcludedMiddle} `{ua : Univalence}
  (Q : nat -> Type) (dQ : forall n, Decidable (Q n))
  (up : forall n, Q n -> Q (S n)) (c b : nat -> R)
  (c0 : forall n, ~ Q n -> c n = 0) (hc : forall n, Q n -> c n ≤ b n - b (S n))
  (hb : forall n, 0 ≤ b n) (B : R) (pB : 0 ≤ B) (hB : forall n, Q n -> b n ≤ B) (N : nat)
  : sum_range c N ≤ B.
Proof.
  (* below the first index of [Q] the sum is [0]; from it on, adding [b]
     keeps it below [B] *)
  assert (J : forall M, prod (~ Q M -> sum_range c M = 0) (Q M -> sum_range c M + b M ≤ B)).
  { intro M. induction M as [| M [IH1 IH2]].
    - split.
      + intros _. reflexivity.
      + intro q. change (0 + b 0%nat ≤ B). pose proof (hB _ q). linarith.
    - change (sum_range c M.+1) with (sum_range c M + c M). split.
      + intro nq. assert (nq0 : ~ Q M) by (intro q; exact (nq (up _ q))).
        rewrite (IH1 nq0), (c0 _ nq0). cring_paths.
      + intro q. destruct (dQ M) as [q0 | nq0].
        * pose proof (IH2 q0). pose proof (hc _ q0). linarith.
        * rewrite (IH1 nq0), (c0 _ nq0). pose proof (hB _ q). linarith. }
  destruct (dQ N) as [q | nq].
  - pose proof (snd (J N) q). pose proof (hb N). linarith.
  - rewrite (fst (J N) nq). exact pB.
Qed.

(** * 2. The indices *)

Fixpoint index (j : nat) (n : nat) : nat
  := match n with
     | O => 1
     | S n => (index j n + nat_div (index j n) (S j) + 1)%nat
     end.

Example index_one : index 0 1 = 3%nat := idpath.

Lemma index_succ (j n : nat)
  : index j (S n) = S (index j n + nat_div (index j n) (S j)).
Proof. exact (nat_add_comm _ 1). Qed.

Lemma index_ge (j n : nat) : (S n <= index j n)%nat.
Proof.
  induction n as [| n IH].
  - exact (leq_refl 1).
  - rewrite index_succ. exact (leq_succ (leq_trans IH (leq_add_r _ _))).
Qed.

(** The ratio [β = 1 + 1/(j + 1)]. *)
Definition ratio `{lem : ExcludedMiddle} `{ua : Univalence} (j : nat) : R := 1 + / INR (S j).

Lemma index_pos `{ua : Univalence} (j n : nat) : 0 < INR (index j n).
Proof.
  exact (Rlt_le_trans _ _ _ (INR_S_pos n) (INR_le _ _ (index_ge j n))).
Qed.

Lemma index_lower `{lem : ExcludedMiddle} `{ua : Univalence}
  (j n : nat) : ratio j * INR (index j n) ≤ INR (index j (S n)).
Proof.
  rewrite index_succ. set (k := index j n).
  pose proof (nat_div_mod_spec k (S j)) as sp.
  set (q := nat_div k (S j)) in *. set (r := nat_mod k (S j)) in *.
  (* [k = (j + 1) q + r] *)
  assert (ek : INR k = INR (S j) * INR q + INR r).
  { refine (ap INR sp @ _). rewrite INR_add, INR_mul_nat. reflexivity. }
  pose proof (nat_mod_lt_r k (S j) _) as lt.
  assert (rr : INR (S r) ≤ INR (S j)) by exact (INR_le _ _ lt).
  change (INR (S r)) with (1 + INR r) in rr.
  change (INR (S (k + q))) with (1 + INR (k + q)). rewrite INR_add.
  unfold ratio. pose proof (INR_S_pos j) as ps. set (s := INR (S j)) in *.
  pose proof (INR_nonneg r) as r0.
  assert (eqn : (1 + / s) * INR k = INR k + INR q + INR r * / s).
  { rewrite ek. cfield_paths. exact (Rlt_neq _ ps). }
  assert (b : INR r * / s ≤ 1).
  { assert (one : s * / s = 1) by (cfield_paths; exact (Rlt_neq _ ps)).
    rewrite <- one. refine (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ ps)) _).
    linarith. }
  rewrite eqn. linarith.
Qed.

Lemma index_upper `{lem : ExcludedMiddle} `{ua : Univalence}
  (j n : nat) : INR (index j (S n)) ≤ ratio j * INR (index j n) + 1.
Proof.
  rewrite index_succ. set (k := index j n).
  pose proof (nat_div_mod_spec k (S j)) as sp.
  set (q := nat_div k (S j)) in *. set (r := nat_mod k (S j)) in *.
  (* [k = (j + 1) q + r] *)
  assert (ek : INR k = INR (S j) * INR q + INR r).
  { refine (ap INR sp @ _). rewrite INR_add, INR_mul_nat. reflexivity. }
  change (INR (S (k + q))) with (1 + INR (k + q)). rewrite INR_add.
  unfold ratio. pose proof (INR_S_pos j) as ps. set (s := INR (S j)) in *.
  assert (eqn : (1 + / s) * INR k = INR k + INR q + INR r * / s).
  { rewrite ek. cfield_paths. exact (Rlt_neq _ ps). }
  pose proof (Rmult_le_pos _ _ (INR_nonneg r) (Rlt_le_incl _ _ (Rinv_pos _ ps))).
  rewrite eqn. linarith.
Qed.

Lemma index_mono (j n m : nat) (h : (n <= m)%nat) : (index j n <= index j m)%nat.
Proof.
  induction h as [| m h IH].
  - exact (leq_refl _).
  - refine (leq_trans IH _). rewrite index_succ. exact (leq_succ_r (leq_add_r _ _)).
Qed.

(** Every [m ≥ 1] lies between consecutive indices. *)
Lemma index_bracket (j m : nat)
  : {n : nat & prod (index j n <= S m)%nat (S m < index j (S n))%nat}.
Proof.
  induction m as [| m [n [h1 h2]]].
  - exists 0%nat. split.
    + exact (leq_refl 1).
    + rewrite index_succ. exact (leq_succ (leq_add_r 1 _)).
  - destruct (leq_dichotomy (index j (S n)) (S (S m))) as [l | l].
    + exists (S n). split; [exact l |].
      rewrite (index_succ j (S n)). exact (leq_succ (leq_trans h2 (leq_add_r _ _))).
    + exists n. exact (leq_succ_r h1, l).
Qed.

(** * 3. The tail sum *)

Definition tail_constant `{lem : ExcludedMiddle} `{ua : Univalence}
  (j : nat) : R := / (1 - / (ratio j * ratio j)).

Lemma ratio_gt_one `{lem : ExcludedMiddle} `{ua : Univalence} (j : nat) : 1 < ratio j.
Proof. unfold ratio. pose proof (Rinv_pos _ (INR_S_pos j)). linarith. Qed.

Lemma inv_ratio_sq_lt_one `{lem : ExcludedMiddle} `{ua : Univalence}
  (j : nat) : / (ratio j * ratio j) < 1.
Proof.
  pose proof (ratio_gt_one j) as b1. set (be := ratio j) in *.
  assert (pbe : 0 < be) by (pose proof Rlt_0_1; linarith).
  assert (bb : 1 < be * be).
  { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pbe) (Rlt_le_incl _ _ b1)) as t.
    assert (z : 1 * be = be) by cring_paths. rewrite z in t. linarith. }
  pose proof (Rinv_lt_contravar _ _ Rlt_0_1 bb) as t.
  assert (z : / 1 = 1) by (cfield_paths; exact (Rlt_neq _ Rlt_0_1)).
  rewrite z in t. exact t.
Qed.

Lemma tail_constant_pos `{lem : ExcludedMiddle} `{ua : Univalence} (j : nat) : 0 < tail_constant j.
Proof. pose proof (inv_ratio_sq_lt_one j). refine (Rinv_pos _ _). linarith. Qed.

(** The indicator of [m < k(n)], as a real. *)
Definition above (j m n : nat) : R
  := match dec (m < index j n)%nat with inl _ => 1 | inr _ => 0 end.

Lemma tail_sum_bound `{lem : ExcludedMiddle} `{ua : Univalence} (j m N : nat)
  : sum_range (fun n => above j m n * / (INR (index j n) * INR (index j n))) N
    ≤ tail_constant j * / (INR (S m) * INR (S m)).
Proof.
  pose proof (ratio_gt_one j) as b1. pose proof (inv_ratio_sq_lt_one j) as inv_lt.
  set (be := ratio j) in *.
  assert (pbe : 0 < be) by (pose proof Rlt_0_1; linarith).
  assert (pd : 0 < 1 - / (be * be)) by linarith.
  pose proof (tail_constant_pos j) as pC. set (C := tail_constant j) in *.
  refine (upset_telescope (fun n => (m < index j n)%nat) _ _ _
            (fun n => C * / (INR (index j n) * INR (index j n))) _ _ _ _ _ _ N).
  - intros n l. exact (leq_trans l (index_mono j _ _ (leq_succ_r (leq_refl n)))).
  - intros n nl. unfold above. destruct (dec (m < index j n)%nat) as [l | _].
    + destruct (nl l).
    + cring_paths.
  - (* [1/k(n)² ≤ C (1/k(n)² - 1/k(n + 1)²)], as [k(n + 1) ≥ β k(n)] *)
    intros n l. unfold above.
    destruct (dec (m < index j n)%nat) as [_ | nl]; [| destruct (nl l)].
    pose proof (index_pos j n) as pk. pose proof (index_pos j (S n)) as pk'.
    pose proof (index_lower j n) as lo. fold be in lo.
    set (a := INR (index j n)) in *. set (a' := INR (index j (S n))) in *.
    assert (pba : 0 < be * a) by exact (Rmult_lt_0_compat _ _ pbe pk).
    assert (sq : (be * a) * (be * a) ≤ a' * a').
    { exact (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pba) lo)
               (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pk') lo)). }
    pose proof (Rinv_le_contravar _ _ (Rmult_lt_0_compat _ _ pba pba) sq) as inv.
    assert (e1 : / ((be * a) * (be * a)) = / (be * be) * / (a * a)).
    { cfield_paths. split; [exact (Rlt_neq _ pbe) | exact (Rlt_neq _ pk)]. }
    rewrite e1 in inv.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pC) inv) as Cm.
    assert (e2 : C * (1 - / (be * be)) = 1).
    { unfold C, tail_constant. change (ratio j) with be. set (v := / (be * be)) in *.
      clearbody v. cfield_paths. exact (Rlt_neq _ pd). }
    set (w := / (a * a)) in *. set (v := / (be * be)) in *.
    assert (e3 : C * w - C * (v * w) = (C * (1 - v)) * w) by cring_paths.
    rewrite e2 in e3.
    assert (e4 : 1 * w ≤ C * w - C * (v * w)) by (rewrite e3; exact (Rle_refl _)).
    linarith.
  - intro n. pose proof (index_pos j n) as pk.
    exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ pC (Rinv_pos _ (Rmult_lt_0_compat _ _ pk pk)))).
  - pose proof (INR_S_pos m) as pm.
    exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ pC (Rinv_pos _ (Rmult_lt_0_compat _ _ pm pm)))).
  - intros n l. pose proof (INR_S_pos m) as pm. pose proof (INR_le _ _ l) as le.
    refine (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pC) _).
    refine (Rinv_le_contravar _ _ (Rmult_lt_0_compat _ _ pm pm) _).
    exact (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pm) le)
             (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (index_pos j n)) le)).
Qed.
