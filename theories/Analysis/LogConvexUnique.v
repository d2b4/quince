(** The uniqueness behind the Bohr–Mollerup theorem, in logarithms.
    Let [H] be convex on [(0, ∞)] with [H (x + 1) = ln x + H x]. For a
    positive integer [N] and [0 < x ≤ 1], convexity on [N < N + x <
    N + 1] bounds [H (N + x)] above by [H N + x ln N], and on [N + x <
    N + 1 < N + x + 1] below by [H N + ln N - (1 - x) ln (N + x)]. The
    interval has width [(1 - x) (ln (N + x) - ln N) ≤ x / N ≤ 1 / N].
    Two such functions [F] and [G] with [F 1 = G 1] agree at the
    positive integers, and [F - G] does not change under [x ↦ x + 1],
    so [|F x - G x| ≤ 1 / N] for every [N] when [0 < x ≤ 1]: they agree
    there, and by the recurrence on all of [(0, ∞)].

    Original. The proof of E. Artin, The Gamma Function (transl.
    M. Butler, 1964), Theorem 2.1, p. 14, which bounds the difference
    quotients of [log f] on each side of [n] and credits the method
    (preface, p. vi) to Bohr and Mollerup (1922); J. A. Gubner, "The
    Gamma Function and Stirling's Formula" (notes, 2021), section 2,
    is a second source. Here in logarithms, with the squeeze an
    interval of width [1 / N] instead of a limit. The upper bound is
    Artin's; his lower bound uses the chord at [n - 1], and the one
    here the chord on [[N + x, N + x + 1]]. Artin's limit, Gauss's
    formula (2.7), p. 15, is not proved here.

    Contents:
    1. The two bounds at [N + x]
    2. The width of the interval
    3. Two such functions agree

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Analysis Require Import Exp Ln ConvexFunction.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

Section Bounds.

  (** * 1. The two bounds at [N + x] *)

  Lemma log_convex_upper `{lem : ExcludedMiddle} `{ua : Univalence}
      (H : R -> R) (conv : IsConvexOn (fun x => Build_HProp (0 < x)) H)
      (rec : forall x : R, 0 < x -> H (x + 1) = ln x + H x)
      (N x : R) (hN : 0 < N) (hx : 0 < x) (hx1 : x ≤ 1)
    : H (N + x) ≤ H N + x * ln N.
  Proof.
    pose proof (conv N (N + 1) (1 - x) hN ltac:(cbn; linarith) ltac:(linarith) ltac:(linarith)) as c.
    rewrite (rec N hN) in c.
    assert (e1 : (1 - x) * N + (1 - (1 - x)) * (N + 1) = N + x) by cring_paths.
    assert (e2 : (1 - x) * H N + (1 - (1 - x)) * (ln N + H N) = H N + x * ln N) by cring_paths.
    rewrite e1, e2 in c. exact c.
  Qed.

  Lemma log_convex_lower `{lem : ExcludedMiddle} `{ua : Univalence}
      (H : R -> R) (conv : IsConvexOn (fun x => Build_HProp (0 < x)) H)
      (rec : forall x : R, 0 < x -> H (x + 1) = ln x + H x)
      (N x : R) (hN : 0 < N) (hx : 0 < x) (hx1 : x ≤ 1)
    : H N + ln N - (1 - x) * ln (N + x) ≤ H (N + x).
  Proof.
    assert (hNx : 0 < N + x) by linarith.
    pose proof (conv (N + x) (N + x + 1) x hNx ltac:(cbn; linarith) ltac:(linarith) hx1) as c.
    rewrite (rec (N + x) hNx) in c.
    assert (e1 : x * (N + x) + (1 - x) * (N + x + 1) = N + 1) by cring_paths.
    assert (e2 : x * H (N + x) + (1 - x) * (ln (N + x) + H (N + x))
                 = H (N + x) + (1 - x) * ln (N + x)) by cring_paths.
    rewrite e1, e2, (rec N hN) in c. linarith.
  Qed.

End Bounds.

(** * 2. The width of the interval *)

Lemma log_convex_width `{lem : ExcludedMiddle} `{ua : Univalence}
    (N x : R) (hN : 0 < N) (hx : 0 < x) (hx1 : x ≤ 1)
  : (1 - x) * (ln (N + x) - ln N) ≤ / N.
Proof.
  assert (hNx : 0 < N + x) by linarith.
  pose proof (ln_le N (N + x) hN ltac:(linarith)) as d0.
  pose proof (ln_le_sub1 ((N + x) / N) (Rdiv_pos _ _ hNx hN)) as d1.
  rewrite (ln_div _ _ hNx hN) in d1.
  assert (e : (N + x) / N - 1 = x * / N).
  { cfield_paths. exact (Rlt_neq _ hN). }
  rewrite e in d1.
  pose proof (Rmult_le_compat_r (/ N) x 1 (Rlt_le_incl _ _ (Rinv_pos N hN)) hx1) as d2.
  pose proof (Rmult_le_pos x (ln (N + x) - ln N) (Rlt_le_incl _ _ hx) ltac:(linarith)) as d3.
  assert (e2 : (1 - x) * (ln (N + x) - ln N)
               = (ln (N + x) - ln N) - x * (ln (N + x) - ln N)) by cring_paths.
  rewrite e2. linarith.
Qed.

(** A number below [1 / (n + 1)] for every [n] is at most [0]. *)
Lemma le_all_inv_INR `{lem : ExcludedMiddle} `{ua : Univalence}
    (d : R) (h : forall n : nat, d ≤ / INR (S n)) : d ≤ 0.
Proof.
  destruct (Rle_lt_dec d 0) as [l | g]; [exact l |].
  refine (Empty_rec (Trunc_rec _ (archimedes_inv d g))). intros [n p].
  pose proof (h n). linarith.
Qed.

(** * 3. Two such functions agree *)

Section Unique.

  Lemma log_convex_agree_nat `{lem : ExcludedMiddle} `{ua : Univalence}
      (F G : R -> R) (recF : forall x : R, 0 < x -> F (x + 1) = ln x + F x)
      (recG : forall x : R, 0 < x -> G (x + 1) = ln x + G x) (one : F 1 = G 1)
      (n : nat) : F (INR (S n)) = G (INR (S n)).
  Proof.
    induction n as [| n IH].
    - assert (e : INR 1 = 1) by (cbn; cring_paths). rewrite e. exact one.
    - assert (e : INR (S (S n)) = INR (S n) + 1) by (cbn; cring_paths).
      rewrite e, (recF _ (INR_S_pos n)), (recG _ (INR_S_pos n)), IH. reflexivity.
  Qed.

  Lemma log_convex_diff_shift `{lem : ExcludedMiddle} `{ua : Univalence}
      (F G : R -> R) (recF : forall x : R, 0 < x -> F (x + 1) = ln x + F x)
      (recG : forall x : R, 0 < x -> G (x + 1) = ln x + G x) (x : R) (hx : 0 < x) (n : nat)
    : F (x + INR n) - G (x + INR n) = F x - G x.
  Proof.
    induction n as [| n IH].
    - assert (e : x + INR 0 = x) by (cbn; cring_paths). rewrite e. reflexivity.
    - assert (e : x + INR (S n) = x + INR n + 1) by (cbn; cring_paths).
      pose proof (INR_nonneg n) as p.
      assert (q : 0 < x + INR n) by linarith.
      rewrite e, (recF _ q), (recG _ q). refine (_ @ IH). cring_paths.
  Qed.

  (** At [N + x], both functions lie in one interval of width at most
      [1 / N], and [F - G] is the same there as at [x]. *)
  Lemma log_convex_squeeze `{lem : ExcludedMiddle} `{ua : Univalence}
      (F G : R -> R) (convF : IsConvexOn (fun x => Build_HProp (0 < x)) F)
      (recF : forall x : R, 0 < x -> F (x + 1) = ln x + F x)
      (convG : IsConvexOn (fun x => Build_HProp (0 < x)) G)
      (recG : forall x : R, 0 < x -> G (x + 1) = ln x + G x) (one : F 1 = G 1)
      (x : R) (hx : 0 < x) (hx1 : x ≤ 1) (n : nat)
    : prod (F x - G x ≤ / INR (S n)) (G x - F x ≤ / INR (S n)).
  Proof.
    set (N := INR (S n)). pose proof (INR_S_pos n : 0 < N) as hN.
    pose proof (log_convex_upper F convF recF N x hN hx hx1) as uF.
    pose proof (log_convex_lower F convF recF N x hN hx hx1) as lF.
    pose proof (log_convex_upper G convG recG N x hN hx hx1) as uG.
    pose proof (log_convex_lower G convG recG N x hN hx hx1) as lG.
    pose proof (log_convex_width N x hN hx hx1) as w.
    pose proof (log_convex_diff_shift F G recF recG x hx (S n)) as sh.
    assert (c : x + INR (S n) = N + x) by (unfold N; cring_paths). rewrite c in sh.
    assert (e : (1 - x) * (ln (N + x) - ln N) = (1 - x) * ln (N + x) - ln N + x * ln N)
      by cring_paths.
    rewrite e in w.
    assert (sh2 : G x - F x = G (N + x) - F (N + x)).
    { transitivity (- (F x - G x)); [cring_paths |]. rewrite <- sh. cring_paths. }
    rewrite (log_convex_agree_nat F G recF recG one n : F N = G N) in uF, lF.
    split; [rewrite <- sh | rewrite sh2]; linarith.
  Qed.

  Lemma log_convex_agree_unit `{lem : ExcludedMiddle} `{ua : Univalence}
      (F G : R -> R) (convF : IsConvexOn (fun x => Build_HProp (0 < x)) F)
      (recF : forall x : R, 0 < x -> F (x + 1) = ln x + F x)
      (convG : IsConvexOn (fun x => Build_HProp (0 < x)) G)
      (recG : forall x : R, 0 < x -> G (x + 1) = ln x + G x) (one : F 1 = G 1)
      (x : R) (hx : 0 < x) (hx1 : x ≤ 1) : F x = G x.
  Proof.
    apply Rle_antisym.
    - pose proof (le_all_inv_INR _ (fun n => fst (log_convex_squeeze F G convF recF convG recG one x hx hx1 n))). linarith.
    - pose proof (le_all_inv_INR _ (fun n => snd (log_convex_squeeze F G convF recF convG recG one x hx hx1 n))). linarith.
  Qed.

  Lemma log_convex_agree_below `{lem : ExcludedMiddle} `{ua : Univalence}
      (F G : R -> R) (convF : IsConvexOn (fun x => Build_HProp (0 < x)) F)
      (recF : forall x : R, 0 < x -> F (x + 1) = ln x + F x)
      (convG : IsConvexOn (fun x => Build_HProp (0 < x)) G)
      (recG : forall x : R, 0 < x -> G (x + 1) = ln x + G x) (one : F 1 = G 1) (n : nat)
    : forall x : R, 0 < x -> x ≤ INR (S n) -> F x = G x.
  Proof.
    induction n as [| n IH]; intros x hx hxn.
    - apply (log_convex_agree_unit F G convF recF convG recG one); [exact hx |]. change (x ≤ 1 + 0) in hxn. linarith.
    - destruct (Rle_lt_dec x 1) as [l | g]; [exact (log_convex_agree_unit F G convF recF convG recG one x hx l) |].
      assert (hy : 0 < x - 1) by linarith.
      assert (e : x = x - 1 + 1) by cring_paths. rewrite e, (recF _ hy), (recG _ hy).
      change (x ≤ 1 + INR (S n)) in hxn.
      rewrite (IH (x - 1) hy ltac:(linarith)). reflexivity.
  Qed.

  Theorem log_convex_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (F G : R -> R) (convF : IsConvexOn (fun x => Build_HProp (0 < x)) F)
      (recF : forall x : R, 0 < x -> F (x + 1) = ln x + F x)
      (convG : IsConvexOn (fun x => Build_HProp (0 < x)) G)
      (recG : forall x : R, 0 < x -> G (x + 1) = ln x + G x) (one : F 1 = G 1)
      (x : R) (hx : 0 < x) : F x = G x.
  Proof.
    refine (Trunc_rec _ (archimedes x)). intros [n p].
    pose proof (INR_nonneg n).
    exact (log_convex_agree_below F G convF recF convG recG one n x hx ltac:(change (x ≤ 1 + INR n); linarith)).
  Qed.

End Unique.
