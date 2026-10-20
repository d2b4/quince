(** The real analysis along one path of the Robbins-Siegmund lemma
    ([Probability/RobbinsSiegmund]). An increasing sequence bounded
    above converges. For non-negative [v], [z] and [c] with
    [Σ_{k<t} c k ≤ C], if [Σ_{k<t} c k - v t - Σ_{k<t} z k] converges,
    then [Σ_{k<t} c k] converges, being increasing and bounded, so
    [v t + Σ_{k<t} z k] converges, so the increasing [Σ_{k<t} z k] is
    bounded and converges, and so does [v t]. A non-negative [y] with a
    limit [l] and bounded weighted sums [Σ_{k<t} a k y k], for weights of
    divergent sum, has [l = 0]: were [l > 0], from some [N] on
    [y k ≥ l/2], so the weighted sums would grow past every bound.

    Original; Robbins and Siegmund, "A convergence theorem for non
    negative almost supermartingales and some applications" (1971), for
    the argument.

    Contents:
    1. Increasing bounded sequences
    2. The path of the Robbins-Siegmund lemma

    Layer: Analysis.
    Dependencies: Sequences, Series, LimitAlgebra, LimitOrder,
    MonotoneConvergence, ProductDivergent; Reals Axioms, Ring, Order,
    Inequalities, Abs, Completeness, Sum; Numbers Linarith; Hierarchy
    Operations, Notations, Orders, OrderedRing, RangeSum; HoTT Basics,
    Types, Truncations, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing RangeSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Completeness Sum.
From Quince.Analysis Require Import Sequences Series LimitAlgebra LimitOrder MonotoneConvergence
  ProductDivergent.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. Increasing bounded sequences *)

Section Path.

  Context `{ExcludedMiddle}.

  (** An increasing sequence bounded above converges. *)
  Lemma growing_bounded_cv (u : nat -> R) (g : forall t, u t ≤ u (S t)) (C : R)
    (hC : forall t, u t ≤ C)
    : {l : R & Un_cv u l}.
  Proof.
    refine (growing_cv u g (tr (C; _))). intros x hx. strip_truncations.
    destruct hx as [t e]. rewrite e. exact (hC t).
  Qed.

  Lemma sum_range_succ_le (u : nat -> R) (h : forall t, 0 ≤ u t) (t : nat)
    : sum_range u t ≤ sum_range u (S t).
  Proof. change (sum_range u t ≤ sum_range u t + u t). pose proof (h t). linarith. Qed.

  (** * 2. The path of the Robbins-Siegmund lemma *)

  Context (v z c : nat -> R) (hv : forall t, 0 ≤ v t) (hz : forall t, 0 ≤ z t)
    (hc : forall t, 0 ≤ c t) (C : R) (hC : forall t, sum_range c t ≤ C).

  (** When [Σ_{k<t} c k - v t - Σ_{k<t} z k] converges, [v] converges and
      [Σ z] is finite. *)
  Theorem rs_path (w : R)
    (hw : Un_cv (fun t => sum_range c t - v t - sum_range z t) w)
    : ({l : R & Un_cv v l} * {s : R & infinite_sum z s})%type.
  Proof.
    destruct (growing_bounded_cv (sum_range c) (sum_range_succ_le c hc) C hC) as [lc hlc].
    assert (hp : Un_cv (fun t => v t + sum_range z t) (lc - w)).
    { refine (Un_cv_ext _ _ _ _ (CV_minus _ _ _ _ hlc hw)). intros t. ring_paths. }
    assert (hbz : bound (EUn (sum_range z))).
    { pose proof (Un_cv_bounded _ _ hp) as hb. strip_truncations. destruct hb as [M [_ hM]].
      refine (tr (M; _)). intros x hx. strip_truncations. destruct hx as [t e]. rewrite e.
      pose proof (hM t). pose proof (hv t). pose proof (Rle_abs (v t + sum_range z t)). linarith. }
    destruct (growing_cv (sum_range z) (sum_range_succ_le z hz) hbz) as [lz hlz].
    split.
    - exists (lc - w - lz). refine (Un_cv_ext _ _ _ _ (CV_minus _ _ _ _ hp hlz)). intros t.
      ring_paths.
    - exists lz. exact (Un_cv_shift_S _ _ hlz).
  Qed.

  (** A non-negative sequence [y] with a limit, whose weighted sums
      [Σ_{k<t} a k y k] are bounded for weights [a] of divergent sum,
      tends to 0. *)
  Theorem rs_path_zero (y a : nat -> R) (hy : forall t, 0 ≤ y t) (hpos : forall t, 0 ≤ a t)
    (l B : R) (hly : Un_cv y l) (hB : forall t, sum_range (fun k => a k * y k) t ≤ B)
    (hdiv : cv_infty (sum_range a))
    : l = 0.
  Proof.
    refine (Rle_antisym l 0 _ (Un_cv_ge_const y l 0 hly hy)).
    destruct (Rle_lt_dec l 0) as [h | h]; [exact h |]. apply Empty_rec.
    set (q := l / 2). assert (hq : 0 < q) by exact (Rhalf_pos l h).
    pose proof (hly q hq) as hN. strip_truncations. destruct hN as [N hN].
    pose proof (hdiv (sum_range a N + (B + 1) * (2 / l))) as hK. strip_truncations.
    destruct hK as [K hK].
    assert (low : forall d, q * sum_range a (d + N)%nat
                            ≤ sum_range (fun k => a k * y k) (d + N)%nat + q * sum_range a N).
    { intros d. induction d as [| d IH].
      - pose proof (sum_range_nonneg (fun k => a k * y k) N
                      (fun i _ => Rmult_le_pos _ _ (hpos i) (hy i))). cbn. linarith.
      - change (q * (sum_range a (d + N)%nat + a (d + N)%nat)
                ≤ sum_range (fun k => a k * y k) (d + N)%nat + a (d + N)%nat * y (d + N)%nat
                  + q * sum_range a N).
        pose proof (Rabs_def2 _ _ (hN (d + N)%nat (leq_add_l N d))) as [_ b].
        assert (b' : q ≤ y (d + N)%nat).
        { pose proof (Rhalf_sum l). unfold q in *. linarith. }
        pose proof (Rmult_le_compat_l _ _ _ (hpos (d + N)%nat) b').
        assert (e : q * (sum_range a (d + N)%nat + a (d + N)%nat)
                    = q * sum_range a (d + N)%nat + a (d + N)%nat * q) by ring_paths.
        rewrite e. linarith. }
    pose proof (low K) as lK. pose proof (hK (K + N)%nat (leq_add_r K N)) as hK'.
    pose proof (Rmult_lt_compat_l _ _ _ hq hK') as hq'.
    assert (e : q * (sum_range a N + (B + 1) * (2 / l)) = q * sum_range a N + (B + 1)).
    { unfold q. field_paths. assert (two : 0 < 2) by (pose proof Rlt_0_1; linarith).
      exact (Logic.conj (Rlt_Req_neq' _ two) (Rlt_Req_neq' _ h)). }
    rewrite e in hq'.
    pose proof (hB (K + N)%nat). linarith.
  Qed.

End Path.
