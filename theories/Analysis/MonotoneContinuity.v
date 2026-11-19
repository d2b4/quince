(** A nondecreasing function on the reals has a point of continuity in
    every open interval ([monotone_continuity_point]). The interval
    [(a, b)] is halved, the half over which the function rises less is
    kept, and the middle half of that is the next interval, so each
    interval lies strictly inside the last and the rise of the function
    over the [k]-th is at most [(f b - f a) (1/2)ᵏ]. The least upper
    bound of the left ends lies inside every interval, where the
    function's oscillation is below every positive bound.

    Original; Avigad, Hölzl and Serafin, A formally verified proof of
    the central limit theorem, arXiv 1405.7012v3, section 4.1, page 26,
    for the need of a continuity point in an arbitrary open interval
    (proved there by counting atoms; here by nested intervals).

    Contents:
    1. One halving step
    2. The nested intervals
    3. A continuity point
    4. Examples

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax Dist Pow
  Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Continuity MonotoneConvergence LimitAlgebra
  PowLimit.

Local Open Scope hierarchy_scope.

Section Monotone.

  Context (f : R -> R) (mono : forall s t, s ≤ t -> f s ≤ f t).

  (** * 1. One halving step *)

  (** The middle half of the half of [[u, v]] over which [f] rises less. *)
  Definition halve_step `{lem : ExcludedMiddle} `{ua : Univalence} (I : R * R) : R * R
    := let u := fst I in let v := snd I in let m := (u + v) / 2 in
       match Rle_lt_dec (f m - f u) (f v - f m) with
       | inl _ => (u + (m - u) / 4, m - (m - u) / 4)
       | inr _ => (m + (v - m) / 4, v - (v - m) / 4)
       end.

  Lemma halve_step_spec `{lem : ExcludedMiddle} `{ua : Univalence} (I : R * R) (h : fst I < snd I)
    : ((fst I < fst (halve_step I)) * (fst (halve_step I) < snd (halve_step I))
       * (snd (halve_step I) < snd I)
       * (f (snd (halve_step I)) - f (fst (halve_step I)) ≤ (f (snd I) - f (fst I)) / 2))%type.
  Proof.
    destruct I as [u v]; simpl in h. unfold halve_step; simpl.
    destruct (Rle_lt_dec (f ((u + v) / 2) - f u) (f v - f ((u + v) / 2))) as [hl | hr]; simpl.
    - assert (f u ≤ f (u + ((u + v) / 2 - u) / 4)) by (apply mono; linarith).
      assert (f ((u + v) / 2 - ((u + v) / 2 - u) / 4) ≤ f ((u + v) / 2)) by (apply mono; linarith).
      refine (_, _, _, _); linarith.
    - assert (f ((u + v) / 2) ≤ f ((u + v) / 2 + (v - (u + v) / 2) / 4)) by (apply mono; linarith).
      assert (f (v - (v - (u + v) / 2) / 4) ≤ f v) by (apply mono; linarith).
      refine (_, _, _, _); linarith.
  Qed.

  (** * 2. The nested intervals *)

  Definition nested `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (k : nat) : R * R := nat_iter k halve_step (a, b).

  Section Nested.

    Context (a b : R) (hab : a < b).

    Lemma nested_lt `{lem : ExcludedMiddle} `{ua : Univalence}
        (k : nat) : fst (nested a b k) < snd (nested a b k).
    Proof.
      induction k as [| k IH].
      - exact hab.
      - exact (snd (fst (fst (halve_step_spec _ IH)))).
    Qed.

    Lemma nested_lo_S `{lem : ExcludedMiddle} `{ua : Univalence}
        (k : nat) : fst (nested a b k) < fst (nested a b (S k)).
    Proof. exact (fst (fst (fst (halve_step_spec _ (nested_lt k))))). Qed.

    Lemma nested_hi_S `{lem : ExcludedMiddle} `{ua : Univalence}
        (k : nat) : snd (nested a b (S k)) < snd (nested a b k).
    Proof. exact (snd (fst (halve_step_spec _ (nested_lt k)))). Qed.

    Lemma nested_rise `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat)
      : f (snd (nested a b k)) - f (fst (nested a b k)) ≤ (f b - f a) * pow (/ 2) k.
    Proof.
      induction k as [| k IH].
      - rewrite pow_0. simpl. linarith.
      - pose proof (snd (halve_step_spec _ (nested_lt k))).
        rewrite pow_S. generalize dependent (pow (/ 2) k). intros q IH.
        assert (e : (f b - f a) * (/ 2 * q) = (f b - f a) * q / 2) by cring_paths.
        rewrite e. change (nested a b (S k)) with (halve_step (nested a b k)). linarith.
    Qed.

    Lemma nested_lo_le_hi `{lem : ExcludedMiddle} `{ua : Univalence}
        (j k : nat) : fst (nested a b j) ≤ snd (nested a b k).
    Proof.
      pose proof (growing_from (fun i => fst (nested a b i)) j
                    (fun i _ => Rlt_le_incl _ _ (nested_lo_S i)) _ (leq_nat_max_l j k)).
      pose proof (shrinking_from (fun i => snd (nested a b i)) k
                    (fun i _ => Rlt_le_incl _ _ (nested_hi_S i)) _ (leq_nat_max_r j k)).
      pose proof (nested_lt (nat_max j k)). simpl in *. linarith.
    Qed.

    (** * 3. A continuity point *)

    Lemma continuity_of_nested `{lem : ExcludedMiddle} `{ua : Univalence}
        (x : R) (lo : forall k, fst (nested a b k) ≤ x)
      (hi : forall k, x ≤ snd (nested a b k))
      : continuity_pt f x.
    Proof.
      apply continuity_pt_of_full. intros eps he.
      assert (hD : 0 ≤ f b - f a) by (pose proof (mono a b (Rlt_le_incl _ _ hab)); linarith).
      assert (hD1 : 0 < f b - f a + 1) by linarith.
      assert (h2 : 0 < / (2 : R)) by linarith.
      assert (h21 : / (2 : R) < 1) by linarith.
      refine (Trunc_functor (-1) _ (pow_lt_1_zero_pos (/ 2) h2 h21 (eps / (f b - f a + 1)) _)).
      2: { exact (Rdiv_pos _ _ he hD1). }
      intros [N hN]. destruct (Rdist_lt_bounds _ _ _ (hN N (leq_refl N))) as [_ hpow].
      pose proof (pow_le (/ 2) N (Rlt_le_incl _ _ h2)).
      pose proof (Rmult_bound_lt _ (f b - f a) (pow (/ 2) N) eps hD1 ltac:(linarith) ltac:(assumption)
                    ltac:(linarith)).
      pose proof (nested_rise N). pose proof (lo (S N)). pose proof (hi (S N)).
      pose proof (nested_lo_S N). pose proof (nested_hi_S N).
      exists (Rmin (x - fst (nested a b N)) (snd (nested a b N) - x)).
      assert (p1 : 0 < x - fst (nested a b N)) by linarith.
      assert (p2 : 0 < snd (nested a b N) - x) by linarith.
      refine (Rmin_pos _ _ p1 p2, _). intros y hy.
      destruct (Rdist_lt_bounds _ _ _ hy) as [hy1 hy2].
      pose proof (Rmin_l (x - fst (nested a b N)) (snd (nested a b N) - x)).
      pose proof (Rmin_r (x - fst (nested a b N)) (snd (nested a b N) - x)).
      pose proof (mono (fst (nested a b N)) y ltac:(linarith)).
      pose proof (mono y (snd (nested a b N)) ltac:(linarith)).
      pose proof (mono (fst (nested a b N)) x (lo N)).
      pose proof (mono x (snd (nested a b N)) (hi N)).
      apply Rdist_lt_of_bounds; linarith.
    Qed.

  End Nested.

  Theorem monotone_continuity_point `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (hab : a < b)
    : {x : R & ((a < x) * (x < b) * continuity_pt f x)%type}.
  Proof.
    pose (E := EUn (fun k => fst (nested a b k))).
    assert (ub : forall k, is_upper_bound E (snd (nested a b k))).
    { intros k y hy. strip_truncations. destruct hy as [j p]. rewrite p.
      exact (nested_lo_le_hi a b hab j k). }
    destruct (completeness E (tr (_; ub 0%nat)) (tr (a; tr (0%nat; idpath)))) as [x [hx least]].
    pose proof (fun k => hx _ (tr (k; idpath)) : fst (nested a b k) ≤ x) as lo.
    pose proof (fun k => least _ (ub k)) as hi.
    exists x. refine (_, _, continuity_of_nested a b hab x lo hi).
    - pose proof (nested_lo_S a b hab 0). pose proof (lo 1%nat). simpl in *. linarith.
    - pose proof (nested_hi_S a b hab 0). pose proof (hi 1%nat). simpl in *. linarith.
  Qed.

End Monotone.

(** * 4. Examples *)

Example nested_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (a b : R) : nested f a b 0 = (a, b) := idpath.

Example halve_step_const `{lem : ExcludedMiddle} `{ua : Univalence} (c u v : R)
  : halve_step (fun _ => c) (u, v) = (u + ((u + v) / 2 - u) / 4, (u + v) / 2 - ((u + v) / 2 - u) / 4).
Proof.
  unfold halve_step; simpl.
  destruct (Rle_lt_dec (c - c) (c - c)) as [_ | l].
  - reflexivity.
  - destruct (Rlt_irrefl _ l).
Qed.
