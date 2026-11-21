(** The periodic extension. A function [g] on [R] that is zero outside [(-π, π)] has a
    function of period [2π] that agrees with it on [[-π, π]]: move a point into
    [[-π, π]] by a multiple of the period and apply [g]. The two ends of the interval
    are the only points reached in two ways, and [g] is zero at both. If [g] is
    continuous so is the extension, because near any point of [[-2π, 2π]] it is
    [g (w) + g (w - 2π) + g (w + 2π)].

    Original over [Fourier/Periodic]. The notes of C. Rodriguez by A. Lin (MIT 18.102,
    Spring 2021), p. 85, read on the rendered page, assert this extension for the
    continuous functions with zero ends.

    Contents:
    1. Two points that differ by a multiple of the period
    2. The extension
    3. Continuity
    4. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Pi.
From Quince.Fourier Require Import Periodic.

Local Open Scope hierarchy_scope.

Section Extend.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} (g : R -> R) (hz : forall x, (x ≤ - pi) + (pi ≤ x) -> g x = 0).

  (** * 1. Two points that differ by a multiple of the period *)

  Lemma INR_S_period (k : nat) : INR (S k) * (2 * pi) = INR k * (2 * pi) + 2 * pi.
  Proof. cbn. cring_paths. Qed.

  Lemma INR_period_nonneg (k : nat) : 0 ≤ INR k * (2 * pi).
  Proof. exact (Rmult_le_pos _ _ (INR_nonneg k) (Rlt_le_incl _ _ two_pi_pos)). Qed.

  Lemma period_apart (a b : R) (b1 : b ≤ pi) (a1 : - pi ≤ a) (k : nat)
    (e : a + INR (S k) * (2 * pi) = b) : g a = g b.
  Proof.
    pose proof pi_pos.
    rewrite INR_S_period in e.
    pose proof (INR_period_nonneg k).
    assert (la : a ≤ - pi) by linarith.
    assert (lb : pi ≤ b) by linarith.
    rewrite (hz a (inl la)), (hz b (inr lb)). reflexivity.
  Qed.

  Lemma period_unique (m : nat) : forall (n : nat) (a b : R),
    - pi ≤ a -> a ≤ pi -> - pi ≤ b -> b ≤ pi
    -> a + INR m * (2 * pi) = b + INR n * (2 * pi) -> g a = g b.
  Proof.
    induction m as [| m IH]; intros n a b a0 a1 b0 b1 e.
    - destruct n as [| n].
      + assert (e0 : INR 0 * (2 * pi) = 0) by (cbn; cring_paths).
        rewrite e0 in e.
        apply ap. apply Rle_antisym; linarith.
      + refine (period_apart b a a1 b0 n _)^.
        assert (e0 : INR 0 * (2 * pi) = 0) by (cbn; cring_paths).
        rewrite e0 in e. linarith.
    - destruct n as [| n].
      + refine (period_apart a b b1 a0 m _).
        assert (e0 : INR 0 * (2 * pi) = 0) by (cbn; cring_paths).
        rewrite e0 in e. linarith.
      + rewrite !INR_S_period in e.
        refine (IH n a b a0 a1 b0 b1 _). linarith.
  Qed.

  (** * 2. The extension *)

  Definition periodic_extend (x : R) : R
    := g (x + INR (period_reduce_nat x).1 * (2 * pi)
          - INR (period_reduce_nat x).2.1 * (2 * pi)).

  Lemma periodic_extend_rep (x : R) (m n : nat)
    (l1 : - pi ≤ x + INR m * (2 * pi) - INR n * (2 * pi))
    (l2 : x + INR m * (2 * pi) - INR n * (2 * pi) ≤ pi)
    : periodic_extend x = g (x + INR m * (2 * pi) - INR n * (2 * pi)).
  Proof.
    unfold periodic_extend.
    destruct (period_reduce_nat x) as [m' [n' [l3 l4]]]; cbn [proj1 proj2].
    refine (period_unique (n' + m)%nat (n + m')%nat _ _ l3 l4 l1 l2 _).
    assert (e : forall i j : nat, INR (i + j)%nat * (2 * pi)
                  = INR i * (2 * pi) + INR j * (2 * pi)).
    { intros i j. rewrite INR_add. cring_paths. }
    rewrite !e. cring_paths.
  Qed.

  Theorem periodic_extend_periodic : periodic periodic_extend.
  Proof.
    intros x.
    destruct (period_reduce_nat x) as [m [n [l1 l2]]].
    rewrite (periodic_extend_rep x m n l1 l2).
    assert (e : x + 2 * pi + INR m * (2 * pi) - INR (S n) * (2 * pi)
                = x + INR m * (2 * pi) - INR n * (2 * pi)).
    { rewrite INR_S_period. cring_paths. }
    refine (periodic_extend_rep (x + 2 * pi) m (S n) _ _ @ ap g e).
    - rewrite e. exact l1.
    - rewrite e. exact l2.
  Qed.

  Theorem periodic_extend_eq (x : R) (l1 : - pi ≤ x) (l2 : x ≤ pi) : periodic_extend x = g x.
  Proof.
    assert (e0 : INR 0 * (2 * pi) = 0) by (cbn; cring_paths).
    assert (e : x + INR 0 * (2 * pi) - INR 0 * (2 * pi) = x) by (rewrite e0; cring_paths).
    refine (periodic_extend_rep x 0 0 _ _ @ ap g e).
    - rewrite e. exact l1.
    - rewrite e. exact l2.
  Qed.

  (** * 3. Continuity *)

  Lemma periodic_extend_near (w : R) (l1 : - (2 * pi) ≤ w) (l2 : w ≤ 2 * pi)
    : periodic_extend w = g w + g (w - 2 * pi) + g (w + 2 * pi).
  Proof.
    pose proof pi_pos.
    assert (e0 : INR 0 * (2 * pi) = 0) by (cbn; cring_paths).
    assert (e1 : INR 1 * (2 * pi) = 2 * pi) by (cbn; cring_paths).
    destruct (Rle_lt_dec w (- pi)) as [c | c].
    - assert (e : w + INR 1 * (2 * pi) - INR 0 * (2 * pi) = w + 2 * pi)
        by (rewrite e0, e1; cring_paths).
      refine (periodic_extend_rep w 1 0 _ _ @ ap g e @ _).
      + rewrite e. linarith.
      + rewrite e. linarith.
      + assert (m : w - 2 * pi ≤ - pi) by linarith.
        rewrite (hz w (inl c)), (hz (w - 2 * pi) (inl m)). cring_paths.
    - destruct (Rle_lt_dec pi w) as [d | d].
      + assert (e : w + INR 0 * (2 * pi) - INR 1 * (2 * pi) = w - 2 * pi)
          by (rewrite e0, e1; cring_paths).
        refine (periodic_extend_rep w 0 1 _ _ @ ap g e @ _).
        * rewrite e. linarith.
        * rewrite e. linarith.
        * assert (m : pi ≤ w + 2 * pi) by linarith.
          rewrite (hz w (inr d)), (hz (w + 2 * pi) (inr m)). cring_paths.
      + refine (periodic_extend_eq w _ _ @ _); [linarith | linarith |].
        assert (m1 : w - 2 * pi ≤ - pi) by linarith.
        assert (m2 : pi ≤ w + 2 * pi) by linarith.
        rewrite (hz (w - 2 * pi) (inl m1)), (hz (w + 2 * pi) (inr m2)). cring_paths.
  Qed.

  Theorem continuity_pt_periodic_extend (hg : forall x, continuity_pt g x) (x0 : R)
    : continuity_pt periodic_extend x0.
  Proof.
    pose proof pi_pos as hpi.
    destruct (period_reduce x0) as [s [[l1 l2] es]].
    pose (H := fun x => g (x + s) + g (x + s - 2 * pi) + g (x + s + 2 * pi)).
    assert (shift : forall c t, continuity_pt (fun x => g (x + s + c)) t).
    { intros c t. apply (continuity_pt_comp (fun x => x + s + c) g t); [| exact (hg _)].
      exact (continuity_pt_plus _ _ t
               (continuity_pt_plus _ _ t (continuity_pt_id t) (continuity_pt_const _ t))
               (continuity_pt_const _ t)). }
    assert (cH : continuity_pt H x0).
    { assert (c0 : continuity_pt (fun x => g (x + s)) x0).
      { apply (continuity_pt_comp (fun x => x + s) g x0); [| exact (hg _)].
        exact (continuity_pt_plus _ _ x0 (continuity_pt_id x0) (continuity_pt_const _ x0)). }
      exact (continuity_pt_plus _ _ x0 (continuity_pt_plus _ _ x0 c0 (shift _ x0)) (shift _ x0)). }
    assert (near : forall x, Rdist x x0 < pi -> periodic_extend x = H x).
    { intros x hx. destruct (Rdist_lt_bounds _ _ _ hx) as [b1 b2].
      refine ((es periodic_extend periodic_extend_periodic x)^ @ _).
      refine (periodic_extend_near (x + s) _ _); linarith. }
    assert (dx0 : Rdist x0 x0 < pi) by (rewrite Rdist_eq; exact hpi).
    apply continuity_pt_of_full. intros eps he.
    pose proof (continuity_pt_full H x0 cH eps he) as t.
    strip_truncations. destruct t as [d [hd hD]].
    assert (sel : {r : R & prod (0 < r) (prod (r ≤ d) (r ≤ pi))}).
    { destruct (Rle_lt_dec d pi) as [c | c].
      - exact (d; (hd, (Rle_refl _, c))).
      - exact (pi; (hpi, (Rlt_le_incl _ _ c, Rle_refl _))). }
    destruct sel as [r [hr [hrd hrp]]].
    refine (tr (r; (hr, fun x hx => _))).
    assert (hx1 : Rdist x x0 < pi) by linarith.
    assert (hx2 : Rdist x x0 < d) by linarith.
    rewrite (near x hx1), (near x0 dx0).
    exact (hD x hx2).
  Qed.

End Extend.

(** * 4. Examples *)

Example periodic_extend_at `{lem : ExcludedMiddle} `{ua : Univalence} (g : R -> R) (x : R)
  : periodic_extend g x
    = g (x + INR (period_reduce_nat x).1 * (2 * pi) - INR (period_reduce_nat x).2.1 * (2 * pi))
  := idpath.

Example periodic_extend_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : periodic_extend (fun _ => 0) x = 0 := idpath.
