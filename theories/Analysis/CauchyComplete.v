(** Cauchy sequences of reals converge. The limit is the least upper
    bound, given by the completeness axiom of Reals/Completeness, of the
    reals that the sequence is eventually above; the Cauchy modulus
    pins it within any distance of a term, so no choice or excluded
    middle is used.

    Original. The statements follow Rocq Stdlib's Rseries.v and
    Rcomplete.v in name ([Cauchy_crit], [R_complete]) with the
    truncated existential in place of Stdlib's [exists]; nothing is
    copied.

    Contents:
    1. Cauchy sequences and the reals eventually below a sequence
    2. Convergence

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Dist Completeness.
From Quince.Analysis Require Import Sequences.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Cauchy sequences and the reals eventually below a sequence *)

Definition Cauchy_crit (u : nat -> R) : Type
  := forall eps : R, 0 < eps
     -> merely {N : nat & forall n m : nat, (N <= n)%nat -> (N <= m)%nat -> Rdist (u n) (u m) < eps}.

Definition eventually_below (u : nat -> R) (x : R) : HProp
  := Build_HProp (merely {N : nat & forall n : nat, (N <= n)%nat -> x < u n}).

Example Cauchy_crit_const : Cauchy_crit (fun _ => 0).
Proof.
  intros eps Heps. apply tr. exists 0%nat. intros n m _ _.
  exact (Rlt_rewrite_l (Rdist_eq 0)^ Heps).
Qed.

Lemma eventually_below_bound (u : nat -> R) (N : nat) (c : R)
  (h : forall n : nat, (N <= n)%nat -> u n < c) (x : R)
  : eventually_below u x -> x ≤ c.
Proof.
  intro e. refine (Trunc_rec _ e). intros [M HM].
  exact (Rlt_le_incl _ _ (Rlt_trans _ _ _ (HM _ (leq_nat_max_l M N)) (h _ (leq_nat_max_r M N)))).
Qed.

(** * 2. Convergence *)

Theorem R_complete (u : nat -> R) : Cauchy_crit u -> {l : R & Un_cv u l}.
Proof.
  intro hc.
  assert (hb : bound (eventually_below u)).
  { refine (Trunc_functor (-1) _ (hc 1 Rlt_0_1)). intros [N0 H0].
    exists (u N0 + 1). intros x ex.
    exact (eventually_below_bound u N0 _
             (fun n hn => snd (Rdist_lt_bounds _ _ _ (H0 n N0 hn (leq_refl N0)))) x ex). }
  assert (hi : merely {x : R & eventually_below u x}).
  { refine (Trunc_functor (-1) _ (hc 1 Rlt_0_1)). intros [N0 H0].
    exists (u N0 - 1). apply tr. exists N0. intros n hn.
    exact (fst (Rdist_lt_bounds _ _ _ (H0 n N0 hn (leq_refl N0)))). }
  destruct (completeness (eventually_below u) hb hi) as [l [ub least]].
  exists l. intros eps Heps. pose proof (Rhalf_pos eps Heps) as He.
  refine (Trunc_functor (-1) _ (hc (eps / 2) He)). intros [N HN].
  exists N. intros n hn.
  pose proof (fun k hk => Rdist_lt_bounds _ _ _ (HN k N hk (leq_refl N))) as near.
  pose proof (ub (u N - eps / 2) (tr (N; fun k hk => fst (near k hk)))) as low.
  pose proof (least (u N + eps / 2)
                (fun x ex => eventually_below_bound u N _ (fun k hk => snd (near k hk)) x ex)) as high.
  destruct (near n hn) as [h1 h2].
  apply Rdist_lt_of_bounds.
  - refine (Rle_lt_trans _ _ _ _ h1).
    refine (Rle_rewrite_r _ (Rplus_le_compat _ _ (- eps) (- eps) high (Rle_refl _))).
    refine (ap (fun w => u N + eps / 2 + - w) (Rhalf_sum eps)^ @ _). cring_paths.
  - refine (Rlt_le_trans _ _ _ h2 _).
    refine (Rle_rewrite_l _ (Rplus_le_compat _ _ eps eps low (Rle_refl _))).
    refine (ap (fun w => u N - eps / 2 + w) (Rhalf_sum eps)^ @ _). cring_paths.
Qed.

End Classical.
