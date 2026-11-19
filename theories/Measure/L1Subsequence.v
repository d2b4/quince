(** Convergence in [L¹] gives a subsequence converging almost everywhere ([ae_subseq_of_l1_cv]).
    Along indices where the integral of [|Fₙ - G|] is below [2⁻ᵏ], the partial sums of the
    [|F_(φ k) - G|] telescope in [L¹], so they are Cauchy almost everywhere, and their terms tend
    to [0] there.

    Original over [Measure/LpTelescope] and [Measure/LpComplete]. The statement is Axler, Measure,
    Integration & Real Analysis (GTM 282, 2020), 7.23, p. 205, read on the rendered page, at
    [p = 1]; his proof examines the proof of completeness, this one applies the telescope to the
    partial sums.

    Contents:
    1. The subsequence

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum CRingTactic.
From Quince.Combinatorics Require Import BoundedSearch.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences CauchyComplete PowLimit MonotoneSubsequence.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal Measure Integrable IntegralLinear
  LpIntegrable AlmostEverywhere LpSums LpTelescope LpComplete.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Section L1Subsequence.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}.

  (** * 1. The subsequence *)

  (** The least index past [m] where a sequence tending to [0] is below [2⁻ᵏ]. *)
  Definition null_index (u : nat -> R) (hc : Un_cv u 0) (k m : nat)
    : {N : nat & prod (m <= N)%nat (u N < pow (1 / 2) k)}.
  Proof.
    refine (minimal_n _ (fun N => LEM _ _) _).
    pose proof (hc _ (pow_lt _ k (Rhalf_pos 1 Rlt_0_1))) as h.
    strip_truncations. destruct h as [N hN].
    refine (tr (nat_max N m; (leq_nat_max_r _ _, _))).
    pose proof (hN (nat_max N m) (leq_nat_max_l _ _)) as q.
    unfold Rdist in q.
    assert (e : u (nat_max N m) - 0 = u (nat_max N m)) by cring_paths.
    rewrite e in q.
    exact (Rle_lt_trans _ _ _ (Rle_abs _) q).
  Defined. (* data: the index found by the search *)

  Example null_index_bound (u : nat -> R) (hc : Un_cv u 0) (k m : nat)
    : u (null_index u hc k m).1 < pow (1 / 2) k
    := snd (null_index u hc k m).2.

  Theorem ae_subseq_of_l1_cv (F : nat -> X -> R) `{forall n, IsIntegrable mu (F n)}
    (G : X -> R) `{!IsIntegrable mu G}
    (hc : Un_cv (fun n => integral mu (fun x => Rabs (F n x - G x))) 0)
    : {phi : nat -> nat & prod (increasing_index phi)
        (ae mu (fun x => Un_cv (fun k => F (phi k) x) (G x)))}.
  Proof.
    pose (idx := null_index _ hc).
    pose (phi := nat_rec (fun _ => nat) (idx 0%nat 0%nat).1 (fun k r => (idx (S k) (S r)).1)).
    assert (inc : increasing_index phi).
    { intros k. exact (fst (idx (S k) (S (phi k))).2). }
    assert (bd : forall k, integral mu (fun x => Rabs (F (phi k) x - G x)) < pow (1 / 2) k).
    { intros [| k]; [exact (snd (idx 0%nat 0%nat).2) | exact (snd (idx (S k) (S (phi k))).2)]. }
    pose (d := fun j x => F (phi j) x - G x).
    assert (id : forall j, IsIntegrable mu (fun x => Rabs (d j x))).
    { intros j.
      pose proof (integrable_opp mu G) as ng.
      pose proof (integrable_plus mu (F (phi j)) _ (IsIntegrable0 := _) (IsIntegrable1 := ng)) as m.
      exact (integrable_abs mu (d j) (IsIntegrable0 := m)). }
    pose (P := abs_sum d).
    assert (iP : forall n, IsIntegrable mu (P n)).
    { induction n as [| n IH].
      - exact (integrable_zero mu).
      - exact (integrable_plus mu (P n) (fun x => Rabs (d n x))). }
    assert (hF : forall n, IsLp mu 1 (P n)) by (intros n; exact _).
    assert (rg : forall k x, gap P k x = Rabs (d k x)).
    { intros k x. unfold gap. change (P (S k) x) with (P k x + Rabs (d k x)). cring_paths. }
    assert (he : forall k, lp_norm mu 1 (gap P k) ≤ pow (1 / 2) k).
    { intros k. rewrite (lp_norm_one mu (gap P k)).
      assert (r : (fun x => Rabs (gap P k x)) = fun x => Rabs (d k x)).
      { apply path_forall. intros x. rewrite rg. exact (Rabs_pos_eq _ (Rabs_pos _)). }
      rewrite r. exact (Rlt_le_incl _ _ (bd k)). }
    pose (c := ae_cauchy mu 1 (Rle_refl 1) P (fun k => pow (1 / 2) k)
                 (fun k => 2 * pow (1 / 2) k) he geometric_tail).
    refine (phi; (inc, ae_mono mu _ _ _ c)).
    intros x cx eps heps.
    pose proof (cx eps heps) as h.
    strip_truncations. destruct h as [N hN].
    refine (tr (N; fun k hk => _)).
    pose proof (hN (S k) k (leq_succ_r hk) hk) as q.
    unfold Rdist in q |- *.
    pose proof (rg k x) as r. unfold gap in r.
    rewrite r, (Rabs_pos_eq _ (Rabs_pos _)) in q. exact q.
  Qed.

End L1Subsequence.

End Classical.
