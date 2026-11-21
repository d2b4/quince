(** The compact maps into a Banach space are closed under limits in the
    operator norm: if [‖A v − T_k v‖ ≤ e ‖v‖] for all large [k], for
    every [e > 0], and each [T_k] is compact, then [A] is compact
    ([iscompact_limit]).

    Written here, following Axler, *Measure, Integration & Real
    Analysis* (2020), 10.69(a) and its proof, p. 313. Axler refines the
    sets [Z_m] of indices on which the images under [T_m] lie within
    [1/m] of each other and takes the [m]-th index from [Z_m]; here the
    refinements are index maps [ψ_{m+1} = ψ_m ∘ χ_m], chosen by staged
    dependent choice at [nat * (nat -> nat)], and the diagonal is
    [k ↦ ψ_{k+1}(k)]. The bound is [1/(m+1)]. Axler's limit is in
    [B(V)]; here the convergence is the uniform bound above, so neither
    [A] nor the [T_k] need be linear or bounded, and the spaces are any
    normed modules over a ring with an absolute value, the codomain
    complete.

    Contents:
    1. The diagonal of a chain of subsequences
    2. The diagonal sequence is Cauchy
    3. The theorem

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Hierarchy Require Import DependentChoice.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Laws.
From Quince.Reals Require Import Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Topology Require Import Space.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import CompleteMetric.
From Quince.Analysis Require Import MonotoneSubsequence.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import CompactOperator.

Local Open Scope hierarchy_scope.

(** * 1. The diagonal of a chain of subsequences *)

Section Chain.

  (** [ψs (S m)] is [ψs m] after an increasing index map. *)
  Context (psis : nat -> nat -> nat)
    (hs : forall m, merely {chi : nat -> nat & prod (increasing_index chi)
                             (forall i, psis (S m) i = psis m (chi i))}).

  Lemma chain_increasing (h0 : forall i, psis 0%nat i = i) (m : nat)
    : increasing_index (psis m).
  Proof.
    induction m as [| m IH].
    - intro k. rewrite (h0 k), (h0 (S k)). exact (leq_refl _).
    - intro k. pose proof (hs m) as c. strip_truncations. destruct c as [chi [hchi e]].
      rewrite (e k), (e (S k)). exact (increasing_index_lt _ IH _ _ (hchi k)).
  Qed.

  (** A later index map takes its values among an earlier one's. *)
  Lemma chain_image (m k : nat) (hk : (m <= k)%nat) (i : nat)
    : merely {i' : nat & psis k i = psis m i'}.
  Proof.
    revert i. induction hk as [| k hk IH]; intro i.
    - exact (tr (i; idpath)).
    - pose proof (hs k) as c. strip_truncations. destruct c as [chi [_ e]].
      refine (Trunc_functor (-1) _ (IH (chi i))). intros [i' e'].
      exact (i'; e i @ e').
  Qed.

  Lemma chain_diagonal_increasing (h0 : forall i, psis 0%nat i = i)
    : increasing_index (fun k => psis (S k) k).
  Proof.
    intro k. pose proof (hs (S k)) as c. strip_truncations. destruct c as [chi [hchi e]].
    cbn beta. rewrite (e (S k)).
    exact (increasing_index_lt _ (chain_increasing h0 (S k)) _ _
             (increasing_index_ge chi hchi (S k))).
  Qed.

End Chain.

(** * 2. The diagonal sequence is Cauchy *)

Section Diagonal.

  Context {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E} `{Plus F, Zero F, Neg F, Scalar K F}
    (nE : E -> R) (nF : F -> R) `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF}.

  (** The three-term estimate of Axler's proof, at one [m]. *)
  Lemma three_term_bound `{lem : ExcludedMiddle} `{ua : Univalence} (A T : E -> F)
      (x y : E) (d M : R) (hd : 0 ≤ d) (hx : nE x ≤ M) (hy : nE y ≤ M)
      (hS : forall v, nF (A v - T v) ≤ d * nE v)
    : nF (A x - A y) ≤ d * M + nF (T x - T y) + d * M.
  Proof.
    pose proof (normed_minus_split abs nF (A x) (T x) (A y)) as a.
    pose proof (normed_minus_split abs nF (T x) (T y) (A y)) as b.
    pose proof (hS x) as c. pose proof (hS y) as c'.
    rewrite (normed_minus_sym abs nF (T y) (A y)) in b.
    pose proof (Rmult_le_compat_l _ _ _ hd hx). pose proof (Rmult_le_compat_l _ _ _ hd hy).
    linarith.
  Qed.

  Lemma diagonal_cauchy `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : nat -> E -> F) (A : E -> F)
      (lim : forall e, 0 < e -> merely {N : nat & forall k, (N <= k)%nat
               -> forall v, nF (A v - T k v) ≤ e * nE v})
      (u : nat -> E) (M : R) (hM : forall k, nE (u k) ≤ M) (psis : nat -> nat -> nat)
      (hs : forall m, merely {chi : nat -> nat & prod (increasing_index chi)
                               (forall i, psis (S m) i = psis m (chi i))})
      (hp : forall m i j,
          norm_dist nF (T m (u (psis (S m) i))) (T m (u (psis (S m) j))) < / INR (S m))
    : IsCauchy (norm_dist nF) (fun k => A (u (psis (S k) k))).
  Proof.
    intros e he.
    assert (hM0 : 0 ≤ M) by exact (Rle_trans _ _ _ (normed_nonneg (abs := abs) _) (hM 0%nat)).
    assert (he3 : 0 < e / 3) by positivity.
    pose (d := e / 3 / (M + 1)).
    assert (hd : 0 < d) by (unfold d; positivity).
    assert (hdM : d * M ≤ e / 3).
    { assert (e1 : d * (M + 1) = e / 3).
      { unfold d. cfield_paths. repeat split; positivity. }
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hd) (ltac:(linarith) : M ≤ M + 1)).
      linarith. }
    pose proof (lim d hd) as a. pose proof (Rinv_INR_lt _ he3) as b.
    strip_truncations. destruct a as [N0 a], b as [N1 b].
    refine (tr ((N0 + N1)%nat; fun p q hp' hq' => _)).
    pose (m := (N0 + N1)%nat).
    pose proof (chain_image psis hs (S m) (S p) (leq_succ hp') p) as ip.
    pose proof (chain_image psis hs (S m) (S q) (leq_succ hq') q) as iq.
    strip_truncations. destruct ip as [i ei], iq as [j ej].
    pose proof (three_term_bound A (T m) (u (psis (S p) p)) (u (psis (S q) q)) d M
                  (Rlt_le_incl _ _ hd) (hM _) (hM _) (a m (leq_add_r N0 N1))) as t.
    pose proof (hp m i j) as h1. rewrite <- ei, <- ej in h1.
    pose proof (b m (leq_add_l N1 N0)) as h2.
    unfold norm_dist in *. linarith.
  Qed.

End Diagonal.

(** * 3. The theorem *)

Section Limit.

  Context {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E} `{Plus F, Zero F, Neg F, Scalar K F}
    (nE : E -> R) (nF : F -> R) `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF}.

  #[local] Instance open_limit_F : Open F := open_metric (norm_dist nF).

  (** One refinement: a subsequence of [u ∘ ψ] on which the images
      under a compact [T] lie within [1/(m+1)] of each other. *)
  Lemma refine_step `{lem : ExcludedMiddle} `{ua : Univalence} (T : E -> F)
      (cT : IsCompactOperator nE nF T) (u : nat -> E) (M : R) (hM : forall k, nE (u k) ≤ M)
      (m : nat) (psi : nat -> nat)
    : merely {psi' : nat -> nat & prod
        (merely {chi : nat -> nat & prod (increasing_index chi) (forall i, psi' i = psi (chi i))})
        (forall i j, norm_dist nF (T (u (psi' i))) (T (u (psi' j))) < / INR (S m))}.
  Proof.
    pose proof (cT (fun k => u (psi k)) (tr (M; fun k => hM (psi k)))) as c.
    strip_truncations. destruct c as [chi [hchi [l hl]]].
    pose proof (cauchy_of_lim (norm_dist nF) _ l hl _ (Rinv_pos _ (INR_S_pos m))) as h.
    strip_truncations. destruct h as [N h].
    refine (tr ((fun i => psi (chi (i + N)%nat)); (tr ((fun i => chi (i + N)%nat); (_, _)), _))).
    - intro i. exact (hchi (i + N)%nat).
    - intro i. reflexivity.
    - intros i j. exact (h _ _ (leq_add_l N i) (leq_add_l N j)).
  Qed.

  (** Axler's 10.69(a). *)
  Theorem iscompact_limit `{lem : ExcludedMiddle} `{ua : Univalence}
      `{!IsComplete (norm_dist nF)} `{HasDependentChoice (nat * (nat -> nat))}
      (T : nat -> E -> F) (cT : forall k, IsCompactOperator nE nF (T k)) (A : E -> F)
      (lim : forall e, 0 < e -> merely {N : nat & forall k, (N <= k)%nat
               -> forall v, nF (A v - T k v) ≤ e * nE v})
    : IsCompactOperator nE nF A.
  Proof.
    intros u hu. strip_truncations. destruct hu as [M hM].
    pose (Rel := fun (m : nat) (psi psi' : nat -> nat) => Build_HProp (prod
        (merely {chi : nat -> nat & prod (increasing_index chi) (forall i, psi' i = psi (chi i))})
        (forall i j, norm_dist nF (T m (u (psi' i))) (T m (u (psi' j))) < / INR (S m)))).
    refine (Trunc_rec _ (dependent_choice_staged Rel
                           (fun m psi => refine_step (T m) (cT m) u M hM m psi) idmap)).
    intros [psis [h0 hs]].
    pose proof (diagonal_cauchy abs nE nF T A lim u M hM psis (fun m => fst (hs m))
                  (fun m => snd (hs m))) as c.
    refine (Trunc_functor (-1) _ (complete (norm_dist nF) _ c)). intros [x lx].
    exact ((fun k => psis (S k) k);
           (chain_diagonal_increasing psis (fun m => fst (hs m)) (fun i => ap10 h0 i), (x; lx))).
  Qed.

End Limit.
