(** The recursion of eqs. 59-61 and its stopping stage. A stage
    ([StageState]) is a number [K] of points, their indices
    [ι : Fin K -> Fin N] into the data, the set [T] of the indices
    already spanned, and a maximum-margin separator [ŵ] of the points
    [P̄_T x_{ι k}] ([MaxMarginStep.stage_pts]). Stage [0] is the data,
    with [T] empty ([stage0], [stage_pts_init]); each stage gives the
    next ([mm_stage]) by the step of DeepLearning/MaxMarginStep, whose
    points are separable, so have a maximum-margin separator
    ([mm_stage_step]). Stage [m] holds the points of the paper's [S̄_m],
    and its separator is [ŵ_{m+1}].

    A stage with a point has a successor with fewer, and one without
    has none in its successor ([step_K_lt], [step_K_zero]), so stage
    [m] keeps at most [N - m] points ([stage_K_bound]) and stage [N]
    none ([stage_stops]). The least stage without points
    ([stop_stage], by Combinatorics/BoundedSearch) is the paper's
    stopping stage [M ≤ N], the least [m] with [S̄_m = ∅].

    The separators are chosen by [MaxMargin.max_margin_exists], so the
    file assumes excluded middle and countable choice, as that does.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.1, eqs. 59-61 (pp. 26-27).

    Contents:
    1. The stages
    2. The stopping stage
    3. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Projective.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import FreeModule.
From Quince.Combinatorics Require Import BoundedSearch.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.DeepLearning Require Import LogisticSeparable MaxMargin MaxMarginStep BlockProjection.

Local Open Scope hierarchy_scope.

Section Stages.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d).

  (** * 1. The stages *)

  Definition StageState `{lem : ExcludedMiddle} `{ua : Univalence} : Type
    := {K : nat & {idx : Fin K -> Fin N & {T : Fin N -> Bool & {wh : fvec (R := R) d
         & IsMaxMargin (stage_pts X idx T) wh}}}}.

  Definition st_K `{lem : ExcludedMiddle} `{ua : Univalence} (s : StageState) : nat := s.1.

  Definition st_idx `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : StageState) : Fin (st_K s) -> Fin N := s.2.1.

  Definition st_T `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : StageState) : Fin N -> Bool := s.2.2.1.

  Definition st_wh `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : StageState) : fvec (R := R) d := s.2.2.2.1.

  Definition mm_stage_step `{lem : ExcludedMiddle} `{ua : Univalence} (s : StageState) : StageState
    := match s with
       | (K; (idx; (T; (wh; hwh)))) =>
           (next_K X idx T wh hwh; (next_idx X idx T wh hwh; (next_T X idx T wh hwh;
             max_margin_exists _ (next_separable X idx T wh hwh))))
       end.

  (** With [T] empty the points are the data. *)
  Lemma stage_pts_init `{lem : ExcludedMiddle} `{ua : Univalence}
      : stage_pts X idmap (fun _ => false) = X.
  Proof.
    apply path_forall; intro i. unfold stage_pts. apply cproj_fix. intro k.
    rewrite (mask_false X _ k idpath). exact (dot_zero_l _).
  Qed.

  Context (sep : IsSeparable X).

  Definition stage0 `{lem : ExcludedMiddle} `{ua : Univalence} : StageState
    := (N; (idmap; (fun _ => false;
         max_margin_exists _ (transport IsSeparable stage_pts_init^ sep)))).

  Fixpoint mm_stage `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) : StageState
    := match m with
       | O => stage0
       | S m' => mm_stage_step (mm_stage m')
       end.

  (** * 2. The stopping stage *)

  Lemma step_K_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : StageState) (e : st_K s = 0%nat) : st_K (mm_stage_step s) = 0%nat.
  Proof.
    destruct s as [K [idx [T [wh hwh]]]]. cbn in e |- *.
    destruct K as [| k]; [reflexivity | destruct (neq_nat_zero_succ k e^)].
  Qed.

  Lemma step_K_lt `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : StageState) (k0 : Fin (st_K s)) : (st_K (mm_stage_step s) < st_K s)%nat.
  Proof.
    destruct s as [K [idx [T [wh hwh]]]]. exact (next_K_lt X idx T wh hwh k0).
  Qed.

  Theorem stage_K_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (hm : (m <= N)%nat) : (st_K (mm_stage m) + m <= N)%nat.
  Proof.
    induction m as [| m IH].
    - change (N + 0 <= N)%nat. rewrite nat_add_zero_r. exact (leq_refl N).
    - pose proof (IH (leq_succ_l hm)) as b.
      change (st_K (mm_stage_step (mm_stage m)) + m.+1 <= N)%nat.
      destruct (mm_stage m) as [K [idx [T [wh hwh]]]].
      destruct K as [| k]; [exact hm |].
      change (next_K X idx T wh hwh + m.+1 <= N)%nat. change (k.+1 + m <= N)%nat in b.
      pose proof (next_K_lt X idx T wh hwh (inr tt)) as l.
      rewrite nat_add_succ_r.
      exact (leq_trans (leq_succ (nat_add_r_monotone m (leq_pred' l))) b).
  Qed.

  Theorem stage_stops `{lem : ExcludedMiddle} `{ua : Univalence} : st_K (mm_stage N) = 0%nat.
  Proof.
    pose proof (stage_K_bound N (leq_refl N)) as b. revert b.
    destruct (st_K (mm_stage N)) as [| k]; intro b; [reflexivity |].
    destruct (lt_irrefl N (leq_trans (leq_succ (leq_add_l N k)) b)).
  Qed.

  Theorem stop_stage `{lem : ExcludedMiddle} `{ua : Univalence}
    : {M : nat & (M <= N)%nat * (st_K (mm_stage M) = 0%nat)
                 * (forall m, st_K (mm_stage m) = 0%nat -> (M <= m)%nat)}%type.
  Proof.
    set (P := fun m => st_K (mm_stage m) = 0%nat).
    assert (Pdec : forall m, Decidable (P m)) by (intro; exact _).
    set (inhab := tr (N; stage_stops) : hexists P).
    pose proof (minimal_n_is_minimal P Pdec inhab) as mm.
    refine ((minimal_n P Pdec inhab).1; ((_, (minimal_n P Pdec inhab).2), _)).
    - strip_truncations. exact (mm N stage_stops).
    - intros m pm. strip_truncations. exact (mm m pm).
  Qed.

End Stages.

(** * 3. Examples *)

Section Examples.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X).

  Example st_K_stage0 `{lem : ExcludedMiddle} `{ua : Univalence}
      : st_K X (mm_stage X sep 0) = N := idpath.

  Example st_T_stage0 `{lem : ExcludedMiddle} `{ua : Univalence}
      : st_T X (mm_stage X sep 0) = fun _ => false := idpath.

  Example stage_succ `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) : mm_stage X sep m.+1 = mm_stage_step X (mm_stage X sep m) := idpath.

  (** Each stage carries the maximum-margin separator of its points. *)
  Example st_wh_max_margin `{lem : ExcludedMiddle} `{ua : Univalence} (s : StageState X)
    : IsMaxMargin (stage_pts X (st_idx X s) (st_T X s)) (st_wh X s)
    := s.2.2.2.2.

  Example st_K_step `{lem : ExcludedMiddle} `{ua : Univalence} (s : StageState X)
    : st_K X (mm_stage_step X s) = next_K X (st_idx X s) (st_T X s) (st_wh X s) s.2.2.2.2.
  Proof. destruct s as [K [idx [T [wh hwh]]]]. reflexivity. Qed.

End Examples.
