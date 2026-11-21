(** Forgetting under a cyclic task order. When [T] tasks are fitted in
    turn in the cyclic order [τ (m + c T) = m], with [‖X_m v‖ ≤ ‖v‖]
    for every task and [‖wstar‖ ≤ 1], the forgetting after [n] cycles,
    [k = n T] tasks, is at most [T²/√k] ([cyclic_forgetting_le]), for
    every dimension: Evron et al.'s Theorem 11, the upper bound.

    After [c] cycles the iterate is [Mᶜ (-wstar)] for the cyclic
    operator [M = P_{T-1} ⋯ P_0] ([proj_chain_cycles]), and each task is
    seen [n] times among the first [n T] ([sum_range_cycles]), so the
    bound (8) of [Learning/SequentialRegression] is
    [(1/T) Σ_{m<T} ‖(I - P_m) Mⁿ wstar‖²]. The last task's term is [0],
    since [Mⁿ] ends with [P_{T-1}]; each other term is at most
    [(m+1) · 2 √(T/n)] by Lemma 22a at [Mⁿ wstar] and Lemmas 22c–d
    ([Topology/ProjectionProducts]). Summing,
    [(1/T) Σ_{m<T-1} (m+1) · 2 √(T/n) = (T-1) √(T/n) ≤ T √(T/n) = T²/√(nT)].

    Tasks and cycles are counted from [0]. The paper states the bound
    for [k = nT ≥ T²] and [T ≥ 3]; its proof (p. 34) uses only
    [n ≥ 1], and here [T ≥ 1] and [n ≥ 1]. The lower bound [T²/(24ek)]
    and the dimension-dependent bound of Theorem 11 are not proved
    here. The order is given by [hc], cycles of [0, …, T-1], which is
    the paper's cyclic ordering counted from [0].

    Original, following Evron, Moroshko, Ward, Srebro and Soudry, *How
    catastrophic can catastrophic forgetting be in linear regression?*,
    COLT 2022, arXiv 2205.09588v2: Theorem 11's upper bound [T²/√k]
    (p. 10, recalled p. 33), with its proof in Appendix C.2.1 (p. 34).

    Contents:
    1. Cycles
    2. Theorem 11
    3. Examples

    Layer: Learning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Sqrt.
From Quince.Topology Require Import NearestPoint.
From Quince.Topology Require Import OrthoProjection.
From Quince.Topology Require Import ProjectionProducts.
From Quince.Learning Require Import SequentialRegression.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

(** * 1. Cycles *)

(** [2 Σ_{m<k} (m+1) = k (k+1)]. *)
Lemma sum_range_INR_succ `{ua : Univalence} (k : nat)
  : 2 * sum_range (fun m => INR (S m)) k = INR k * INR (S k).
Proof.
  induction k as [|k IH].
  - change (2 * 0 = 0 * (1 + 0) :> R). cring_paths.
  - rewrite sum_range_succ.
    change (2 * (sum_range (fun m => INR (S m)) k + (1 + INR k))
            = (1 + INR k) * (1 + (1 + INR k))).
    refine ((_ : _ = 2 * sum_range (fun m => INR (S m)) k + 2 * (1 + INR k)) @ _);
      [cring_paths|].
    rewrite IH. change (INR k * (1 + INR k) + 2 * (1 + INR k) = (1 + INR k) * (1 + (1 + INR k))).
    cring_paths.
Qed.

Section Cycles.
  Context {d : nat} (P : nat -> fvec (R := R) d -> fvec (R := R) d) (T : nat)
    (tau : nat -> nat) (hc : forall c m, (m < T)%nat -> tau (m + c * T)%nat = m).

  Lemma proj_chain_tail (c m : nat) (hm : (m <= T)%nat) (u x : fvec d)
    (h0 : proj_chain P tau (c * T)%nat u = x)
    : proj_chain P tau (m + c * T)%nat u = proj_prod P m x.
  Proof.
    induction m as [|m IH]; [exact h0|].
    change (P (tau (m + c * T)%nat) (proj_chain P tau (m + c * T)%nat u) = P m (proj_prod P m x)).
    rewrite (hc c m hm), (IH (leq_succ_l hm)). reflexivity.
  Qed.

  (** After [c] cycles, [Mᶜ]. *)
  Lemma proj_chain_cycles (c : nat) (u : fvec d)
    : proj_chain P tau (c * T)%nat u = nat_iter c (cyc_op P T) u.
  Proof.
    induction c as [|c IH]; [reflexivity|].
    exact (proj_chain_tail c T (leq_refl T) u _ IH).
  Qed.

  (** Each task is seen [n] times among the first [n T]. *)
  Lemma sum_range_cycles `{ua : Univalence} (g : nat -> R) (n : nat)
    : sum_range (fun t => g (tau t)) (n * T)%nat = INR n * sum_range g T.
  Proof.
    induction n as [|n IH].
    - change (0 = 0 * sum_range g T). cring_paths.
    - change (S n * T)%nat with (T + n * T)%nat.
      rewrite sum_range_add_tail, IH.
      rewrite (sum_range_ext _ g T (fun i hi => ap g (hc n i hi))).
      change (INR n * sum_range g T + sum_range g T = (1 + INR n) * sum_range g T).
      cring_paths.
  Qed.

End Cycles.

(** * 2. Theorem 11 *)

Section Forgetting.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {d : nat}
    {r : nat -> nat} (X : forall m, matrix (R := R) (r m) d)
    (P : nat -> fvec d -> fvec d)
    (hP : forall m u, IsNearest dot (null_space (X m)) u (P m u)).

  (** Evron et al., Theorem 11, the dimension-independent upper bound,
      after [n] cycles over [T] tasks. *)
  Theorem cyclic_forgetting_le (T n : nat) (hT : T <> 0%nat) (hn : n <> 0%nat)
    (tau : nat -> nat) (hc : forall c m, (m < T)%nat -> tau (m + c * T)%nat = m)
    (hX : forall m v, dot (matrix_apply (X m) v) (matrix_apply (X m) v) ≤ dot v v)
    (wstar : fvec d) (hs : dot wstar wstar ≤ 1) (w : nat -> fvec d)
    (hw : IsSequentialFit X tau wstar w)
    : forgetting X tau wstar w (n * T)%nat ≤ INR T * INR T / sqrt (INR (n * T)%nat).
  Proof.
    refine (Rle_trans _ _ _ (forgetting_le X P hP hX tau wstar w hw (n * T)%nat) _).
    rewrite (proj_chain_cycles P T tau hc n wstar).
    set (v := nat_iter n (cyc_op P T) wstar).
    set (g := fun m => dot (v - P m v) (v - P m v)).
    change (/ INR (n * T)%nat * sum_range (fun t => g (tau t)) (n * T)%nat
            ≤ INR T * INR T / sqrt (INR (n * T)%nat)).
    rewrite (sum_range_cycles T tau hc g n), (INR_mul_nat n T).
    destruct T as [|T]; [destruct (hT idpath)|].
    (* The last task's term is [0]: [Mⁿ] ends with [P_T]. *)
    assert (hlast : g T = 0).
    { destruct n as [|n]; [destruct (hn idpath)|].
      unfold g, v.
      change (cyc_op P (S T) (nat_iter n (cyc_op P (S T)) wstar))
        with (P T (proj_prod P T (nat_iter n (cyc_op P (S T)) wstar))).
      rewrite (nearest_map_idem dot (null_space (X T)) (P T) (hP T)).
      set (x := P T (proj_prod P T (nat_iter n (cyc_op P (S T)) wstar))).
      assert (e : x - x = 0) by (apply path_forall; intro i; change (x i - x i = 0); cring_paths).
      rewrite e. exact (dot_zero_l _). }
    rewrite sum_range_succ, hlast.
    (* Each other term, by Lemmas 22a and 22c-d. *)
    set (y := sqrt (INR (S T) / INR n)).
    assert (hsum : sum_range g T ≤ sum_range (fun m => INR (S m)) T * (2 * y)).
    { rewrite sum_range_mult_r. apply sum_range_le; intros m hm.
      refine (Rle_trans _ _ _ (proj_residual_le _ P hP (S T) m (leq_succ_r hm) v) _).
      apply Rmult_le_compat_l; [exact (INR_nonneg _)|].
      exact (cyc_decrease_le _ P hP (S T) n hn wstar hs). }
    pose proof (sum_range_INR_succ T) as gauss.
    set (N := INR n) in *. set (K := INR (S T)) in *.
    assert (hN : 0 < N) by (destruct n as [|n]; [destruct (hn idpath)|exact (INR_S_pos n)]).
    assert (hK : 0 < K) by exact (INR_S_pos T).
    assert (hNK : 0 < N * K) by exact (Rmult_lt_0_compat _ _ hN hK).
    assert (hy0 : 0 ≤ y) by exact (sqrt_pos _).
    (* [√(T/n) √(nT) = T]. *)
    assert (hys : y * sqrt (N * K) = K).
    { unfold y.
      rewrite <- (sqrt_mult_nonneg _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ hK)
                                         (Rlt_le_incl _ _ (Rinv_pos _ hN)))
                    (Rlt_le_incl _ _ hNK)).
      refine (ap sqrt (_ : _ = K * K) @ sqrt_square K (Rlt_le_incl _ _ hK)).
      cfield_paths. exact (Rlt_neq _ hN). }
    assert (hs0 : 0 < sqrt (N * K)) by exact (sqrt_lt_pos _ hNK).
    set (Sg := sum_range g T) in *. set (G := sum_range (fun m => INR (S m)) T) in *.
    refine (Rle_trans _ (/ K * Sg) _ (Rle_of_eq _ _ _) _).
    { cfield_paths. exact (Rlt_neq _ hN, Rlt_neq _ hK). }
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hK)) hsum) _).
    (* [(1/T) Σ_{m<T-1} (m+1) · 2 √(T/n) = (T-1) √(T/n) ≤ T √(T/n)]. *)
    refine (Rle_trans _ (INR T * y) _ (Rle_of_eq _ _ _) _).
    { refine ((_ : _ = / K * ((2 * G) * y)) @ _); [cring_paths|].
      rewrite gauss. cfield_paths. exact (Rlt_neq _ hK). }
    refine (Rle_trans _ (K * y) _ (Rmult_le_compat_r _ _ _ hy0 _) (Rle_of_eq _ _ _)).
    { change (INR T ≤ 1 + INR T). linarith. }
    refine ((_ : _ = K * (y * sqrt (N * K)) / sqrt (N * K)) @ _).
    { cfield_paths. exact (Rlt_neq _ hs0). }
    rewrite hys. reflexivity.
  Qed.

End Forgetting.

(** * 3. Examples *)

(** One task: the chain after [c] cycles is [c] projections. *)
Example proj_chain_one_task `{Funext} {d : nat} (P : nat -> fvec (R := R) d -> fvec (R := R) d)
  (u : fvec d)
  : proj_chain P (fun _ => 0%nat) (2 * 1)%nat u = nat_iter 2%nat (cyc_op P 1%nat) u.
Proof.
  refine (proj_chain_cycles P 1%nat (fun _ => 0%nat) _ 2%nat u).
  intros c [|m] hm; [reflexivity|]. destruct (not_lt_zero_r m (leq_pred' hm)).
Qed.

(** [2 (1 + 2 + 3) = 3 · 4]. *)
Example sum_range_INR_succ_three `{ua : Univalence}
  : 2 * sum_range (fun m => INR (S m)) 3 = INR 3 * INR 4
  := sum_range_INR_succ 3.
