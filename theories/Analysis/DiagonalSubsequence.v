(** The diagonal subsequence: countably many uniformly bounded real
    sequences [u j] have one common subsequence along which every [u j]
    converges ([diagonal_subsequence]). Stage [j + 1] thins stage [j]
    by [bolzano_weierstrass] so that [u j] converges along it
    ([diagonal_stage], [diagonal_stage_converges]); a later stage is an
    earlier one composed with an increasing index
    ([diagonal_stage_factor]); and the [k]-th term of the diagonal is
    the [k]-th term of stage [k + 1]. Since
    [bolzano_weierstrass] returns its subsequence as data, the
    construction needs no countable choice.

    Original, the diagonal argument behind Helly's selection theorem,
    as in Avigad, Hölzl and Serafin, "A formally verified proof of the
    central limit theorem", arXiv 1405.7012v3, section 4.4, p. 31,
    which describes it in words only.

    Contents:
    1. The stages
    2. The diagonal
    3. Examples

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core Spaces.Nat.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms Abs.
From Quince.Analysis Require Import Sequences MonotoneSubsequence BolzanoWeierstrass.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.

(** * 1. The stages *)

Section Diagonal.
  Context `{Funext}.
  Variables (u : nat -> nat -> R) (M : R).

  (** The extraction that makes [u j] converge along [ψ]. *)
  Definition extract `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall j n, Rabs (u j n) ≤ M) (j : nat) (ψ : nat -> nat)
    := bolzano_weierstrass (fun n => u j (ψ n)) M (fun n => hb j (ψ n)).

  Fixpoint diagonal_stage `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall j n, Rabs (u j n) ≤ M) (j : nat) : nat -> nat
    := match j with
       | O => idmap
       | S j => let ψ := diagonal_stage hb j in fun k => ψ ((extract hb j ψ).1 k)
       end.

  Lemma diagonal_stage_increasing `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall j n, Rabs (u j n) ≤ M) (j : nat) : increasing_index (diagonal_stage hb j).
  Proof.
    induction j as [|j IH].
    - intro k. exact (leq_refl _).
    - exact (increasing_index_compose _ _ IH (fst (extract hb j (diagonal_stage hb j)).2)).
  Qed.

  (** The limit of [u j] along stage [j + 1]. *)
  Definition diagonal_limit `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall j n, Rabs (u j n) ≤ M) (j : nat) : R
    := (snd (extract hb j (diagonal_stage hb j)).2).1.

  Lemma diagonal_stage_converges `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall j n, Rabs (u j n) ≤ M) (j : nat)
    : Un_cv (fun k => u j (diagonal_stage hb (S j) k)) (diagonal_limit hb j).
  Proof. exact (snd (extract hb j (diagonal_stage hb j)).2).2. Qed.

  Lemma diagonal_stage_factor `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall j n, Rabs (u j n) ≤ M) (j i : nat) (hji : leq j i)
    : {θ : nat -> nat & increasing_index θ
        * forall k, diagonal_stage hb i k = diagonal_stage hb j (θ k)}.
  Proof.
    induction hji as [|i hji IH].
    - exact (idmap; (fun k => leq_refl _, fun k => idpath)).
    - destruct IH as [θ [hθ e]].
      refine (fun k => θ ((extract hb i (diagonal_stage hb i)).1 k);
              (increasing_index_compose _ _ hθ (fst (extract hb i (diagonal_stage hb i)).2), _)).
      intro k. exact (e _).
  Qed.

  (** * 2. The diagonal hb *)

  Definition diagonal `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall j n, Rabs (u j n) ≤ M) (k : nat) : nat := diagonal_stage hb (S k) k.

  Lemma diagonal_increasing `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall j n, Rabs (u j n) ≤ M) : increasing_index (diagonal hb).
  Proof.
    intro k. unfold diagonal.
    change (diagonal_stage hb (S (S k)) (S k))
      with (diagonal_stage hb (S k) ((extract hb (S k) (diagonal_stage hb (S k))).1 (S k))).
    apply (increasing_index_lt _ (diagonal_stage_increasing hb (S k))).
    pose proof (increasing_index_ge _ (fst (extract hb (S k) (diagonal_stage hb (S k))).2) (S k))
      as h.
    exact (leq_trans (leq_refl _) h).
  Qed.

  Lemma diagonal_converges `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall j n, Rabs (u j n) ≤ M) (j : nat)
    : Un_cv (fun k => u j (diagonal hb k)) (diagonal_limit hb j).
  Proof.
    intros eps he.
    pose proof (diagonal_stage_converges hb j eps he) as h. strip_truncations.
    destruct h as [N hN]. apply tr. exists (N + j)%nat. intros k hk.
    destruct (diagonal_stage_factor hb (S j) (S k) (leq_succ (leq_trans (leq_add_l _ _) hk)))
      as [θ [hθ e]].
    unfold diagonal. rewrite e. apply hN.
    exact (leq_trans (leq_trans (leq_add_r _ _) hk) (increasing_index_ge _ hθ k)).
  Qed.

End Diagonal.

Theorem diagonal_subsequence `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} (u : nat -> nat -> R) (M : R)
  (hb : forall j n, Rabs (u j n) ≤ M)
  : {φ : nat -> nat & increasing_index φ
      * {l : nat -> R & forall j, Un_cv (fun k => u j (φ k)) (l j)}}.
Proof.
  exact (diagonal u M hb; (diagonal_increasing u M hb,
         (diagonal_limit u M hb; diagonal_converges u M hb))).
Qed.

(** * 3. Examples *)

(** Stage [0] is the whole sequence. *)
Example diagonal_stage_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} (u : nat -> nat -> R) (M : R)
  (hb : forall j n, Rabs (u j n) ≤ M) : diagonal_stage u M hb 0 5 = 5%nat.
Proof. reflexivity. Qed.

(** For sequences constant in [n], the limit at [j] is the constant. *)
Example diagonal_limit_const `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} (c : nat -> R) (M : R)
  (hb : forall j (n : nat), Rabs (c j) ≤ M) (j : nat)
  : diagonal_limit (fun j _ => c j) M hb j = c j.
Proof. exact (UL_sequence _ _ _ (diagonal_stage_converges _ M hb j) (Un_cv_const (c j))). Qed.

