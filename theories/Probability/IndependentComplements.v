(** Complements and blocks of mutually independent events. A mutually
    independent sequence stays mutually independent when it is shifted,
    [k ↦ U (m + k)], and under Univalence and [ExcludedMiddle] when one
    of its events is replaced by its complement; complementing the
    indices below [M] one at a time, the sequence of all complements is
    mutually independent. For the block [U 0 ⊓ ... ⊓ U n] the
    probability is the product, so for the complements of the block
    [U m, ..., U (m + n)] it is [∏ (1 - P (U (m + k)))], the form the
    second Borel-Cantelli lemma uses.

    Original; Durrett, *Probability: Theory and Examples*, section 2.1,
    for the statements.

    Contents:
    1. Shifted sequences
    2. Complements
    3. Blocks

    Layer: Probability.
    Dependencies: Independence, FiniteSelection, ProbabilityMeasure;
    Measure SigmaAlgebra, FiniteMeasure, MeasureMonotone; Reals Axioms,
    Ring; Hierarchy Operations, Notations, HPropLattice, Subsets; HoTT
    Basics, Types, Universes.TruncType, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Universes.TruncType ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Reals Require Import Axioms Ring.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure MeasureMonotone.
From Quince.Probability Require Import FiniteSelection ProbabilityMeasure Independence.

Local Open Scope hierarchy_scope.

(** The sequence [U] with [U k] replaced by [V]. *)
Definition seq_update {A : Type} (U : nat -> A) (k : nat) (V : A) : nat -> A
  := fun m => match dec (m = k) with inl _ => V | inr _ => U m end.

(** The events [U 0, ..., U n], intersected, and the product of [p 0, ..., p n]. *)
Fixpoint inter_upto {X : Type} (U : nat -> X -> HProp) (n : nat) : X -> HProp
  := match n with O => U 0%nat | S n' => inter_upto U n' ⊓ U (S n') end.

Fixpoint prod_upto (p : nat -> R) (n : nat) : R
  := match n with O => p 0%nat | S n' => prod_upto p n' * p (S n') end.

Example seq_update_at {A : Type} (U : nat -> A) (V : A) : seq_update U 2 V 2 = V := idpath.

Example inter_upto_one {X : Type} (U : nat -> X -> HProp)
  : inter_upto U 1 = U 0%nat ⊓ U 1%nat := idpath.

Example prod_upto_two (p : nat -> R) : prod_upto p 2 = p 0%nat * p 1%nat * p 2%nat := idpath.

Section Complements.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}.

  (** * 1. Shifted sequences *)

  Theorem mutual_shift (U : nat -> X -> HProp) (h : MutuallyIndependent P U) (m : nat)
    : MutuallyIndependent P (fun k => U (m + k)%nat).
  Proof.
    intros s N.
    (* the selection [s] moved up by [m] *)
    set (s' := fun j => match dec (m <= j)%nat with inl _ => s (j - m)%nat | inr _ => false end).
    assert (sm : forall k, s' (m + k)%nat = s k).
    { intro k. unfold s'.
      destruct (dec (m <= m + k)%nat) as [_ | n]; [| destruct (n (leq_add_r m k))].
      exact (ap s (nat_add_sub_cancel_l k m)). }
    assert (A : sel_inter (fun k => U (m + k)%nat) s N = sel_inter U s' (m + N)).
    { apply path_subset; intros x a.
      - pose proof (fst (sel_inter_iff _ s N x) a) as a'.
        refine (snd (sel_inter_iff U s' (m + N) x) (fun j l e => _)).
        unfold s' in e. destruct (dec (m <= j)%nat) as [le | _]; [| destruct (false_ne_true e)].
        pose proof (nat_add_sub_r_cancel le) as c.
        refine (transport (fun w => U w x) c (a' (j - m)%nat _ e)).
        refine (lt_reflects_add_l m _). exact (transport (fun w => (w < m + N)%nat) c^ l).
      - pose proof (fst (sel_inter_iff U s' (m + N) x) a) as a'.
        refine (snd (sel_inter_iff _ s N x) (fun k l e => _)).
        exact (a' (m + k)%nat (nat_add_l_strictly_monotone m l) (sm k @ e)). }
    assert (B : forall N', sel_prod (fun k => P (U (m + k)%nat)) s N'
                         = sel_prod (fun j => P (U j)) s' (m + N')).
    { intro N'. induction N' as [| N' IH].
      - rewrite nat_add_zero_r. refine (_ @ (sel_prod_none _ s' m (fun j l => _))^).
        + reflexivity.
        + unfold s'. destruct (dec (m <= j)%nat) as [le | _]; [| reflexivity].
          destruct (lt_irrefl m (lt_leq_lt_trans le l)).
      - rewrite nat_add_succ_r.
        change (sel_prod (fun k => P (U (m + k)%nat)) s N'
                  * (if s N' then P (U (m + N')%nat) else 1)
                = sel_prod (fun j => P (U j)) s' (m + N')
                  * (if s' (m + N')%nat then P (U (m + N')%nat) else 1)).
        rewrite IH, sm. reflexivity. }
    rewrite A, B. exact (h s' (m + N)%nat).
  Qed.

  (** * 2. Complements *)

  Lemma update_eq {A : Type} (U : nat -> A) (k : nat) (V : A) : seq_update U k V k = V.
  Proof. unfold seq_update. destruct (dec (k = k)) as [_ | n]; [reflexivity | destruct (n idpath)]. Qed.

  Lemma update_ne {A : Type} (U : nat -> A) (k m : nat) (V : A) (ne : m <> k)
    : seq_update U k V m = U m.
  Proof. unfold seq_update. destruct (dec (m = k)) as [e | _]; [destruct (ne e) | reflexivity]. Qed.

  Lemma mutual_congr (U V : nat -> X -> HProp) (e : forall k, U k = V k)
    (h : MutuallyIndependent P U)
    : MutuallyIndependent P V.
  Proof. exact (transport (MutuallyIndependent P) (path_forall _ _ e) h). Qed.

  Theorem mutual_update_compl (U : nat -> X -> HProp) (mU : forall k, is_measurable (U k))
    (h : MutuallyIndependent P U) (k : nat)
    : MutuallyIndependent P (seq_update U k (complement (U k))).
  Proof.
    intros s N. set (U' := seq_update U k (complement (U k))).
    (* a selection without [k] sees [U] *)
    assert (bad : (forall m, (m < N)%nat -> s m = true -> m <> k)
                  -> P (sel_inter U' s N) = sel_prod (fun j => P (U' j)) s N).
    { intro nk.
      assert (c : forall m, (m < N)%nat -> s m = true -> U m = U' m)
        by (intros m l e; exact (update_ne U k m _ (nk m l e))^).
      rewrite <- (sel_inter_congr U U' s N c),
        <- (sel_prod_congr _ _ s N (fun m l e => ap P (c m l e))).
      exact (h s N). }
    destruct (dec (s k = true)) as [sk | nsk]; [destruct (dec (k < N)%nat) as [lt | nlt] |].
    2: exact (bad (fun m l e p => nlt (transport (fun w => (w < N)%nat) p l))).
    2: exact (bad (fun m l e p => nsk (transport (fun w => s w = true) p e))).
    (* otherwise [P (A ⊓ U kᶜ) = P A - P (A ⊓ U k)] with [A] the rest of the selection *)
    assert (d : forall m, (m < N)%nat -> sel_drop s k m = true -> U m = U' m).
    { intros m _ e. refine (update_ne U k m _ _)^. intro p. destruct p^.
      unfold sel_drop in e.
      destruct (dec (k = k)) as [_ | n]; [destruct (false_ne_true e) | destruct (n idpath)]. }
    rewrite (sel_inter_drop U' s k N sk lt), (sel_prod_drop _ s k N sk lt).
    rewrite <- (sel_inter_congr U U' _ N d),
      <- (sel_prod_congr _ _ _ N (fun m l e => ap P (d m l e))).
    unfold U'. rewrite update_eq.
    pose proof (measurable_sel_inter U mU (sel_drop s k) N) as mA.
    set (A := sel_inter U (sel_drop s k) N) in *.
    pose proof (measure_split P (U k) A (mU k) mA) as sp.
    rewrite <- (sel_inter_drop U s k N sk lt), (h s N), (sel_prod_drop _ s k N sk lt),
      (h (sel_drop s k) N) in sp.
    rewrite (prob_compl P (U k) (mU k)).
    refine (_ @ ap (fun w => w - sel_prod (fun j => P (U j)) (sel_drop s k) N * P (U k)) sp^ @ _);
      ring_paths.
  Qed.

  Theorem mutual_compl (U : nat -> X -> HProp) (mU : forall k, is_measurable (U k))
    (h : MutuallyIndependent P U)
    : MutuallyIndependent P (fun k => complement (U k)).
  Proof.
    (* [C M]: the complements below [M], the events themselves from [M] on *)
    set (C := fun M j => match dec (j < M)%nat with inl _ => complement (U j) | inr _ => U j end).
    assert (mC : forall M j, is_measurable (C M j)).
    { intros M j. unfold C.
      destruct (dec (j < M)%nat); [exact (measurable_compl _ (mU j)) | exact (mU j)]. }
    assert (hC : forall M, MutuallyIndependent P (C M)).
    { intro M. induction M as [| M IH].
      - refine (mutual_congr U _ (fun j => _) h). unfold C.
        destruct (dec (j < 0)%nat) as [l | _]; [destruct (not_lt_zero_r _ l) | reflexivity].
      - refine (mutual_congr _ _ (fun j => _) (mutual_update_compl (C M) (mC M) IH M)).
        destruct (dec (j = M)) as [p | ne].
        + destruct p^. rewrite update_eq. unfold C.
          destruct (dec (M < M)%nat) as [l | _]; [destruct (lt_irrefl _ l) |].
          destruct (dec (M < M.+1)%nat) as [_ | n]; [reflexivity | destruct (n (leq_refl _))].
        + rewrite (update_ne _ M j _ ne). unfold C.
          destruct (dec (j < M)%nat) as [l | nl]; destruct (dec (j < M.+1)%nat) as [l' | nl'].
          * reflexivity.
          * destruct (nl' (leq_succ_r l)).
          * destruct (leq_succ_dichotomy l') as [e | l2];
              [destruct (ne (ap nat_pred e)) | destruct (nl l2)].
          * reflexivity. }
    intros s N.
    assert (c : forall m, (m < N)%nat -> s m = true -> C N m = complement (U m)).
    { intros m l _. unfold C. destruct (dec (m < N)%nat) as [_ | n]; [reflexivity | destruct (n l)]. }
    rewrite <- (sel_inter_congr _ _ s N c),
      <- (sel_prod_congr _ _ s N (fun m l e => ap P (c m l e))).
    exact (hC N s N).
  Qed.

  (** * 3. Blocks *)

  Theorem mutual_upto (U : nat -> X -> HProp) (h : MutuallyIndependent P U) (n : nat)
    : P (inter_upto U n) = prod_upto (fun k => P (U k)) n.
  Proof.
    assert (ei : forall n', inter_upto U n' = sel_inter U (fun _ => true) (S n')).
    { intro n'. induction n' as [| n' IH].
      - apply path_subset; [intros x u; exact (tt, u) | intros x [_ u]; exact u].
      - exact (ap (fun W => W ⊓ U (S n')) IH). }
    assert (ep : forall n', prod_upto (fun k => P (U k)) n'
                            = sel_prod (fun k => P (U k)) (fun _ => true) (S n')).
    { intro n'. induction n' as [| n' IH].
      - change (P (U 0%nat) = 1 * P (U 0%nat)). ring_paths.
      - exact (ap (fun w => w * P (U (S n'))) IH). }
    rewrite ei, ep. exact (h _ _).
  Qed.

  Corollary block_compl (U : nat -> X -> HProp) (mU : forall k, is_measurable (U k))
    (h : MutuallyIndependent P U) (m n : nat)
    : P (inter_upto (fun k => complement (U (m + k)%nat)) n)
      = prod_upto (fun k => 1 - P (U (m + k)%nat)) n.
  Proof.
    refine (mutual_upto _ (mutual_shift _ (mutual_compl U mU h) m) n @ _).
    exact (ap (fun q => prod_upto q n)
              (path_forall _ _ (fun k => prob_compl P _ (mU (m + k)%nat)))).
  Qed.

End Complements.
