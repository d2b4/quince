(** Faà di Bruno's formula for real functions of one real variable,
    summed over set partitions:
    [(g ∘ f)⁽ⁿ⁾ (t) = Σ_π g⁽|π|⁾ (f t) Π_{B ∈ π} f⁽|B|⁾ (t)], the sum
    over the partitions [π] of [Fin n] that [setparts] lists, [|π|] the
    number of blocks and [|B|] the size of a block. Given derivative
    towers [Df] of [f] and [Dg] of [g] on the whole line, [D k] derivable
    with derivative [D (k + 1)] for [k < n], the sums [fdb_real k] form
    a tower of [g ∘ f] of the same order ([fdb_real_tower],
    [faa_di_bruno_real]). The proof is Hardy's induction: the derivative
    of the term of a partition [p] is, by the chain rule on [g⁽ʲ⁾ ∘ f],
    the term of [p] with the new element as a block of its own
    ([sp_new]), plus, by the product rule, the terms with it added to
    each block ([sp_ins]); the two list every partition of [n + 1]
    elements ([setparts_sum_succ], [setparts_sum_range]). These two
    sums are stated in any commutative monoid.

    The results take [ExcludedMiddle] and, through the reals,
    [Univalence], but no choice.

    Written here, following Hardy, "Combinatorics of Partial
    Derivatives", Electron. J. Combin. 13 (2006) #R1, arXiv
    math/0601149v1: section 4.3, equation (10), p. 8, for the statement,
    Proposition 1 (section 2, p. 4) with all the variables identified;
    and the proof of Proposition 1, section 3, p. 5, for the induction.
    Hardy names no differentiability hypothesis (p. 12, he "disdains
    even to mention" it); here [f] and [g] have towers of order [n] on
    the whole line, and the formula is stated for the orders up to [n].

    Contents:
    1. Sums over set partitions
    2. The terms and their sums
    3. The derivative of a term
    4. The formula
    5. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List ListLength ListPairs FinSets Operations Notations Monoid
  Update CRingTactic RangeSum.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import ListSum ListConcat ListSumMap FiniteSumRing
  SetPartition.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Analysis Require Import Derivatives ChainRule LimitFiniteSum.
From Quince.Differential Require Import FormSums.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Sums over set partitions *)

Section SetPartSums.

  Context `{Funext} {A : Type} `{Plus A, Zero A} `{!IsCommutativeMonoid (A := A) plus zero}.

  (** A sum over the list of [Fin m] is the sum over [Fin m]. *)
  Lemma list_sum_fin_list {X : Type} (h : X -> A) (m : nat) (g : Fin m -> X)
    : list_sum (list_map h (fin_list m g)) = sum_fin m (fun i => h (g i)).
  Proof.
    revert g. induction m as [| m IH]; intro g.
    - reflexivity.
    - change (h (g (inr tt)) + list_sum (list_map h (fin_list m (fun i => g (inl i))))
              = sum_fin m (fun i => h (g (inl i))) + h (g (inr tt))).
      rewrite IH. exact (commonoid_comm _ _).
  Qed.

  (** Hardy's generation, summed: a partition of [n + 1] elements into
      [j + 1] blocks has the new element alone, or in one of the blocks
      of a partition of [n] elements into [j + 1]. *)
  Lemma setparts_sum_succ (n j : nat) (T : SetPart n.+1 j.+1 -> A)
    : list_sum (list_map T (setparts n.+1 j.+1))
      = list_sum (list_map (fun p => T (sp_new p)) (setparts n j))
        + list_sum (list_map (fun p => sum_fin j.+1 (fun b => T (sp_ins p b)))
                             (setparts n j.+1)).
  Proof.
    change (setparts n.+1 j.+1)
      with (list_map sp_new (setparts n j)
            ++ list_concat (list_map (fun p => list_map (sp_ins p) (fin_list j.+1 idmap))
                                     (setparts n j.+1))).
    rewrite list_map_app. unfold list_sum. rewrite fold_list_app. apply ap011.
    - rewrite <- list_map_compose. reflexivity.
    - fold (list_sum (A := A)).
      rewrite list_map_concat, list_sum_concat, <- !list_map_compose.
      apply ap. apply (ap (fun F => list_map F _)). apply path_forall. intro p.
      rewrite <- list_map_compose. exact (list_sum_fin_list _ _ _).
  Qed.

  (** The same over every number of blocks: the terms of [sp_new p] and
      of each [sp_ins p b], over the partitions [p] of [k] elements, are
      the terms of the partitions of [k + 1] elements. *)
  Lemma setparts_sum_range (k : nat) (T : forall j, SetPart (S k) j -> A)
    : sum_range (fun j : nat => list_sum (list_map (fun p => T (S j) (sp_new p)) (setparts k j))
                          + list_sum (list_map (fun p => sum_fin j (fun b => T j (sp_ins p b)))
                                               (setparts k j))) (S k)
      = sum_range (fun j => list_sum (list_map (T j) (setparts (S k) j))) (S (S k)).
  Proof.
    set (New (j : nat) := list_sum (list_map (fun p => T (S j) (sp_new p)) (setparts k j))).
    set (Ins (j : nat) := list_sum (list_map (fun p => sum_fin j (fun b => T j (sp_ins p b)))
                                             (setparts k j))).
    unfold sum_range.
    rewrite fold_range_op, (fold_range_shift (fun j => list_sum (list_map (T j) _))).
    change (list_sum (list_map (T 0%nat) (setparts (S k) 0%nat))) with (zero : A).
    rewrite (monoid_unit_l (op := plus) (unit := zero)).
    rewrite (fold_range_ext plus zero _ (fun i => New i + Ins (S i)) (S k)
               (fun i _ => setparts_sum_succ k i (T (S i)))).
    rewrite fold_range_op. apply ap.
    change (fold_range plus zero Ins (S k) = fold_range plus zero (fun i => Ins (S i)) (S k)).
    rewrite (fold_range_shift Ins).
    assert (e0 : Ins 0%nat = 0) by exact (list_sum_map_zero _).
    assert (e1 : Ins (S k) = 0).
    { unfold Ins. rewrite (setparts_nil_lt k (S k) (leq_refl _)). reflexivity. }
    change (fold_range plus zero (fun i => Ins (S i)) (S k))
      with (fold_range plus zero (fun i => Ins (S i)) k + Ins (S k)).
    rewrite e0, e1, (monoid_unit_l (op := plus) (unit := zero)). exact (monoid_unit_r _)^.
  Qed.

End SetPartSums.

(** * 2. The terms and their sums *)

Section FaaDiBruno.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} (Df Dg : nat -> R -> R).

  (** The term of a partition [p] of [n] elements into [j] blocks:
      [g⁽ʲ⁾ (f t)] times the product over the blocks of [f⁽|B|⁾ (t)]. *)
  Definition fdb_term {n j : nat} (p : SetPart n j) (t : R) : R
    := Dg j (Df 0%nat t) * prod_fin j (fun b => Df (length (sp_blocks p b)) t).

  (** The terms of the partitions into [j] blocks. *)
  Definition fdb_level (n j : nat) (t : R) : R
    := list_sum (list_map (fun p => fdb_term p t) (setparts n j)).

  (** The formula's right side: the terms of every partition of [n]
      elements, into [0] to [n] blocks. *)
  Definition fdb_real (n : nat) (t : R) : R
    := sum_range (fun j => fdb_level n j t) n.+1.

  (** * 3. The derivative of a term *)

  (** The derivative of the term of [p] is the term of [p] with the new
      element as a block of its own, by the chain rule, plus the terms
      with it added to each block, by the product rule. *)
  Lemma fdb_term_deriv {n j : nat} (p : SetPart n j) (t : R)
      (hg : derivable_pt_lim (Dg j) (Df 0%nat t) (Dg j.+1 (Df 0%nat t)))
      (hf0 : derivable_pt_lim (Df 0%nat) t (Df 1%nat t))
      (hf : forall b, derivable_pt_lim (Df (length (sp_blocks p b))) t
                                       (Df (length (sp_blocks p b)).+1 t))
    : derivable_pt_lim (fdb_term p) t
        (fdb_term (sp_new p) t + sum_fin j (fun b => fdb_term (sp_ins p b) t)).
  Proof.
    pose proof (derivable_pt_lim_mult _ _ t _ _
                  (derivable_pt_lim_comp (Df 0%nat) (Dg j) t _ _ hf0 hg)
                  (derivable_pt_lim_prod_fin (fun b s => Df (length (sp_blocks p b)) s) _ t hf))
      as d.
    refine (transport (derivable_pt_lim (fdb_term p) t) _ d).
    apply ap011.
    - unfold fdb_term.
      change (prod_fin j.+1 ?F) with (prod_fin j (fun a => F (inl a)) * F (inr tt)).
      cbn [sp_blocks length].
      rewrite (prod_fin_ext j _ (fun a => Df (length (sp_blocks p a)) t)
                 (fun a => ap (fun m => Df m t) (length_list_map _ _))).
      cring_paths.
    - unfold fdb_term. rewrite sum_fin_mult_l. apply sum_fin_ext. intro b.
      apply ap. apply prod_fin_ext. intro c. cbn [sp_blocks].
      destruct (dec (c = b)) as [e | ne].
      + destruct e. rewrite update_same. cbn [length]. rewrite length_list_map. reflexivity.
      + rewrite update_other by exact (fun e => ne e^). rewrite length_list_map. reflexivity.
  Qed.

  (** * 4. The formula *)

  (** A finite sum of derivable functions. *)
  Lemma derivable_pt_lim_sum_range (F L : nat -> R -> R) (t : R) (N : nat)
      (h : forall j, (j < N)%nat -> derivable_pt_lim (F j) t (L j t))
    : derivable_pt_lim (fun s => sum_range (fun j => F j s) N) t (sum_range (fun j => L j t) N).
  Proof.
    induction N as [| N IH].
    - exact (derivable_pt_lim_const _ _).
    - exact (derivable_pt_lim_plus _ _ t _ _ (IH (fun j hj => h j (leq_succ_r hj)))
               (h N (leq_refl _))).
  Qed.

  (** The formula: if [Df] and [Dg] are towers of order [n], each [D k]
      derivable with derivative [D (k + 1)] for [k < n], then so is
      [fdb_real]. *)
  Theorem fdb_real_tower (n : nat)
      (hf : forall k t, (k < n)%nat -> derivable_pt_lim (Df k) t (Df k.+1 t))
      (hg : forall k y, (k < n)%nat -> derivable_pt_lim (Dg k) y (Dg k.+1 y))
      (k : nat) (t : R) (hk : (k < n)%nat)
    : derivable_pt_lim (fdb_real k) t (fdb_real k.+1 t).
  Proof.
    pose (New j := list_sum (list_map (fun p => fdb_term (sp_new p) t) (setparts k j))).
    pose (Ins j := list_sum (list_map (fun p => sum_fin j (fun b => fdb_term (sp_ins p b) t))
                                      (setparts k j))).
    assert (d : derivable_pt_lim (fdb_real k) t (sum_range (fun j => New j + Ins j) k.+1)).
    { refine (derivable_pt_lim_sum_range (fdb_level k) (fun j _ => New j + Ins j) t k.+1
                (fun j _ => _)).
      unfold New, Ins. rewrite <- list_sum_map_plus.
      apply derivable_pt_lim_list_sum. intro p.
      apply fdb_term_deriv.
      - exact (hg j _ (leq_trans (leq_succ (setpart_le p)) hk)).
      - exact (hf 0%nat t (leq_trans (leq_succ (leq_zero_l k)) hk)).
      - intro b. exact (hf _ t (leq_trans (leq_succ (length_sp_blocks_le p b)) hk)). }
    refine (transport _ _ d).
    exact (setparts_sum_range k (fun j p => fdb_term p t)).
  Qed.

  (** The sum at [0] is [g (f t)]. *)
  Lemma fdb_real_zero (t : R) : fdb_real 0%nat t = Dg 0%nat (Df 0%nat t).
  Proof.
    unfold fdb_real, fdb_level, fdb_term.
    cbn [setparts list_map sum_range fold_range list_sum fold_list fold_right].
    change (prod_fin 0%nat ?F) with (1 : R). cring_paths.
  Qed.

  (** Hardy's (10): towers of order [n] of [f] and [g] give one of
      [g ∘ f], with [fdb_real k] its [k]-th derivative. *)
  Theorem faa_di_bruno_real (n : nat) (f g : R -> R)
      (hf0 : forall t, Df 0%nat t = f t) (hg0 : forall y, Dg 0%nat y = g y)
      (hf : forall k t, (k < n)%nat -> derivable_pt_lim (Df k) t (Df k.+1 t))
      (hg : forall k y, (k < n)%nat -> derivable_pt_lim (Dg k) y (Dg k.+1 y))
    : (forall t, fdb_real 0%nat t = g (f t))
      * (forall k t, (k < n)%nat -> derivable_pt_lim (fdb_real k) t (fdb_real k.+1 t)).
  Proof.
    split.
    - intro t. rewrite fdb_real_zero, hf0. exact (hg0 _).
    - exact (fdb_real_tower n hf hg).
  Qed.

  (** * 5. Examples *)

  (** The partition [{1} {2}] gives [g'' (f t) (f' t)²]. *)
  Example fdb_term_two (t : R)
    : fdb_term (sp_new (sp_new sp_nil)) t = Dg 2%nat (Df 0%nat t) * (Df 1%nat t * Df 1%nat t).
  Proof.
    unfold fdb_term.
    repeat change (prod_fin (S ?m) ?F) with (prod_fin m (fun a => F (inl a)) * F (inr tt)).
    change (prod_fin 0%nat ?F) with (1 : R). cbn [sp_blocks length list_map]. cring_paths.
  Qed.

  (** One partition of two elements into one block, [{1, 2}]. *)
  Example fdb_level_two_one (t : R)
    : fdb_level 2%nat 1%nat t = Dg 1%nat (Df 0%nat t) * Df 2%nat t.
  Proof.
    unfold fdb_level, fdb_term.
    cbn [setparts list_map list_sum fold_list fold_right fin_list list_concat app].
    change (prod_fin 1%nat ?F) with (prod_fin 0%nat (fun a => F (inl a)) * F (inr tt)).
    change (prod_fin 0%nat ?F) with (1 : R).
    cbn [sp_blocks length list_map].
    match goal with |- context [dec ?P] => destruct (dec P) as [_ | ne] end;
      [cbn [length]; cring_paths | destruct (ne idpath)].
  Qed.

  (** The first derivative is the chain rule. *)
  Example fdb_real_one (t : R) : fdb_real 1%nat t = Dg 1%nat (Df 0%nat t) * Df 1%nat t.
  Proof.
    unfold fdb_real, fdb_level, fdb_term.
    cbn [setparts list_map sum_range fold_range list_sum fold_list fold_right fin_list
         list_concat app].
    repeat change (prod_fin (S ?m) ?F) with (prod_fin m (fun a => F (inl a)) * F (inr tt)).
    change (prod_fin 0%nat ?F) with (1 : R). cbn [sp_blocks length list_map]. cring_paths.
  Qed.

  (** The second: [(g ∘ f)'' = g' (f) f'' + g'' (f) (f')²]. *)
  Example fdb_real_two (t : R)
    : fdb_real 2%nat t
      = Dg 1%nat (Df 0%nat t) * Df 2%nat t + Dg 2%nat (Df 0%nat t) * (Df 1%nat t * Df 1%nat t).
  Proof.
    unfold fdb_real, fdb_level, fdb_term.
    cbn [setparts list_map sum_range fold_range list_sum fold_list fold_right fin_list
         list_concat app].
    repeat change (prod_fin (S ?m) ?F) with (prod_fin m (fun a => F (inl a)) * F (inr tt)).
    change (prod_fin 0%nat ?F) with (1 : R).
    cbn [sp_blocks length list_map].
    match goal with |- context [dec ?P] => destruct (dec P) as [_ | ne] end;
      [cbn [length]; cring_paths | destruct (ne idpath)].
  Qed.

End FaaDiBruno.
