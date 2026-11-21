(** Positive operators, and the words in [T] and [I − T]. A map [S] on
    a real inner product space is positive ([IsPositiveOp]) when
    [⟨S v, v⟩ ≥ 0] for every [v]. For a self-adjoint [C], [C X C] is
    positive whenever [X] is ([positive_sandwich]). For a linear
    self-adjoint [T] with [T] and [I − T] positive:
    [T − T²] is positive ([positive_sub_square]), since
    [⟨(T − T²) v, v⟩ = ⟨(I − T) T v, T v⟩ + ⟨T (I − T) v, (I − T) v⟩];
    so [‖T v‖² ≤ ⟨T v, v⟩] ([square_le_form]); and every word
    [Tᵏ (I − T)ʲ] is positive ([positive_word]), being [C X C] with [C]
    a word and [X] one of [I], [T], [I − T], [T (I − T)].

    Written here. The identity for [T − T²] replaces a Cauchy–Schwarz
    inequality for the semi-inner product [⟨T u, w⟩].

    Contents:
    1. Positive operators
    2. [T − T²] and the square bound
    3. Words in [T] and [I − T]
    4. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Functional Require Import SelfAdjoint.

Local Open Scope hierarchy_scope.

Section Positive.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Local Notation nrm := (inner_norm ip).

  (** * 1. Positive operators *)

  (** [⟨S v, v⟩ ≥ 0] for every [v]. *)
  Definition IsPositiveOp (S : V -> V) : Type := forall v, 0 ≤ ip (S v) v.

  (** [C X C] is positive for self-adjoint [C] and positive [X]. *)
  Lemma positive_sandwich (C X : V -> V) (sC : IsSelfAdjoint ip C) (pX : IsPositiveOp X)
    : IsPositiveOp (fun v => C (X (C v))).
  Proof.
    intro v. rewrite (sC _ v). exact (pX (C v)).
  Qed.

  Lemma positive_pointwise (F G : V -> V) (e : forall v, F v = G v) (pG : IsPositiveOp G)
    : IsPositiveOp F.
  Proof.
    intro v. rewrite e. exact (pG v).
  Qed.

  (** Iterates of [A] commute with what commutes with [A]. *)
  Lemma iter_commute (A B : V -> V) (h : forall v, A (B v) = B (A v)) (k : nat) (v : V)
    : nat_iter k A (B v) = B (nat_iter k A v).
  Proof.
    induction k as [| k IH]; [reflexivity |]. cbn. rewrite IH. exact (h _).
  Qed.

  (** * 2. [T − T²] and the square bound *)

  Context (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T)
    (h0 : IsPositiveOp T) (h1 : IsPositiveOp (fun v => v - T v)).

  (** [⟨(T − T²) v, v⟩ = ⟨(I − T) T v, T v⟩ + ⟨T (I − T) v, (I − T) v⟩]. *)
  Lemma positive_sub_square : IsPositiveOp (fun v => T v - T (T v)).
  Proof.
    pose proof (inner_module (ip := ip)).
    intro v. pose proof (h1 (T v)) as a. pose proof (h0 (v - T v)) as b. cbn beta in a, b.
    rewrite (modulehom_minus (R := R) T) in b.
    rewrite ?(inner_plus_l ip), ?(inner_plus_r ip), ?(inner_neg_l ip), ?(inner_neg_r ip)
      in a, b |- *.
    rewrite (sT (T v) (T v)) in a.
    repeat rewrite ?(inner_plus_r ip), ?(inner_neg_r ip) in b.
    rewrite (inner_sym ip (T v) (T (T v))) in a. linarith.
  Qed.

  (** [‖T v‖² ≤ ⟨T v, v⟩]. *)
  Lemma square_le_form (v : V) : nrm (T v) * nrm (T v) ≤ ip (T v) v.
  Proof.
    pose proof (inner_module (ip := ip)).
    pose proof (positive_sub_square v) as p. cbn beta in p.
    rewrite (inner_plus_l ip), (inner_neg_l ip) in p.
    rewrite (inner_norm_square ip), <- (sT (T v) v) in *. linarith.
  Qed.

  (** * 3. Words in [T] and [I − T] *)

  Local Notation Q := (fun w : V => w - T w).

  Lemma selfadjoint_complement : IsSelfAdjoint ip Q.
  Proof.
    intros u w.
    rewrite (inner_plus_l ip), (inner_neg_l ip), (inner_plus_r ip), (inner_neg_r ip), (sT u w).
    reflexivity.
  Qed.

  Lemma commute_complement (v : V) : T (Q v) = Q (T v).
  Proof.
    pose proof (inner_module (ip := ip)). exact (modulehom_minus (R := R) T _ _).
  Qed.

  Local Notation IsPositiveWord k j := (IsPositiveOp (fun v => nat_iter k T (nat_iter j Q v))).

  Lemma positive_word_step_T (k j : nat) (p : IsPositiveWord k j) : IsPositiveWord (S (S k)) j.
  Proof.
    refine (positive_pointwise _ _ (fun v => _) (positive_sandwich T _ sT p)). cbn beta.
    rewrite (iter_commute Q T (fun w => (commute_complement w)^) j v),
      (iter_commute T T (fun _ => idpath) k).
    reflexivity.
  Qed.

  Lemma positive_word_step_Q (k j : nat) (p : IsPositiveWord k j) : IsPositiveWord k (S (S j)).
  Proof.
    refine (positive_pointwise _ _ (fun v => _)
              (positive_sandwich Q _ selfadjoint_complement p)).
    cbn beta.
    rewrite (iter_commute Q Q (fun _ => idpath) j v), !(iter_commute T Q commute_complement k).
    reflexivity.
  Qed.

  Lemma nat_rect_two (P : nat -> Type) (p0 : P 0%nat) (p1 : P 1%nat)
      (st : forall n, P n -> P (S (S n))) (n : nat)
    : P n.
  Proof.
    assert (b : forall m, P m * P (S m)).
    { intro m. induction m as [| m IH]; [exact (p0, p1) | exact (snd IH, st _ (fst IH))]. }
    exact (fst (b n)).
  Qed.

  (** The words [(I − T)ʲ] and [T (I − T)ʲ]. *)
  Lemma positive_word_low (k : nat) (hk : (k = 0%nat) + (k = 1%nat)) (j : nat)
    : IsPositiveWord k j.
  Proof.
    pose proof (inner_module (ip := ip)).
    apply (nat_rect_two (fun j => IsPositiveWord k j)); [ | | exact (positive_word_step_Q k)];
      destruct hk as [p | p]; rewrite p; cbn.
    - exact (fun v => inner_self_nonneg ip v).
    - exact h0.
    - exact h1.
    - exact (positive_pointwise _ _ (fun v => modulehom_minus (R := R) T _ _)
               positive_sub_square).
  Qed.

  (** Every word [Tᵏ (I − T)ʲ] is positive. *)
  Theorem positive_word (k j : nat) : IsPositiveWord k j.
  Proof.
    revert j. apply (nat_rect_two (fun k => forall j, IsPositiveWord k j)).
    - exact (positive_word_low 0%nat (inl idpath)).
    - exact (positive_word_low 1%nat (inr idpath)).
    - intros n p j. exact (positive_word_step_T n j (p j)).
  Qed.

End Positive.

(** * 4. Examples *)

Section Examples.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  (** The identity is positive. *)
  Example ispositiveop_idmap : IsPositiveOp ip idmap := fun v => inner_self_nonneg ip v.

End Examples.
