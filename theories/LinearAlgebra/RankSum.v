(** The rank of a sum. If [B = Σᵢ Mᵢ] entrywise, every [B x] is
    [Σᵢ Mᵢ x], a sum of vectors in the images of the [Mᵢ], so the image
    of [B] lies in the span of the bases of those images put end to end
    ([fam_concat]), and Steinitz ([lin_indep_le_span]) bounds
    [rank B] by [Σᵢ rank Mᵢ] ([rank_sum_le]).

    A rank count makes a matrix idempotent: if [C + A = I] and
    [rank C + rank A ≤ n], then [A A = A] ([idempotent_of_rank]). The
    kernel of [A] lies in the image of [C], since [A x = 0] gives
    [C x = x]; rank–nullity makes their dimensions [n - rank A ≥ rank C],
    so they are equal, and a subspace of a subspace of the same dimension
    is all of it ([has_dim_sub_eq]). So [A C x = 0] for every [x], and
    [A x = A (C x + A x) = A A x].

    Original over section 11's Dimension, RankNullity and Annihilator.
    The second result is the step of the partial converse of Cochran's
    theorem in Gentle, *Theory of Statistics* (the author's PDF
    ©2000–2025), the remark after Theorem 5.12, p. 432, which Gentle
    states without proof (citing his Matrix Algebra, pp. 283–285, not
    read); the proof here is this file's.

    Contents:
    1. Families put end to end
    2. The rank of a sum
    3. Idempotent by rank

    Layer: LinearAlgebra.
    Dependencies: VectorSpace, LinearMap, Dimension, PivotedBases,
    RankNullity, Annihilator, Dual; Algebra KernelImage, Module,
    ModuleHom, Submodule, FreeModule, FreeModuleRec, Matrix, MatrixRing;
    Combinatorics ListSum, FiniteSum, FiniteSumRing; Hierarchy FinSets,
    FinSnoc, Operations, Notations, Monoid, Group, Ring, Field, DecField;
    HoTT Basics, Types, Truncations, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc Operations Notations Monoid Group Ring Field
  DecField.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import KernelImage Module ModuleHom Submodule FreeModule FreeModuleRec
  Matrix MatrixRing.
From Quince.LinearAlgebra Require Import VectorSpace LinearMap Dimension PivotedBases RankNullity
  Annihilator Dual.

Local Open Scope hierarchy_scope.

#[local] Instance plus_nat_rank_sum : Plus nat := nat_add.
#[local] Instance zero_nat_rank_sum : Zero nat := O.

(** * 1. Families put end to end *)

(** [us] then [ws]; the last index of [Fin (S a + b)] is [us]'s last. *)
Fixpoint fam_append {X : Type} (a : nat) {b : nat}
  : (Fin a -> X) -> (Fin b -> X) -> Fin (nat_add a b) -> X
  := match a with
     | O => fun _ ws => ws
     | S a => fun us ws => fin_snoc (fam_append a (fun i => us (inl i)) ws) (us (inr tt))
     end.

Example fam_append_at
  : fam_append 1 (fun _ => 0%nat) (fun _ : Fin 1 => 1%nat) (inl (inr tt)) = 1%nat
  := idpath.

Lemma fam_append_l {X : Type} (a : nat) {b : nat} (us : Fin a -> X) (ws : Fin b -> X) (i : Fin a)
  : {j : Fin (nat_add a b) & fam_append a us ws j = us i}.
Proof.
  induction a as [| a IH].
  - destruct i.
  - destruct i as [i | []].
    + destruct (IH (fun i => us (inl i)) i) as [j e]. exact (inl j; e).
    + exact (inr tt; idpath).
Qed.

Lemma fam_append_r {X : Type} (a : nat) {b : nat} (us : Fin a -> X) (ws : Fin b -> X) (i : Fin b)
  : {j : Fin (nat_add a b) & fam_append a us ws j = ws i}.
Proof.
  induction a as [| a IH].
  - exact (i; idpath).
  - destruct (IH (fun i => us (inl i))) as [j e]. exact (inl j; e).
Qed.

(** The families [bs i] of lengths [r i], put end to end. *)
Fixpoint fam_concat {X : Type} (k : nat)
  : forall (r : Fin k -> nat), (forall i, Fin (r i) -> X) -> Fin (sum_fin k r) -> X
  := match k with
     | O => fun _ _ => Empty_rec
     | S k => fun r bs => fam_append (sum_fin k (fun i => r (inl i)))
                            (fam_concat k (fun i => r (inl i)) (fun i => bs (inl i))) (bs (inr tt))
     end.

Example fam_concat_at
  : fam_concat 2 (fun _ => 1%nat) (fun i _ => match i with inl _ => 3%nat | inr _ => 4%nat end)
      (inl (inr tt)) = 4%nat
  := idpath.

Lemma fam_concat_in {X : Type} (k : nat) (r : Fin k -> nat) (bs : forall i, Fin (r i) -> X)
  (i : Fin k) (l : Fin (r i)) : {j : Fin (sum_fin k r) & fam_concat k r bs j = bs i l}.
Proof.
  induction k as [| k IH].
  - destruct i.
  - destruct i as [i | []].
    + destruct (IH (fun i => r (inl i)) (fun i => bs (inl i)) i l) as [j e].
      destruct (fam_append_l _ (fam_concat k (fun i => r (inl i)) (fun i => bs (inl i)))
                  (bs (inr tt)) j) as [j' e'].
      exact (j'; e' @ e).
    + exact (fam_append_r _ _ (bs (inr tt)) l).
Qed.

Section RankSum.

  Context `{Funext} {F : Type} `{IsDecField F} `{!DecidablePaths F}.

  Lemma span_concat {n k : nat} (r : Fin k -> nat) (bs : forall i, Fin (r i) -> fvec (R := F) n)
    (i : Fin k) (v : fvec n) (s : span (R := F) (bs i) v) : span (R := F) (fam_concat k r bs) v.
  Proof.
    refine (span_least _ (bs i) _ v s). intro l.
    destruct (fam_concat_in k r bs i l) as [j e]. exact (transport _ e (span_in _ j)).
  Qed.

  (** * 2. The rank of a sum *)

  Lemma sum_fin_at {m k : nat} (f : Fin k -> fvec (R := F) m) (u : Fin m)
    : sum_fin k f u = sum_fin k (fun i => f i u).
  Proof.
    induction k as [| k IH]; [reflexivity |]. exact (ap (fun t => t + f (inr tt) u) (IH _)).
  Qed.

  Lemma matrix_apply_sum {m n k : nat} (B : matrix (R := F) m n) (M : Fin k -> matrix m n)
    (h : forall u v, sum_fin k (fun i => M i u v) = B u v) (x : fvec n)
    : matrix_apply B x = sum_fin k (fun i => matrix_apply (M i) x).
  Proof.
    apply path_forall; intro u. refine (_ @ (sum_fin_at _ u)^). unfold matrix_apply.
    refine (sum_fin_ext n _ _ (fun l => ap (fun t => t * x l) (h u l)^ @ sum_fin_mult_r _ _ _)
            @ _).
    exact (sum_fin_swap n k _).
  Qed.

  Theorem rank_sum_le {m n k : nat} (B : matrix (R := F) m n) (M : Fin k -> matrix m n)
    (h : forall u v, sum_fin k (fun i => M i u v) = B u v)
    : (matrix_rank B <= sum_fin k (fun i => matrix_rank (M i)))%nat.
  Proof.
    pose (bs := fun i => mb_image _ (bases (M i))).
    refine (lin_indep_le_span (mb_image _ (bases B)) (fam_concat k _ bs)
              (fst (mb_image_basis _ (bases B))) _).
    intro j.
    pose proof (snd (snd (mb_image_basis _ (bases B)) _) (span_in _ j)) as s.
    strip_truncations. destruct s as [x e]. destruct e.
    rewrite (matrix_apply_sum B M h x).
    apply submodule_sum_fin.
    - exact _.
    - intro i.
      exact (span_concat _ bs i _ (fst (snd (mb_image_basis _ (bases (M i))) _) (tr (x; idpath)))).
  Qed.

  (** * 3. Idempotent by rank *)

  Theorem idempotent_of_rank {n : nat} (A C : matrix (R := F) n n)
    (hAC : forall u v, C u v + A u v = identity_matrix n u v)
    (hr : (matrix_rank C + matrix_rank A <= n)%nat)
    : matrix_mult A A = A.
  Proof.
    assert (hx : forall x, matrix_apply C x + matrix_apply A x = x).
    { intro x. refine (_ @ matrix_apply_identity x). apply path_forall; intro u.
      unfold matrix_apply.
      exact ((sum_fin_plus n _ _)^
             @ sum_fin_ext n _ _ (fun l => (ring_distr_r _ _ _)^ @ ap (fun t => t * x l) (hAC u l))). }
    assert (sub : forall v, kernel (eB := 0) (matrix_apply A) v -> image (matrix_apply C) v).
    { intros v kv. refine (tr (v; _)).
      exact ((monoid_unit_r (op := plus) _)^ @ ap (plus _) kv^ @ hx v). }
    assert (hle : (matrix_nullity A <= matrix_rank C)%nat).
    { exact (lin_indep_le_span (mb_kernel _ (bases A)) (mb_image _ (bases C))
               (fst (mb_kernel_basis _ (bases A)))
               (fun j => fst (snd (mb_image_basis _ (bases C)) _)
                           (sub _ (snd (snd (mb_kernel_basis _ (bases A)) _) (span_in _ j))))). }
    assert (e : matrix_rank C = matrix_nullity A).
    { apply leq_antisym; [| exact hle].
      apply (leq_reflects_add_r (matrix_rank A)). rewrite (nullity_plus_rank A). exact hr. }
    pose proof (has_dim_sub_eq _ _ (matrix_nullity A) sub (has_dim_kernel A)
                  (transport _ e (has_dim_image C))) as back.
    assert (hA : forall x, matrix_apply A (matrix_apply A x) = matrix_apply A x).
    { intro x. pose proof (back _ (tr (x; idpath))) as z.
      refine ((monoid_unit_l (op := plus) _)^ @ ap (fun t => t + _) z^ @ _).
      exact ((matrix_apply_plus A _ _)^ @ ap (matrix_apply A) (hx x)). }
    apply path_forall; intro u. apply path_forall; intro v.
    refine ((ap10 (matrix_apply_fbasis (matrix_mult A A) v) u)^ @ _
            @ ap10 (matrix_apply_fbasis A v) u).
    exact (ap10 (matrix_apply_mult A A _ @ hA _) u).
  Qed.

End RankSum.
