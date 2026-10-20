(** Projection onto an orthogonal family, and the Gram-Schmidt process.
    Over a field with decidable paths, the coefficient of [x] along [w]
    is [dot x w / dot w w], or [0] when [dot w w = 0]; the projection of
    [x] onto a family [ws] is [Σ coef (ws j) x · ws j]. Gram-Schmidt
    replaces each vector of a family, in order, by its residual after
    projection onto the vectors already produced. Over an ordered field
    [dot w w = 0] only at [w = 0], so the coefficient times [dot w w] is
    always [dot x w]; then for an orthogonal family the projection has
    the same dot product as [x] with each member, the residual
    [x - proj ws x] is orthogonal to the family, and Gram-Schmidt
    produces an orthogonal family. The definitions compute.

    Original over section 11's DotProduct and EuclideanNorm, with
    Mathlib's [InnerProductSpace.gramSchmidt],
    [gramSchmidt_orthogonal] and [orthogonalProjection_inner_eq_zero]
    as the statement list only.

    Contents:
    1. Projection onto a family
    2. Gram-Schmidt
    3. Over an ordered field
    4. Over the two-element field

    Layer: LinearAlgebra.
    Dependencies: DotProduct, EuclideanNorm; Algebra Module,
    FreeModule; Combinatorics ListSum, FiniteSum; Hierarchy Operations, Notations,
    Monoid, Ring, Field, OrderedRing; HoTT Basics, Types, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field OrderedRing.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.

Local Open Scope hierarchy_scope.

Section Definitions.

  Context {F : Type} `{IsDecField F} `{!DecidablePaths F}.

  (** * 1. Projection onto a family *)

  Definition proj_coef {n : nat} (w x : fvec (R := F) n) : F
    := match dec_paths (dot w w) 0 with inl _ => 0 | inr _ => dot x w / dot w w end.

  Definition proj_family {n k : nat} (ws : Fin k -> fvec (R := F) n) (x : fvec n) : fvec n
    := sum_fin k (fun j => scalar (proj_coef (ws j) x) (ws j)).

  (** * 2. Gram-Schmidt *)

  Fixpoint gram_schmidt {n : nat} (k : nat) : (Fin k -> fvec (R := F) n) -> Fin k -> fvec n
    := match k with
       | O => fun vs => vs
       | S k => fun vs =>
           let ws := gram_schmidt k (fun j => vs (inl j)) in
           fun j => match j with
                    | inl j => ws j
                    | inr _ => vs (inr tt) - proj_family ws (vs (inr tt))
                    end
       end.

  Example gram_schmidt_first {n : nat} (vs : Fin 1 -> fvec (R := F) n)
    : gram_schmidt 1 vs (inr tt) = vs (inr tt) - proj_family (fun j : Fin 0 => vs (inl j)) (vs (inr tt))
    := idpath.

End Definitions.

(** * 3. Over an ordered field *)

Section Orthogonal.

  Context `{Funext} {F : Type} `{IsOrderedField F} `{!DecidablePaths F}.

  Definition orthogonal_family {n k : nat} (ws : Fin k -> fvec (R := F) n) : Type
    := forall i j, i <> j -> dot (ws i) (ws j) = 0.

  Lemma proj_coef_dot {n : nat} (w x : fvec (R := F) n) : proj_coef w x * dot w w = dot x w.
  Proof.
    unfold proj_coef. destruct (dec_paths (dot w w) 0) as [e | ne].
    - rewrite (dot_self_zero w e), (dot_zero_r x). exact (ring_mult_0_l _).
    - refine ((sg_assoc (op := mult) _ _ _)^ @ _).
      refine (ap (mult (dot x w)) (cring_mult_comm _ _ @ decfield_mult_inv _ ne) @ _).
      exact (monoid_unit_r (op := mult) _).
  Qed.

  Theorem dot_proj_family {n k : nat} (ws : Fin k -> fvec (R := F) n) (hw : orthogonal_family ws)
    (x : fvec n) (i : Fin k) : dot (proj_family ws x) (ws i) = dot x (ws i).
  Proof.
    unfold proj_family. refine (dot_sum_fin_l k _ (ws i) @ _).
    refine (sum_fin_single k _ i (fun j q => dot_scalar_l _ _ _ @ ap (mult _) (hw j i q)
                                               @ ring_mult_0_r _) @ _).
    exact (dot_scalar_l _ _ _ @ proj_coef_dot (ws i) x).
  Qed.

  Corollary dot_residual {n k : nat} (ws : Fin k -> fvec (R := F) n) (hw : orthogonal_family ws)
    (x : fvec n) (i : Fin k) : dot (x - proj_family ws x) (ws i) = 0.
  Proof.
    refine (dot_plus_l _ _ _ @ _).
    rewrite (dot_neg_l (proj_family ws x)), (dot_proj_family ws hw x i).
    exact (group_inv_r (op := plus) _).
  Qed.

  Theorem gram_schmidt_orthogonal {n : nat} (k : nat) (vs : Fin k -> fvec (R := F) n)
    : orthogonal_family (gram_schmidt k vs).
  Proof.
    induction k as [| k IH]; [intros [] |].
    pose proof (IH (fun j => vs (inl j))) as hw.
    intros [i | []] [j | []] q.
    - exact (hw i j (fun p => q (ap inl p))).
    - exact (dot_comm _ _ @ dot_residual _ hw _ i).
    - exact (dot_residual _ hw _ j).
    - elim (q idpath).
  Qed.

End Orthogonal.

(** * 4. Over the two-element field

    From [e₁] and [e₁ + e₂], Gram-Schmidt keeps [e₁] and replaces the
    second vector by its residual [e₂]. *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool inv_bool
    isdecfield_bool.

  Definition gram_schmidt_bool_family : Fin 2 -> fvec (R := Bool) 2
    := fun j => match j with inl _ => fbasis 2 (inl (inr tt)) | inr _ => fun _ => true end.

  Example proj_coef_bool
    : proj_coef (fbasis 2 (inl (inr tt))) (fun _ => true) = true := idpath.

  Example gram_schmidt_bool
    : (gram_schmidt 2 gram_schmidt_bool_family (inr tt) (inl (inr tt)),
       gram_schmidt 2 gram_schmidt_bool_family (inr tt) (inr tt)) = (false, true)
    := idpath.

End Bool.
