(** Dimension of subspaces of [Fⁿ]. A matrix with fewer rows than
    columns sends some non-zero vector to zero: eliminate, and the
    echelon form has fewer pivots than columns, so KernelNonzero's
    [pivoted_kernel_nonzero] applies. The Steinitz exchange lemma then
    follows by elimination: if independent [v₁, …, v_k] lie in the span
    of [w₁, …, w_l] with [l < k], their coefficient vectors are the
    columns of an [l × k] matrix, a kernel vector of which combines the
    [vᵢ] to zero. So any two bases of a subspace have the same length,
    and a subspace has at most one dimension. The kernel vector is
    computed; the subspaces are predicates on [Fⁿ], and the dimension
    is a property of one, not computed from it.
    Original over section 11's Elimination and KernelNonzero; the
    statements are Axler, Linear Algebra Done Right, 4th ed. (2024),
    2.22 (p. 35), 2.34 and 2.35 (p. 44) and 3.26 (p. 65), and the
    elimination route is that of Treil, Linear Algebra Done Wrong
    (version of 2017-09-04), chapter 2, Propositions 3.1 and 3.3
    (pp. 48-49), whose proofs are not followed line by line.
    Contents:
    1. Counting pivots
    2. Wide matrices
    3. Independent families and spanning families
    4. Bases and dimension
    5. Over the two-element field
    Layer: LinearAlgebra.
    Dependencies: VectorSpace, LinearMap, Echelon, Elimination,
    KernelNonzero; Combinatorics FiniteTypes; Algebra KernelImage, Module, ModuleHom,
    FreeModule, FreeModuleRec, Matrix, MatrixRing; Hierarchy
    Operations, Notations, Monoid, Group, Ring, Field, DecField, FinNat,
    FinSets; HoTT Basics, Types, Truncations, Spaces.Nat.
    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat Operations Notations
  Monoid Group Ring Field DecField.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Algebra Require Import KernelImage Module ModuleHom FreeModule FreeModuleRec Matrix
  MatrixRing.
From Quince.LinearAlgebra Require Import VectorSpace LinearMap Echelon Elimination
  KernelNonzero.

Local Open Scope hierarchy_scope.

Section Dimension.

  Context `{Funext} {F : Type} `{IsDecField F} `{!DecidablePaths F}.

  (** * 1. Counting pivots

      [IsPivoted U p] does not bound [p] by the number of rows: once
      every row leads, it holds for every larger [p]. *)

  Lemma pivoted_rows {m n : nat} (U : matrix (R := F) m n) (p : nat) `{!IsPivoted U p}
    (h : (m <= p)%nat) : IsPivoted U m.
  Proof.
    constructor.
    - intros i q. exact (pivoted_lead i (lt_lt_leq_trans q h)).
    - intros i q. elim (lt_irrefl _ (lt_lt_leq_trans (is_bounded_fin_to_nat i) q)).
    - exact pivoted_incr.
  Qed.

  (** * 2. Wide matrices *)

  Definition kernel_nonzero_wide {m n : nat} (A : matrix (R := F) m n) (h : (m < n)%nat)
    : kernel_nonzero A.
  Proof.
    destruct (elimination_pivoted A) as [E [[E' e] [p hp]]].
    refine (kernel_nonzero_mult E E' e A _).
    destruct (leq_dichotomy m p) as [q | q].
    - exact (pivoted_kernel_nonzero _ m (IsPivoted0 := pivoted_rows _ p q) h).
    - exact (pivoted_kernel_nonzero _ p (lt_trans q h)).
  Defined. (* data: its value is computed with *)

  (** * 3. Independent families and spanning families *)

  (** Steinitz: an independent family in the span of another is no
      longer than it. *)
  Theorem lin_indep_le_span {n k l : nat} (vs : Fin k -> fvec (R := F) n) (ws : Fin l -> fvec n)
    (hv : lin_indep (R := F) vs) (hs : forall j, span (R := F) ws (vs j)) : (k <= l)%nat.
  Proof.
    pose proof (finite_choice _ (fun _ => tt) hs) as hc. strip_truncations.
    destruct (leq_dichotomy k l) as [q | q]; [exact q |].
    pose (C := fun (i : Fin l) (j : Fin k) => (hc j).1 i).
    destruct (kernel_nonzero_wide C q) as [c [z nc]].
    refine (Empty_rec (nc (hv c _))).
    refine ((fvec_rec_unique k vs (fvec_rec l ws o matrix_apply C) _ c)^ @ _).
    - intro j. refine (ap (fvec_rec l ws) _ @ (hc j).2).
      exact (matrix_apply_columns C _ @ fvec_rec_basis k _ j).
    - exact (ap (fvec_rec l ws) z @ modulehom_zero _).
  Qed.

  (** * 4. Bases and dimension *)

  Definition is_basis {n k : nat} (P : fvec (R := F) n -> Type) (vs : Fin k -> fvec n) : Type
    := lin_indep (R := F) vs * (forall v, P v <-> span (R := F) vs v).

  Definition has_dim {n : nat} (P : fvec (R := F) n -> Type) (d : nat) : Type
    := merely {vs : Fin d -> fvec n & is_basis P vs}.

  Theorem basis_length_unique {n k l : nat} (P : fvec (R := F) n -> Type)
    (vs : Fin k -> fvec n) (ws : Fin l -> fvec n) (bv : is_basis P vs) (bw : is_basis P ws)
    : k = l.
  Proof.
    apply leq_antisym.
    - exact (lin_indep_le_span vs ws (fst bv) (fun j => fst (snd bw _) (snd (snd bv _) (span_in vs j)))).
    - exact (lin_indep_le_span ws vs (fst bw) (fun j => fst (snd bv _) (snd (snd bw _) (span_in ws j)))).
  Qed.

  Corollary has_dim_unique {n : nat} (P : fvec (R := F) n -> Type) (d d' : nat)
    : has_dim P d -> has_dim P d' -> d = d'.
  Proof.
    intros h h'. strip_truncations.
    exact (basis_length_unique P h.1 h'.1 h.2 h'.2).
  Qed.

  Lemma matrix_inverse_apply {n : nat} (E E' : matrix (R := F) n n) (e : matrix_inverse E E')
    (w : fvec n) : matrix_apply E' (matrix_apply E w) = w.
  Proof.
    exact ((matrix_apply_mult _ _ _)^ @ ap (fun X => matrix_apply X w) (snd e)
             @ matrix_apply_identity w).
  Qed.

  (** An invertible matrix carries a basis of [P] to one of [P]'s
      image under it. *)
  Lemma is_basis_invertible {n k : nat} (E E' : matrix (R := F) n n) (e : matrix_inverse E E')
    (P : fvec n -> Type) (vs : Fin k -> fvec n) (b : is_basis P vs)
    : is_basis (fun w => P (matrix_apply E' w)) (fun j => matrix_apply E (vs j)).
  Proof.
    assert (r : forall c, fvec_rec k (fun j => matrix_apply E (vs j)) c
                          = matrix_apply E (fvec_rec k vs c)).
    { intro c. refine (fvec_rec_unique k _ (matrix_apply E o fvec_rec k vs) _ c)^.
      intro j. exact (ap _ (fvec_rec_basis k vs j)). }
    pose proof (matrix_inverse_apply E E' e) as ee.
    pose proof (matrix_inverse_apply E' E (snd e, fst e)) as ee'.
    split.
    - intros c z. apply (fst b c).
      exact ((ee _)^ @ ap (matrix_apply E') ((r c)^ @ z) @ modulehom_zero (matrix_apply E')).
    - intro w. refine (iff_compose (snd b _) _). unfold span, image. split; intro s;
        strip_truncations; destruct s as [c s]; refine (tr (c; _)).
      + exact (r c @ ap (matrix_apply E) s @ ee' w).
      + exact ((ee _)^ @ ap (matrix_apply E') ((r c)^ @ s)).
  Qed.

  Lemma has_dim_invertible {n : nat} (E E' : matrix (R := F) n n) (e : matrix_inverse E E')
    (P : fvec n -> Type) (d : nat) (h : has_dim P d)
    : has_dim (fun w => P (matrix_apply E' w)) d.
  Proof.
    strip_truncations. exact (tr (_; is_basis_invertible E E' e P h.1 h.2)).
  Qed.

  Lemma is_basis_fbasis (n : nat) : is_basis (fun _ : fvec (R := F) n => Unit) (fbasis n).
  Proof.
    exact (lin_indep_fbasis n, fun v => (fun _ => span_fbasis n v, fun _ => tt)).
  Qed.

  Lemma has_dim_full (n : nat) : has_dim (fun _ : fvec (R := F) n => Unit) n.
  Proof. exact (tr (fbasis n; is_basis_fbasis n)). Qed.

  (** A basis of [P] is one of any [Q] with the same vectors. *)
  Lemma is_basis_iff {n k : nat} (P Q : fvec (R := F) n -> Type) (h : forall v, P v <-> Q v)
    (vs : Fin k -> fvec n) (b : is_basis P vs) : is_basis Q vs.
  Proof. exact (fst b, fun v => iff_compose (iff_inverse (h v)) (snd b v)). Qed.

  (** The zero subspace has the empty basis. *)
  Lemma is_basis_zero {n : nat} (P : fvec (R := F) n -> Type) (h : forall v, P v <-> v = 0)
    (vs : Fin 0 -> fvec n) : is_basis P vs.
  Proof.
    refine (lin_indep_empty _, fun v => iff_compose (h v) (fun p => tr (0; p^), _)).
    intro s. strip_truncations. exact s.2^.
  Qed.

  Example has_dim_zero (n : nat) : has_dim (fun v : fvec (R := F) n => v = 0) 0
    := tr (Empty_rec; is_basis_zero _ (fun v => (idmap, idmap)) _).

End Dimension.

(** * 5. Over the two-element field

    The row [(1, 1)] has the kernel vector [(1, 1)]. *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool inv_bool
    isdecfield_bool.

  Example kernel_nonzero_wide_bool `{Funext}
    : let k := kernel_nonzero_wide (F := Bool) (fun (_ : Fin 1) (_ : Fin 2) => true) (leq_refl 2) in
      (k.1 (inl (inr tt)), k.1 (inr tt)) = (true, true)
    := idpath.

End Bool.
