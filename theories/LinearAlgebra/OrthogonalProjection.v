(** Orthogonal projection onto the span of finitely many vectors, over
    an ordered field with decidable paths. Gram-Schmidt does not change
    the span: each vector it produces lies in the span of the family,
    and each vector of the family lies in the span of what it produces.
    A vector orthogonal to every member of a family is orthogonal to
    its span. So the projection of [x] onto the Gram-Schmidt family of
    [vs] lies in the span of [vs], and its residual is orthogonal to
    every [vs j]. These two properties determine it: a second point of
    the span with residual orthogonal to [vs] differs from it by a
    vector of the span orthogonal to itself, hence zero. In particular
    the projection fixes the span. The span is also the set of vectors
    orthogonal to every vector orthogonal to the family
    ([perp_of_span], [span_of_perp]): the residual of such a vector is
    orthogonal to itself.

    The span lemmas and the projection's membership of the span hold
    over any field with decidable paths; the rest needs the order.

    Original over section 11's VectorSpace, DotProduct, EuclideanNorm
    and GramSchmidt, with Mathlib's [orthogonalProjection],
    [orthogonalProjection_mem_subspace_eq_self],
    [eq_orthogonalProjection_of_mem_of_inner_eq_zero] and
    [span_gramSchmidt] as the statement list only.

    Contents:
    1. Gram-Schmidt keeps the span
    2. Orthogonality to a span
    3. The orthogonal projection
    4. Over the two-element field

    Layer: LinearAlgebra.
    Dependencies: VectorSpace, DotProduct, EuclideanNorm, GramSchmidt;
    Algebra Subgroup, Module, Submodule, FreeModule, FreeModuleRec,
    CRingTactic; Combinatorics ListSum; Hierarchy Operations, Notations,
    Monoid, Ring, Field, OrderedRing, FinSets; HoTT Basics, Types,
    Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring
  Field OrderedRing.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Subgroup Module Submodule FreeModule FreeModuleRec
  CRingTactic.
From Quince.LinearAlgebra Require Import VectorSpace DotProduct EuclideanNorm GramSchmidt.

Local Open Scope hierarchy_scope.

Section Spans.

  Context `{Funext} {F : Type} `{IsDecField F} `{!DecidablePaths F}.

  (** * 1. Gram-Schmidt keeps the span *)

  Lemma span_mono {n k l : nat} (vs : Fin k -> fvec (R := F) n) (ws : Fin l -> fvec n)
    (h : forall j, span vs (ws j)) (m : fvec n) : span ws m -> span vs m.
  Proof. exact (span_least (span vs) ws h m). Qed.

  Lemma span_proj_family {n k : nat} (ws : Fin k -> fvec (R := F) n) (x : fvec n)
    : span ws (proj_family ws x).
  Proof. exact (tr (fun j => proj_coef (ws j) x; idpath)). Qed.

  Theorem gram_schmidt_span {n : nat} (k : nat) (vs : Fin k -> fvec (R := F) n) (j : Fin k)
    : span vs (gram_schmidt k vs j).
  Proof.
    induction k as [| k IH]; [destruct j |].
    pose proof (fun m => span_mono vs (fun i => vs (inl i)) (fun i => span_in vs (inl i)) m) as s.
    destruct j as [j | []].
    - exact (s _ (IH _ j)).
    - refine (subgroup_op_inv (op := plus) (span vs) _ _ (span_in vs (inr tt)) _).
      exact (s _ (span_mono _ _ (IH _) _ (span_proj_family _ _))).
  Qed.

  Theorem span_gram_schmidt {n : nat} (k : nat) (vs : Fin k -> fvec (R := F) n) (j : Fin k)
    : span (gram_schmidt k vs) (vs j).
  Proof.
    induction k as [| k IH]; [destruct j |].
    set (ws := gram_schmidt k (fun i => vs (inl i))).
    pose proof (fun m => span_mono (gram_schmidt (S k) vs) ws
                           (fun i => span_in (gram_schmidt (S k) vs) (inl i)) m) as s.
    destruct j as [j | []].
    - exact (s _ (IH _ j)).
    - set (x := vs (inr tt)). set (gs := gram_schmidt (S k) vs).
      pose proof (subgroup_op (op := plus) (span gs) _ _ (span_in gs (inr tt))
                    (s _ (span_proj_family ws x))) as t.
      refine (transport (span gs) (path_forall _ _ (fun i => _)) t).
      change ((x i - proj_family ws x i) + proj_family ws x i = x i). cring_paths.
  Qed.

  (** * 2. Orthogonality to a span *)

  Lemma dot_span_zero {n k : nat} (ws : Fin k -> fvec (R := F) n) (z : fvec n)
    (h : forall j, dot z (ws j) = 0) (m : fvec n) (s : span ws m) : dot z m = 0.
  Proof.
    strip_truncations. destruct s as [c p]. destruct p.
    refine (dot_comm _ _ @ dot_fvec_rec_l k ws c z @ _).
    exact (sum_fin_vanish k _ (fun j => ap (mult (c j)) (dot_comm _ _ @ h j) @ ring_mult_0_r _)).
  Qed.

  (** A vector of the span is orthogonal to every vector orthogonal to
      the family. *)
  Lemma perp_of_span {n k : nat} (vs : Fin k -> fvec (R := F) n) (x : fvec n) (sx : span vs x)
    (z : fvec n) (hz : forall j, dot (vs j) z = 0)
    : dot x z = 0.
  Proof. exact (dot_comm _ _ @ dot_span_zero vs z (fun j => dot_comm _ _ @ hz j) x sx). Qed.

  (** * 3. The orthogonal projection *)

  Definition orth_proj {n k : nat} (vs : Fin k -> fvec (R := F) n) (x : fvec n) : fvec n
    := proj_family (gram_schmidt k vs) x.

  Theorem orth_proj_span {n k : nat} (vs : Fin k -> fvec (R := F) n) (x : fvec n)
    : span vs (orth_proj vs x).
  Proof. exact (span_mono _ _ (gram_schmidt_span k vs) _ (span_proj_family _ x)). Qed.

End Spans.

Section Projection.

  Context `{Funext} {F : Type} `{IsOrderedField F} `{!DecidablePaths F}.

  Theorem orth_proj_residual {n k : nat} (vs : Fin k -> fvec (R := F) n) (x : fvec n) (j : Fin k)
    : dot (x - orth_proj vs x) (vs j) = 0.
  Proof.
    exact (dot_span_zero _ _ (dot_residual _ (gram_schmidt_orthogonal k vs) x) _
             (span_gram_schmidt k vs j)).
  Qed.

  Theorem orth_proj_unique {n k : nat} (vs : Fin k -> fvec (R := F) n) (x p : fvec n)
    (sp : span vs p) (hp : forall j, dot (x - p) (vs j) = 0) : p = orth_proj vs x.
  Proof.
    set (q := orth_proj vs x).
    pose proof (subgroup_op_inv (op := plus) (span vs) p q sp (orth_proj_span vs x)) as sd.
    assert (e : dot (p - q) (p - q) = 0).
    { refine (ap (fun w => dot w (p - q)) (path_forall _ (fun i => (x - q) i - (x - p) i)
                                              (fun i => _)) @ _).
      - change (p i - q i = (x i - q i) - (x i - p i)). cring_paths.
      - refine (dot_plus_l _ _ _ @ _). rewrite (dot_neg_l (x - p)).
        rewrite (dot_span_zero vs _ (orth_proj_residual vs x) _ sd).
        rewrite (dot_span_zero vs _ hp _ sd).
        exact (group_inv_r (op := plus) 0). }
    pose proof (dot_self_zero _ e) as d.
    apply path_forall; intro i.
    refine (_ @ ap (fun w => w + q i) (ap (fun v => v i) d) @ monoid_unit_l (op := plus) _).
    change (p i = (p i - q i) + q i). cring_paths.
  Qed.

  Corollary orth_proj_fix {n k : nat} (vs : Fin k -> fvec (R := F) n) (x : fvec n)
    (sx : span vs x) : orth_proj vs x = x.
  Proof.
    symmetry. apply (orth_proj_unique vs x x sx). intro j.
    assert (z : x - x = (0 : fvec n)).
    { apply path_forall; intro i. change (x i - x i = zero). cring_paths. }
    rewrite z. exact (dot_zero_l (vs j)).
  Qed.

  (** A vector of the span orthogonal to the family is zero. *)
  Lemma span_orth_zero {n k : nat} (vs : Fin k -> fvec (R := F) n) (x : fvec n)
    (sx : span vs x) (hx : forall j, dot (vs j) x = 0)
    : x = 0.
  Proof. exact (dot_self_zero x (perp_of_span vs x sx x hx)). Qed.

  (** A vector orthogonal to every vector orthogonal to the family lies
      in its span: its residual is orthogonal to itself. *)
  Theorem span_of_perp {n k : nat} (vs : Fin k -> fvec (R := F) n) (x : fvec n)
    (h : forall z, (forall j, dot (vs j) z = 0) -> dot x z = 0)
    : span vs x.
  Proof.
    set (r := x - orth_proj vs x).
    assert (hr : forall j, dot (vs j) r = 0)
      by (intro j; exact (dot_comm _ _ @ orth_proj_residual vs x j)).
    assert (e : dot r r = 0).
    { refine (dot_plus_l _ _ _ @ _). rewrite (dot_neg_l (orth_proj vs x)), (h r hr),
        (perp_of_span vs _ (orth_proj_span vs x) r hr).
      exact (group_inv_r (op := plus) 0). }
    pose proof (dot_self_zero r e) as z.
    refine (transport (span vs) (path_forall _ _ (fun i => _)) (orth_proj_span vs x)).
    refine ((monoid_unit_l (op := plus) _)^ @ ap (fun w => w + orth_proj vs x i)
              (ap (fun f => f i) z)^ @ _).
    change ((x i - orth_proj vs x i) + orth_proj vs x i = x i). cring_paths.
  Qed.

End Projection.

(** * 4. Over the two-element field

    The definition computes: the projection of [e₁ + e₂] onto the span
    of [e₁] is [e₁]. *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool inv_bool
    isdecfield_bool.

  Example orth_proj_bool
    : (orth_proj (fun _ : Fin 1 => fbasis 2 (inl (inr tt))) (fun _ => true) (inl (inr tt)),
       orth_proj (fun _ : Fin 1 => fbasis 2 (inl (inr tt))) (fun _ => true) (inr tt))
      = (true, false)
    := idpath.

End Bool.
