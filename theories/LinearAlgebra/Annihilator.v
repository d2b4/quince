(** Annihilators and the row rank, over a decidable field with
    decidable paths. Through Dual's [equiv_dual] a functional on [Fⁿ]
    is a vector [a], so the annihilator of [P] is the set of [a] with
    [a · v = 0] for every [v] in [P], a subspace. The annihilator of
    the image of [A] is the kernel of [Aᵀ], by [⟨Aᵀ w, v⟩ = ⟨w, A v⟩].
    Row rank equals column rank: write each column of [A] in a basis
    of its image, of length [rank A]; then every [Aᵀ w] lies in the
    span of the [rank A] rows of the coefficient matrix, so Steinitz
    gives [rank Aᵀ ≤ rank A], and [Aᵀᵀ = A] the other way. A subspace
    with a basis of [d] vectors has an annihilator of dimension
    [n - d]: it is the kernel of the [d × n] matrix with those rows,
    of rank [d] by the row rank. The annihilator of the kernel of [A]
    is the image of [Aᵀ]: one lies in the other, both have dimension
    [rank A], and a subspace of a subspace of the same dimension is
    all of it.

    Original over section 11's Dimension, RankNullity and Dual, by the
    route of docs/hints/11-linear-algebra.md (dual spaces, steps 5-8)
    except for the row rank, which goes by Steinitz in place of the
    hint's echelon rows; the statements are Axler, Linear Algebra Done
    Right, 4th ed. (2024), 3.121 (p. 109), 3.125 (p. 110), 3.128
    (p. 111), 3.130 (p. 112) and 3.133 (p. 114), whose proofs, which
    go through the dual space, are not followed.

    Contents:
    1. Annihilators
    2. Row rank
    3. A subspace of a subspace of the same dimension
    4. The dimension of an annihilator
    5. Over the two-element field

    Layer: LinearAlgebra.
    Dependencies: VectorSpace, LinearMap, Solutions, LinearSystem,
    DotProduct, Dimension, FinSnoc, PivotedBases, RankNullity, Dual; Algebra
    KernelImage, Module, ModuleHom, Submodule, FreeModule,
    FreeModuleRec, Matrix, MatrixRing, MatrixTranspose, CRingTactic;
    Combinatorics ListSum, FiniteSum, FiniteSumRing, FiniteTypes;
    Hierarchy Operations, Notations, Monoid, Group, Ring, Field,
    DecField, FinNat, FinSets, FinSnoc; HoTT Basics, Types, Truncations,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc FinNat Operations Notations Monoid Group Ring Field
  DecField.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing FiniteTypes.
From Quince.Algebra Require Import KernelImage Module ModuleHom Submodule FreeModule FreeModuleRec
  Matrix MatrixRing MatrixTranspose CRingTactic.
From Quince.LinearAlgebra Require Import VectorSpace LinearMap Solutions LinearSystem DotProduct
  Dimension FinSnoc PivotedBases RankNullity Dual.

Local Open Scope hierarchy_scope.

Section Annihilator.

  Context `{Funext} {F : Type} `{IsDecField F} `{!DecidablePaths F}.

  (** * 1. Annihilators *)

  (** Axler's [U⁰] (3.121), read through [equiv_dual]. *)
  Definition annihilator {n : nat} (P : fvec (R := F) n -> Type) (a : fvec n) : Type
    := forall v, P v -> dot a v = 0.

  Example annihilator_at {n : nat} (P : fvec (R := F) n -> Type) (a : fvec n)
    : annihilator P a = (forall v, P v -> dot a v = 0) := idpath.

  Global Instance issubmodule_annihilator {n : nat} (P : fvec (R := F) n -> Type)
    : IsSubmodule (R := F) (annihilator P).
  Proof.
    refine (issubmodule_criterion _ (fun v _ => dot_zero_l v) _ _).
    - intros a a' h h' v p.
      exact (dot_plus_l a a' v @ ap011 plus (h v p) (h' v p) @ monoid_unit_l (op := plus) 0).
    - intros r a h v p. exact (dot_scalar_l r a v @ ap (mult r) (h v p) @ ring_mult_0_r r).
  Qed.

  (** Axler 3.128: [null A′ = (range A)⁰]. *)
  Theorem annihilator_image {m n : nat} (A : matrix (R := F) m n) (w : fvec m)
    : annihilator (image (matrix_apply A)) w
      <-> kernel (eB := 0) (matrix_apply (matrix_transpose A)) w.
  Proof.
    split.
    - intro h. apply path_forall; intro j.
      exact ((dot_fbasis_r _ j)^ @ dot_transpose_apply A w _ @ h _ (tr (_; idpath))).
    - intros k y s. strip_truncations. destruct s as [v s]. destruct s.
      exact ((dot_transpose_apply A w v)^ @ ap (fun u => dot u v) k @ dot_zero_l v).
  Qed.

  (** * 2. Row rank *)

  Lemma rank_transpose_le {m n : nat} (A : matrix (R := F) m n)
    : (matrix_rank (matrix_transpose A) <= matrix_rank A)%nat.
  Proof.
    pose (xs := mb_image _ (bases A)).
    assert (hs : forall j, span (R := F) xs (matrix_col A j)).
    { intro j. apply (fst (snd (mb_image_basis _ (bases A)) _)).
      exact (tr (fbasis n j; matrix_apply_fbasis A j)). }
    pose proof (finite_choice _ (fun _ => tt) hs) as hc. strip_truncations.
    pose (bt := bases (matrix_transpose A)).
    refine (lin_indep_le_span (mb_image _ bt) (fun i j => (hc j).1 i)
              (fst (mb_image_basis _ bt)) (fun k => _)).
    pose proof (snd (snd (mb_image_basis _ bt) _) (span_in _ k)) as t.
    strip_truncations. destruct t as [w t]. destruct t.
    refine (tr ((fun i => dot (xs i) w); _)). apply path_forall; intro j.
    refine (ap10 (matrix_apply_columns (fun j i => (hc j).1 i) _)^ j @ _).
    exact ((dot_fvec_rec_l _ xs _ w)^ @ ap (fun u => dot u w) (hc j).2).
  Qed.

  (** * 3. A subspace of a subspace of the same dimension *)

  (** A vector outside the span extends an independent family. *)
  Lemma lin_indep_snoc {n d : nat} (vs : Fin d -> fvec (R := F) n) (v : fvec n)
    (b : lin_indep (R := F) vs) (nv : ~ span (R := F) vs v) : lin_indep (R := F) (fin_snoc vs v).
  Proof.
    intros c z. rewrite fvec_rec_snoc in z.
    destruct (dec_paths (c (inr tt)) 0) as [t0 | nt].
    - assert (e : (fun j => c (inl j)) = 0).
      { apply b. refine (_ @ z). apply path_forall; intro i.
        change (fvec_rec d vs (fun j => c (inl j)) i
                = fvec_rec d vs (fun j => c (inl j)) i + c (inr tt) * v i).
        rewrite t0, ring_mult_0_l. exact (monoid_unit_r (op := plus) _)^. }
      refine ((fin_snoc_eta c)^ @ _). apply path_forall; intros [j | []].
      + exact (ap10 e j).
      + exact t0.
    - refine (Empty_rec (nv (tr (fun j => - (/ c (inr tt)) * c (inl j); _)))).
      apply path_forall; intro i.
      refine (ap10 (modulehom_scalar (fvec_rec d vs) (- (/ c (inr tt))) (fun j => c (inl j))) i
                @ _).
      pose proof (ap10 z i) as zi.
      change (fvec_rec d vs (fun j => c (inl j)) i + c (inr tt) * v i = 0) in zi.
      change (- (/ c (inr tt)) * fvec_rec d vs (fun j => c (inl j)) i = v i).
      generalize dependent (fvec_rec d vs (fun j => c (inl j)) i). intros x zi.
      transitivity (- (/ c (inr tt)) * x + / c (inr tt) * (x + c (inr tt) * v i)).
      { rewrite zi, ring_mult_0_r. exact (monoid_unit_r (op := plus) _)^. }
      transitivity ((/ c (inr tt) * c (inr tt)) * v i).
      { cring_paths. }
      rewrite (decfield_inv_l _ nt). exact (monoid_unit_l (op := mult) _).
  Qed.

  (** Axler 3.133: column rank equals row rank. *)
  Theorem rank_transpose {m n : nat} (A : matrix (R := F) m n)
    : matrix_rank (matrix_transpose A) = matrix_rank A.
  Proof.
    apply leq_antisym.
    - exact (rank_transpose_le A).
    - refine (transport (fun B => (matrix_rank B <= _)%nat) (matrix_transpose_transpose A) _).
      exact (rank_transpose_le (matrix_transpose A)).
  Qed.

  Definition span_dec {n d : nat} (vs : Fin d -> fvec (R := F) n) (v : fvec n)
    : span (R := F) vs v + ~ span (R := F) vs v.
  Proof.
    destruct (solutions_dec (fun i j => vs j i) v) as [[c s] | ns].
    - exact (inl (tr (c; (matrix_apply_columns _ c)^ @ s))).
    - right. intro s. strip_truncations. exact (ns (s.1; matrix_apply_columns _ _ @ s.2)).
  Defined. (* data: its value is computed with *)

  (** Axler 2.39, for a subspace of a subspace. *)
  Lemma has_dim_sub_eq {n : nat} (P Q : fvec (R := F) n -> Type) `{forall v, IsHProp (P v)}
    (d : nat) (sub : forall v, P v -> Q v) (hP : has_dim P d) (hQ : has_dim Q d)
    (v : fvec n) (q : Q v) : P v.
  Proof.
    strip_truncations. destruct hP as [vs bv], hQ as [ws bw].
    destruct (span_dec vs v) as [s | ns].
    - exact (snd (snd bv v) s).
    - refine (Empty_rec (lt_irrefl d (lin_indep_le_span (fin_snoc vs v) ws
                                        (lin_indep_snoc vs v (fst bv) ns) _))).
      intros [j | []].
      + exact (fst (snd bw _) (sub _ (snd (snd bv _) (span_in vs j)))).
      + exact (fst (snd bw v) q).
  Qed.

  (** * 4. The dimension of an annihilator *)

  (** Axler 3.125: [dim U⁰ = n - dim U]. *)
  Theorem has_dim_annihilator {n : nat} (P : fvec (R := F) n -> Type) (d : nat)
    (h : has_dim P d) : has_dim (annihilator P) (n - d).
  Proof.
    strip_truncations. destruct h as [vs b].
    assert (ek : forall a, kernel (eB := 0) (matrix_apply vs) a <-> annihilator P a).
    { intro a. split.
      - intros k v p. pose proof (fst (snd b v) p) as s.
        strip_truncations. destruct s as [c s]. destruct s.
        refine (dot_comm _ _ @ dot_fvec_rec_l d vs c a @ _).
        exact (sum_fin_ext d _ _ (fun j => ap (mult (c j)) (ap10 k j) @ ring_mult_0_r _)
                 @ sum_fin_zero d).
      - intro h. apply path_forall; intro j.
        exact (dot_comm _ _ @ h _ (snd (snd b _) (span_in vs j))). }
    assert (er : matrix_rank vs = d).
    { refine ((rank_transpose vs)^ @ has_dim_unique _ _ _ (has_dim_image _) (tr (vs; _))).
      refine (is_basis_iff (span (R := F) vs) _ _ vs (fst b, fun v => (idmap, idmap))).
      intro y. split; intro s; strip_truncations; refine (tr (s.1; _)).
      - exact (matrix_apply_columns _ _ @ s.2).
      - exact ((matrix_apply_columns _ _)^ @ s.2). }
    refine (transport (has_dim _) _ (Trunc_functor (-1) (fun bk => (_; is_basis_iff _ _ ek _ bk.2))
                                       (has_dim_kernel vs))).
    exact ((nat_add_sub_cancel_r _ d)^
             @ ap (fun k => (k - d)%nat) (ap (nat_add _) er^ @ nullity_plus_rank vs)).
  Qed.

  (** Axler 3.130: [range A′ = (null A)⁰]. *)
  Theorem annihilator_kernel {m n : nat} (A : matrix (R := F) m n) (a : fvec n)
    : annihilator (kernel (eB := 0) (matrix_apply A)) a
      <-> image (matrix_apply (matrix_transpose A)) a.
  Proof.
    assert (sub : forall b, image (matrix_apply (matrix_transpose A)) b
                            -> annihilator (kernel (eB := 0) (matrix_apply A)) b).
    { intros b s v k. strip_truncations. destruct s as [w s]. destruct s.
      exact (dot_transpose_apply A w v @ ap (dot w) k @ dot_zero_r w). }
    refine (fun h => has_dim_sub_eq _ _ (matrix_rank A) sub _ _ a h, sub a).
    - exact (transport (has_dim _) (rank_transpose A) (has_dim_image _)).
    - refine (transport (has_dim _) _ (has_dim_annihilator _ _ (has_dim_kernel A))).
      exact (ap (fun k => (k - _)%nat) (nullity_plus_rank A)^ @ nat_add_sub_cancel_l _ _).
  Qed.

End Annihilator.

(** * 5. Over the two-element field

    [(1, 1)] is in the span of the ones vector and [(0, 1)] is not;
    the transpose of the matrix with rows [(1, 1)] and [(0, 0)] has
    rank [1], as the matrix has. *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool inv_bool
    isdecfield_bool.

  Definition span_dec_bool `{Funext} (v : fvec (R := Bool) 2) : Bool
    := match span_dec (fun _ : Fin 1 => fun _ => true) v with inl _ => true | inr _ => false end.

  Example span_dec_bool_ones `{Funext} : span_dec_bool (fun _ => true) = true := idpath.

  Example span_dec_bool_basis `{Funext} : span_dec_bool (fbasis 2 (inr tt)) = false := idpath.

  Example rank_transpose_bool `{Funext}
    : (matrix_rank (F := Bool) (matrix_transpose (m := 2) (n := 2)
         (fun i _ => match i with inl _ => true | inr _ => false end)),
       matrix_rank (F := Bool) (m := 2) (n := 2)
         (fun i _ => match i with inl _ => true | inr _ => false end)) = (1, 1)%nat
    := idpath.

End Bool.
