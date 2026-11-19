(** The operator norm through a singular value decomposition. For
    [A v = Σ sₖ ⟨v, eₖ⟩ fₖ], [|A v|² = Σ sₖ² ⟨v, eₖ⟩²] and, by Parseval,
    [|v|² = Σ ⟨v, eₖ⟩²]; so the square of the operator norm,
    [opnorm_sq A], the Rayleigh supremum of [Aᵀ A], is the largest
    [sₖ²]. The truncation [svd_truncate] keeps the terms with index above
    [j]; what it leaves, [A - svd_truncate], is again in SVD form, with
    the singular values at indices up to [j], so for ascending [s] its
    error in [opnorm_sq] is [s_j²]. The square root is not needed.

    Original, by the route of docs/hints/11-linear-algebra.md (the
    singular value decomposition, step 5). The statements follow Axler,
    *Linear Algebra Done Right*, 4th ed. (2024), 7.85 (p. 280: the
    norm of [T] is its largest singular value), squared, over [R], as
    two bounds ([opnorm_sq_le], [opnorm_sq_ge]) on a supremum, by
    7.82's argument with Parseval for the full basis [e] in place of
    Bessel's inequality; and of 7.92 (p. 284) only [‖T − T_k‖ = s_{k+1}],
    squared, with the singular values ascending and the zero ones kept.
    7.92's [dim range T_k = k] is not here (EckartYoung bounds it).

    Contents:
    1. The matrix of SVD data, and its two parts
    2. Norms
    3. The error of the truncation

    Layer: LinearAlgebra.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring
  OrderedRing OrderedField OrderedSquares CRingTactic.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule FreeModuleRec Matrix
  MatrixRing MatrixTranspose.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.LinearAlgebra Require Import VectorSpace Symmetric
  Semidefinite DotProduct LeastSquares Householder Rayleigh SVD.

Local Open Scope hierarchy_scope.

Section SVDNorm.

  #[local] Existing Instance R_decpaths.

  (** * 1. The matrix of SVD data, and its two parts *)

  (** [G diag(s) Eᵀ], the columns of [G] the [fₖ] and of [E] the [eₖ]. *)
  Definition svd_mat {m n : nat} (e : Fin n -> fvec (R := R) n) (f : Fin n -> fvec (R := R) m)
    (s : fvec n) : matrix m n
    := matrix_mult (fun a k => f k a)
         (matrix_mult (matrix_diag s) (matrix_transpose (fun a k => e k a))).

  Lemma svd_mat_apply `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {m n : nat} (e : Fin n -> fvec (R := R) n) (f : Fin n -> fvec m)
    (s v : fvec n) : matrix_apply (svd_mat e f s) v = svd_apply e f s v.
  Proof.
    unfold svd_mat.
    rewrite !matrix_apply_mult, matrix_apply_columns, fvec_rec_at, matrix_apply_diag.
    unfold svd_apply. apply sum_fin_ext; intro k.
    rewrite transpose_apply_col, dot_comm. reflexivity.
  Qed.

  (** The singular values with index above [j], and those up to [j]. *)
  Definition svd_high {n : nat} (j : nat) (s : fvec (R := R) n) : fvec n
    := fun l => if dec (j < fin_to_nat l)%nat then s l else 0.

  Definition svd_low {n : nat} (j : nat) (s : fvec (R := R) n) : fvec n
    := fun l => if dec (j < fin_to_nat l)%nat then 0 else s l.

  Example svd_high_low_first (s : fvec (R := R) 2)
    : (svd_high 0 s (inl (inr tt)), svd_low 0 s (inl (inr tt))) = (0, s (inl (inr tt)))
    := idpath.

  (** The truncation, keeping the terms with index above [j]. *)
  Definition svd_truncate {m n : nat} (e : Fin n -> fvec (R := R) n) (f : Fin n -> fvec m)
    (s : fvec n) (j : nat) : matrix m n
    := svd_mat e f (svd_high j s).

  Lemma svd_apply_split `{ua : Univalence}
      `{H : Funext} {m n : nat} (e : Fin n -> fvec (R := R) n) (f : Fin n -> fvec m)
    (s : fvec n) (j : nat) (v : fvec n)
    : svd_apply e f s v = svd_apply e f (svd_low j s) v + svd_apply e f (svd_high j s) v.
  Proof.
    unfold svd_apply. rewrite <- sum_fin_plus. apply sum_fin_ext; intro k.
    rewrite <- scalar_plus_l. apply (ap (fun r => scalar r (f k))).
    unfold svd_low, svd_high. destruct (dec (j < fin_to_nat k)%nat); cring_paths.
  Qed.

  Lemma matrix_apply_sub `{ua : Univalence}
      `{H : Funext} {m n : nat} (M N : matrix (R := R) m n) (v : fvec n)
    : matrix_apply (M - N) v = matrix_apply M v - matrix_apply N v.
  Proof.
    apply path_forall; intro a.
    change (sum_fin n (fun l => (M a l - N a l) * v l)
            = sum_fin n (fun l => M a l * v l) - sum_fin n (fun l => N a l * v l)).
    rewrite sum_fin_minus. apply sum_fin_ext; intro l. cring_paths.
  Qed.

  (** A part of an SVD, with some singular values set to [0], is an SVD. *)
  Lemma is_svd_part `{ua : Univalence} {m n : nat} (A M : matrix (R := R) m n) (e : Fin n -> fvec n)
    (f : Fin n -> fvec m) (s s' : fvec n) (h : is_svd A e f s)
    (hs' : forall l, (s' l = s l) + (s' l = 0))
    (hM : forall v, matrix_apply M v = svd_apply e f s' v) : is_svd M e f s'.
  Proof.
    destruct h as [[[he hs] hf] _].
    assert (pos : forall l, 0 < s' l -> 0 < s l).
    { intros l p. destruct (hs' l) as [q | q]; rewrite q in p.
      - exact p.
      - elim (ne_of_lt _ _ p idpath). }
    refine (((he, _), _), hM).
    - intro l. destruct (hs' l) as [q | q]; rewrite q; [exact (hs l) | exact (Rle_refl _)].
    - intros i j hi hj. exact (hf i j (pos i hi) (pos j hj)).
  Qed.

  Lemma svd_high_or {n : nat} (j : nat) (s : fvec (R := R) n) (l : Fin n)
    : (svd_high j s l = s l) + (svd_high j s l = 0).
  Proof. unfold svd_high. destruct (dec _); [left | right]; reflexivity. Qed.

  Lemma svd_low_or {n : nat} (j : nat) (s : fvec (R := R) n) (l : Fin n)
    : (svd_low j s l = s l) + (svd_low j s l = 0).
  Proof. unfold svd_low. destruct (dec _); [right | left]; reflexivity. Qed.

  Lemma is_svd_high `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {m n : nat} (A : matrix (R := R) m n) (e : Fin n -> fvec n)
    (f : Fin n -> fvec m) (s : fvec n) (h : is_svd A e f s) (j : nat)
    : is_svd (svd_truncate e f s j) e f (svd_high j s).
  Proof. exact (is_svd_part A _ e f s _ h (svd_high_or j s) (svd_mat_apply e f _)). Qed.

  Lemma is_svd_low `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {m n : nat} (A : matrix (R := R) m n) (e : Fin n -> fvec n)
    (f : Fin n -> fvec m) (s : fvec n) (h : is_svd A e f s) (j : nat)
    : is_svd (A - svd_truncate e f s j) e f (svd_low j s).
  Proof.
    refine (is_svd_part A _ e f s _ h (svd_low_or j s) _). intro v.
    rewrite matrix_apply_sub, (snd h v), svd_mat_apply, (svd_apply_split e f s j v).
    generalize (svd_apply e f (svd_low j s) v) (svd_apply e f (svd_high j s) v); intros L U.
    apply path_forall; intro a. change (L a + U a - U a = L a). cring_paths.
  Qed.

  (** * 2. Norms *)

  Lemma dot_svd_apply_l `{ua : Univalence}
      {m n : nat} (e : Fin n -> fvec (R := R) n) (f : Fin n -> fvec m)
    (s u : fvec n) (y : fvec m)
    : dot (svd_apply e f s u) y = sum_fin n (fun k => s k * dot u (e k) * dot (f k) y).
  Proof.
    unfold svd_apply. rewrite dot_sum_fin_l. apply sum_fin_ext; intro k.
    exact (dot_scalar_l _ _ _).
  Qed.

  Lemma svd_f_dot `{lem : ExcludedMiddle} `{ua : Univalence}
      {m n : nat} (A : matrix (R := R) m n) (e : Fin n -> fvec n)
    (f : Fin n -> fvec m) (s : fvec n) (h : is_svd A e f s) (k l : Fin n)
    : s k * s l * dot (f k) (f l) = s k * s l * kronecker n k l.
  Proof.
    destruct h as [[[_ hs] hf] _].
    destruct (le_lt_dec (s k) 0) as [zk | pk].
    { rewrite (Rle_antisym _ _ zk (hs k)). cring_paths. }
    destruct (le_lt_dec (s l) 0) as [zl | pl].
    { rewrite (Rle_antisym _ _ zl (hs l)). cring_paths. }
    rewrite (hf k l pk pl). reflexivity.
  Qed.

  (** [|A u · A w| = Σ sₖ² ⟨u, eₖ⟩ ⟨w, eₖ⟩]. *)
  Lemma svd_dot `{lem : ExcludedMiddle} `{ua : Univalence}
      {m n : nat} (A : matrix (R := R) m n) (e : Fin n -> fvec n)
    (f : Fin n -> fvec m) (s : fvec n) (h : is_svd A e f s) (u w : fvec n)
    : dot (matrix_apply A u) (matrix_apply A w)
      = sum_fin n (fun k => s k * s k * (dot u (e k) * dot w (e k))).
  Proof.
    rewrite !(snd h), dot_svd_apply_l. apply sum_fin_ext; intro k.
    rewrite (dot_comm (f k)), dot_svd_apply_l, sum_fin_mult_l.
    refine (sum_fin_ext _ _ (fun l => s k * dot u (e k) * (s l * dot w (e l))
                                       * kronecker n k l) (fun l => _) @ _).
    - transitivity (dot u (e k) * dot w (e l) * (s l * s k * dot (f l) (f k))); [cring_paths |].
      rewrite (svd_f_dot A e f s h l k), (kronecker_symm n l k). cring_paths.
    - rewrite sum_kronecker. cring_paths.
  Qed.

  (** Parseval: [|v|² = Σ ⟨v, eₖ⟩²] for an orthonormal basis [e]. *)
  Lemma parseval `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (e : Fin n -> fvec (R := R) n)
    (he : forall i j, dot (e i) (e j) = kronecker n i j) (v : fvec n)
    : dot v v = sum_fin n (fun k => dot v (e k) * dot v (e k)).
  Proof.
    pose (E := (fun a k => e k a) : matrix (R := R) n n).
    pose proof (orthogonal_transpose E (orthogonal_of_col_dot E he)) as hE.
    refine ((orthogonal_dot _ hE v v)^ @ _). unfold dot at 1. apply sum_fin_ext; intro k.
    rewrite transpose_apply_col, (dot_comm (matrix_col E k) v). reflexivity.
  Qed.

  (** The square of the operator norm. *)
  Definition opnorm_sq `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {m n : nat} (A : matrix (R := R) m (S n)) : R := rayleigh_sup (gram A).

  Lemma quad_form_gram `{ua : Univalence}
      `{H : Funext} {m n : nat} (A : matrix (R := R) m n) (v : fvec n)
    : quad_form (gram A) v = dot (matrix_apply A v) (matrix_apply A v).
  Proof. unfold quad_form, gram. rewrite matrix_apply_mult. exact (dot_matrix_apply A v _)^. Qed.

  Lemma opnorm_sq_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {m n : nat} (A : matrix (R := R) m (S n)) (e : Fin (S n) -> fvec (S n))
    (f : Fin (S n) -> fvec m) (s : fvec (S n)) (h : is_svd A e f s) (c : R)
    (hc : forall k, s k * s k ≤ c) : opnorm_sq A ≤ c.
  Proof.
    apply rayleigh_sup_least; intro v.
    rewrite quad_form_gram, (svd_dot A e f s h), (parseval e (fst (fst (fst h))) v),
      sum_fin_mult_l.
    apply sum_fin_le; intro k.
    exact (mult_le_r _ _ _ (square_nonneg _) (hc k)).
  Qed.

  Lemma opnorm_sq_ge `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {m n : nat} (A : matrix (R := R) m (S n)) (e : Fin (S n) -> fvec (S n))
    (f : Fin (S n) -> fvec m) (s : fvec (S n)) (h : is_svd A e f s) (k : Fin (S n))
    : s k * s k ≤ opnorm_sq A.
  Proof.
    pose proof (quad_form_le_sup (gram A) (e k)) as q.
    rewrite quad_form_gram, (svd_dot A e f s h), (fst (fst (fst h)) k k), kronecker_refl,
      (monoid_unit_r (op := mult)) in q.
    refine (transport (fun x => x ≤ opnorm_sq A) _ q).
    refine (sum_fin_ext _ _ (fun l => s l * s l * kronecker (S n) k l * kronecker (S n) k l)
              (fun l => _) @ _).
    - rewrite (fst (fst (fst h)) k l). cring_paths.
    - rewrite sum_kronecker, kronecker_refl. cring_paths.
  Qed.

  (** * 3. The error of the truncation *)

  (** Axler, 7.92, the truncation's error, squared: with [s] ascending,
      the truncation keeping the indices above [j] misses [A] by [s_j²]. *)
  Theorem svd_truncate_error `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {m n : nat} (A : matrix (R := R) m (S n))
    (e : Fin (S n) -> fvec (S n)) (f : Fin (S n) -> fvec m) (s : fvec (S n))
    (h : is_svd A e f s)
    (sorted : forall i j : Fin (S n), (fin_to_nat i <= fin_to_nat j)%nat -> s i ≤ s j)
    (j : Fin (S n))
    : opnorm_sq (A - svd_truncate e f s (fin_to_nat j)) = s j * s j.
  Proof.
    pose proof (is_svd_low A e f s h (fin_to_nat j)) as hl.
    refine (Rle_antisym _ _ (opnorm_sq_le _ e f _ hl _ _) _).
    - intro l. unfold svd_low. destruct (dec _) as [_ | q].
      + rewrite ring_mult_0_l. exact (square_nonneg _).
      + exact (square_le _ _ (snd (fst (fst h)) l) (sorted l j (fst geq_iff_not_lt q))).
    - pose proof (opnorm_sq_ge _ e f _ hl j) as g. unfold svd_low in g.
      destruct (dec _) as [q | _] in g.
      + elim (lt_irrefl _ q).
      + exact g.
  Qed.

End SVDNorm.
