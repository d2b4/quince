(** The Courant–Fischer minimax characterisation of the eigenvalues
    of a real symmetric matrix. Let [Q] be orthogonal with columns
    [q_l] eigenvectors of [A] for eigenvalues [d_l], ascending, as
    SpectralSymmetric's [spectral_symmetric] gives. Then for each [j]:

    - every subspace of dimension [n - j] holds a non-zero [x] with
      [xᵀ A x ≤ d_j |x|²], and on the span of [q_j, …, q_{n-1}], of
      dimension [n - j], [xᵀ A x ≥ d_j |x|²] throughout: [d_j] is the
      maximum over subspaces of dimension [n - j] of the minimum of the
      Rayleigh quotient;
    - every subspace of dimension [j + 1] holds a non-zero [x] with
      [xᵀ A x ≥ d_j |x|²], and on the span of [q_0, …, q_j] the reverse
      holds throughout: [d_j] is the minimum over subspaces of dimension
      [j + 1] of the maximum.

    The vector in a given subspace is a kernel vector of a wide matrix,
    the subspace's basis tested against the eigenvectors to avoid, as in
    EckartYoung.

    Original. The statement is Treil, *Linear Algebra Done Wrong*
    (version of 2017-09-04), chapter 7, Theorem 4.3 (p. 211). Its proof
    (p. 212) is followed in substance, with Treil's [E ∩ F₀] or
    [E₀ ∩ F] found as a kernel vector rather than from
    [dim E + dim F > n]. There the eigenvalues are decreasing,
    [λ_k = d_{n-k}], and the subspaces of codimension [k - 1] are here
    those of dimension [n - k + 1]. The max and min
    over unit vectors are stated as bounds of [xᵀ A x] by [d_j |x|²],
    with [x] non-zero where one vector is claimed, which needs no square
    root; the subspaces are the predicates with a basis ([is_basis]) or a
    dimension ([has_dim]) of Dimension.

    Contents:
    1. The quadratic form in an eigenbasis
    2. A vector orthogonal to fewer vectors than the dimension
    3. The max-min
    4. The min-max

    Layer: LinearAlgebra.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat Operations Notations
  Monoid Ring Field OrderedRing OrderedField OrderedSquares.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import PairSums FreeModule FreeModuleRec Matrix MatrixRing
  CRingTactic.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.LinearAlgebra Require Import VectorSpace DotProduct Dimension Semidefinite
  Eigenvalues Householder Invertible SVD SVDNorm EckartYoung.

Local Open Scope hierarchy_scope.

Section CourantFischer.

  Context `{Funext}.

  #[local] Existing Instance R_decpaths.

  (** * 1. The quadratic form in an eigenbasis *)

  Section Eigenbasis.

  Context {n : nat} (A Q : matrix (R := R) n n) (d : fvec (R := R) n)
    (hQ : matrix_orthogonal Q) (hd : forall l, is_eigenvector A (d l) (matrix_col Q l)).

  Lemma quad_form_eigen (v : fvec (R := R) n)
    : quad_form A v
      = sum_fin n (fun l => d l * (dot v (matrix_col Q l) * dot v (matrix_col Q l))).
  Proof.
    unfold quad_form. rewrite (matrix_apply_orthonormal A Q hQ v).
    refine (sum_fin_hom (dot v) (dot_zero_r v) (dot_plus_r v) n _ @ _).
    apply sum_fin_ext; intro l. rewrite (hd l), !dot_scalar_r. cring_paths.
  Qed.

  Context (sorted : forall i k : Fin n, (fin_to_nat i <= fin_to_nat k)%nat -> d i <= d k).

  (** Orthogonal to the eigenvectors before [q_j], the form is at least
      [d_j |v|²]. *)
  Lemma quad_form_ge_low (j : Fin n) (v : fvec (R := R) n)
    (hv : forall l, (fin_to_nat l < fin_to_nat j)%nat -> dot v (matrix_col Q l) = 0)
    : d j * dot v v <= quad_form A v.
  Proof.
    rewrite quad_form_eigen, (parseval _ (orthogonal_col_dot Q hQ) v), sum_fin_mult_l.
    apply sum_fin_le; intro k.
    destruct (leq_dichotomy (fin_to_nat j) (fin_to_nat k)) as [q | q].
    - exact (mult_le_r _ _ _ (square_nonneg _) (sorted j k q)).
    - rewrite (hv k q), !ring_mult_0_l, !ring_mult_0_r. exact (Rle_refl _).
  Qed.

  (** Orthogonal to the eigenvectors after [q_j], it is at most
      [d_j |v|²]. *)
  Lemma quad_form_le_high (j : Fin n) (v : fvec (R := R) n)
    (hv : forall l, (fin_to_nat j < fin_to_nat l)%nat -> dot v (matrix_col Q l) = 0)
    : quad_form A v <= d j * dot v v.
  Proof.
    rewrite quad_form_eigen, (parseval _ (orthogonal_col_dot Q hQ) v), sum_fin_mult_l.
    apply sum_fin_le; intro k.
    destruct (leq_dichotomy (fin_to_nat k) (fin_to_nat j)) as [q | q].
    - exact (mult_le_r _ _ _ (square_nonneg _) (sorted k j q)).
    - rewrite (hv k q), !ring_mult_0_l, !ring_mult_0_r. exact (Rle_refl _).
  Qed.

  End Eigenbasis.

  (** * 2. A vector orthogonal to fewer vectors than the dimension *)

  (** A subspace with a basis of [k] vectors holds a non-zero vector
      orthogonal to any [c < k] given vectors: a kernel vector of the
      wide [c × k] matrix of the tests. *)
  Lemma orthogonal_in_subspace {m k c : nat} (P : fvec (R := R) m -> Type)
    (ks : Fin k -> fvec (R := R) m) (b : is_basis (F := R) P ks) (us : Fin c -> fvec (R := R) m)
    (hc : (c < k)%nat)
    : {v : fvec (R := R) m & (P v * (v <> 0) * (forall r, dot v (us r) = 0))%type}.
  Proof.
    pose (C := (fun r i => dot (ks i) (us r)) : matrix (R := R) c k).
    destruct (kernel_nonzero_wide C hc) as [x [hx nx]].
    refine (fvec_rec k ks x; ((snd (snd b _) (tr (x; idpath)), fun z => nx (fst b x z)), _)).
    intro r. rewrite dot_fvec_rec_l. refine (_ @ ap (fun y => y r) hx).
    rewrite matrix_apply_at. apply sum_fin_ext; intro i. exact (cring_mult_comm _ _).
  Qed.

  (** The indices [off, …, off + a - 1] of [Fin b]. *)
  Definition fin_offset {a b : nat} (off : nat) (h : (off + a <= b)%nat) (r : Fin a) : Fin b.
  Proof.
    refine (fin_of_nat (off + fin_to_nat r) (leq_trans _ h)).
    rewrite <- nat_add_succ_r. exact (nat_add_l_monotone off (is_bounded_fin_to_nat r)).
  Defined. (* data: an index, computed with *)

  Example fin_offset_one : fin_to_nat (fin_offset (a := 1) (b := 3) 2 _ (inr tt)) = 2%nat
    := idpath.

  Lemma fin_offset_nat {a b : nat} (off : nat) (h : (off + a <= b)%nat) (r : Fin a)
    : fin_to_nat (fin_offset off h r) = (off + fin_to_nat r)%nat.
  Proof. exact (fin_of_nat_to_nat _ _). Qed.

  Lemma fin_offset_kronecker {a b : nat} (off : nat) (h : (off + a <= b)%nat) (r r' : Fin a)
    : kronecker (R := R) b (fin_offset off h r) (fin_offset off h r') = kronecker a r r'.
  Proof.
    destruct (dec_paths r r') as [p | p].
    - destruct p. rewrite !kronecker_refl. reflexivity.
    - rewrite (kronecker_neq _ r r' p). apply kronecker_neq. intro q. apply p.
      apply fin_to_nat_inj.
      refine ((nat_add_sub_cancel_l _ off)^ @ _ @ nat_add_sub_cancel_l _ off).
      exact (ap (fun t => nat_sub t off) ((fin_offset_nat off h r)^ @ ap fin_to_nat q
        @ fin_offset_nat off h r')).
  Qed.

  (** Orthonormal columns of [Q], taken at an injective family of
      indices, are a basis of their span. *)
  Lemma is_basis_span_cols {n a : nat} (Q : matrix (R := R) n n) (hQ : matrix_orthogonal Q)
    (f : Fin a -> Fin n) (hf : forall r r', kronecker (R := R) n (f r) (f r') = kronecker a r r')
    : is_basis (F := R) (span (R := R) (fun r => matrix_col Q (f r))) (fun r => matrix_col Q (f r)).
  Proof.
    refine (orthonormal_lin_indep _ _, fun v => (idmap, idmap)).
    intros r r'. rewrite (orthogonal_col_dot Q hQ). exact (hf r r').
  Qed.

  (** A vector in the span of columns of [Q] at indices other than [l]
      is orthogonal to the [l]-th column. *)
  Lemma span_cols_orthogonal {n a : nat} (Q : matrix (R := R) n n) (hQ : matrix_orthogonal Q)
    (f : Fin a -> Fin n) (l : Fin n) (hl : forall r, f r <> l) (v : fvec (R := R) n)
    (hv : span (R := R) (fun r => matrix_col Q (f r)) v) : dot v (matrix_col Q l) = 0.
  Proof.
    strip_truncations. destruct hv as [x hx]. destruct hx.
    rewrite dot_fvec_rec_l. refine (sum_fin_ext _ _ (fun _ => 0) (fun r => _) @ sum_fin_zero _).
    rewrite (orthogonal_col_dot Q hQ), (kronecker_neq _ _ _ (hl r)). exact (ring_mult_0_r _).
  Qed.

  Local Definition leq_path {a b : nat} (p : a = b) : (a <= b)%nat
    := transport (fun t => (a <= t)%nat) p (leq_refl a).

  Example leq_path_two : leq_path (idpath 2%nat) = leq_refl 2 := idpath.

  Section Minimax.

  Context {n : nat} (A Q : matrix (R := R) n n) (d : fvec (R := R) n)
    (hQ : matrix_orthogonal Q) (hd : forall l, is_eigenvector A (d l) (matrix_col Q l))
    (sorted : forall i k : Fin n, (fin_to_nat i <= fin_to_nat k)%nat -> d i <= d k).

  (** * 3. The max-min *)

  (** Every subspace of dimension [n - j] (here [S c], with
      [j + 1 + c = n]) holds a non-zero [x] with [xᵀ A x ≤ d_j |x|²]. *)
  Theorem max_min_upper (j : Fin n) (c : nat) (hc : (S (fin_to_nat j) + c = n)%nat)
    (P : fvec (R := R) n -> Type) (ks : Fin (S c) -> fvec (R := R) n) (b : is_basis (F := R) P ks)
    : {x : fvec (R := R) n & (P x * (x <> 0) * (quad_form A x <= d j * dot x x))%type}.
  Proof.
    pose (h := leq_path hc).
    destruct (orthogonal_in_subspace P ks b (fun r => matrix_col Q (fin_offset _ h r)) (leq_refl _))
      as [x [[px nx] hx]].
    refine (x; ((px, nx), _)).
    apply (quad_form_le_high A Q d hQ hd sorted). intros l hl.
    pose (e := nat_add_sub_r_cancel hl).
    assert (hr : (nat_sub (fin_to_nat l) (S (fin_to_nat j)) < c)%nat).
    { apply (leq_reflects_add_l (S (fin_to_nat j))). rewrite nat_add_succ_r, e.
      exact (transport (fun t => (_ <= t)%nat) hc^ (is_bounded_fin_to_nat l)). }
    assert (q : fin_offset _ h (fin_of_nat _ hr) = l).
    { apply fin_to_nat_inj. rewrite fin_offset_nat, fin_of_nat_to_nat. exact e. }
    rewrite <- q. exact (hx _).
  Qed.

  (** The same for a subspace given by its dimension. *)
  Corollary max_min_upper_dim (j : Fin n) (c : nat) (hc : (S (fin_to_nat j) + c = n)%nat)
    (P : fvec (R := R) n -> Type) (hP : has_dim (F := R) P (S c))
    : merely {x : fvec (R := R) n & (P x * (x <> 0) * (quad_form A x <= d j * dot x x))%type}.
  Proof. strip_truncations. exact (tr (max_min_upper j c hc P hP.1 hP.2)). Qed.

  (** On the span of [q_j, …, q_{n-1}], a subspace of dimension [n - j],
      [xᵀ A x ≥ d_j |x|²] throughout. *)
  Theorem max_min_attained (j : Fin n) (c : nat) (hc : (fin_to_nat j + c = n)%nat)
    : (is_basis (F := R) (span (R := R) (fun r => matrix_col Q (fin_offset (fin_to_nat j) (leq_path hc) r)))
        (fun r => matrix_col Q (fin_offset (fin_to_nat j) (leq_path hc) r))
      * (forall x, span (R := R) (fun r => matrix_col Q (fin_offset (fin_to_nat j) (leq_path hc) r)) x
          -> d j * dot x x <= quad_form A x))%type.
  Proof.
    split.
    - apply is_basis_span_cols; [exact hQ | exact (fin_offset_kronecker _ _)].
    - intros x hx. apply (quad_form_ge_low A Q d hQ hd sorted). intros l hl.
      refine (span_cols_orthogonal Q hQ _ l _ x hx). intros r p.
      apply (lt_irrefl (fin_to_nat l)). refine (leq_trans hl _).
      rewrite <- (ap fin_to_nat p), fin_offset_nat. exact (leq_add_r _ _).
  Qed.

  (** * 4. The min-max *)

  (** Every subspace of dimension [j + 1] holds a non-zero [x] with
      [xᵀ A x ≥ d_j |x|²]. *)
  Theorem min_max_lower (j : Fin n) (P : fvec (R := R) n -> Type)
    (ks : Fin (S (fin_to_nat j)) -> fvec (R := R) n) (b : is_basis (F := R) P ks)
    : {x : fvec (R := R) n & (P x * (x <> 0) * (d j * dot x x <= quad_form A x))%type}.
  Proof.
    pose (hj := leq_trans (leq_succ_r (leq_refl _)) (is_bounded_fin_to_nat j)
                : (fin_to_nat j <= n)%nat).
    destruct (orthogonal_in_subspace P ks b (fun r => matrix_col Q (fin_first hj r)) (leq_refl _))
      as [x [[px nx] hx]].
    refine (x; ((px, nx), _)).
    apply (quad_form_ge_low A Q d hQ hd sorted). intros l hl.
    assert (q : fin_first hj (fin_of_nat (fin_to_nat l) hl) = l).
    { apply fin_to_nat_inj. rewrite fin_first_nat. exact (fin_of_nat_to_nat _ _). }
    rewrite <- q. exact (hx _).
  Qed.

  (** The same for a subspace given by its dimension. *)
  Corollary min_max_lower_dim (j : Fin n) (P : fvec (R := R) n -> Type)
    (hP : has_dim (F := R) P (S (fin_to_nat j)))
    : merely {x : fvec (R := R) n & (P x * (x <> 0) * (d j * dot x x <= quad_form A x))%type}.
  Proof. strip_truncations. exact (tr (min_max_lower j P hP.1 hP.2)). Qed.

  (** On the span of [q_0, …, q_j], a subspace of dimension [j + 1],
      [xᵀ A x ≤ d_j |x|²] throughout. *)
  Theorem min_max_attained (j : Fin n)
    : (is_basis (F := R) (span (R := R) (fun r => matrix_col Q (fin_first (is_bounded_fin_to_nat j) r)))
        (fun r => matrix_col Q (fin_first (is_bounded_fin_to_nat j) r))
      * (forall x, span (R := R) (fun r => matrix_col Q (fin_first (is_bounded_fin_to_nat j) r)) x
          -> quad_form A x <= d j * dot x x))%type.
  Proof.
    split.
    - apply is_basis_span_cols; [exact hQ | exact (fin_first_kronecker _)].
    - intros x hx. apply (quad_form_le_high A Q d hQ hd sorted). intros l hl.
      refine (span_cols_orthogonal Q hQ _ l _ x hx). intros r p.
      apply (lt_irrefl (fin_to_nat j)). refine (leq_trans hl _).
      rewrite <- (ap fin_to_nat p), fin_first_nat.
      exact (leq_reflects_add_l 1 (is_bounded_fin_to_nat r)).
  Qed.

  End Minimax.

End CourantFischer.
