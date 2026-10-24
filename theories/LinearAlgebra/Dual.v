(** Dual spaces of [Rⁿ] over a commutative ring. A linear functional
    on [fvec n] is the dot product with the vector of its values on the
    standard basis, so [fvec n] is its own dual. The rows of the
    inverse [W] of an invertible [V] are the dual basis of [V]'s
    columns: [W v] holds the coefficients of [v] in the columns, every
    functional is the combination of the dual basis with its values on
    the columns as weights, and the dual basis is independent. The dual
    map of a matrix is precomposition with it, and on [dot w] it is
    [dot (Aᵀ w)]. A map [Ψ] on functionals that is additive and
    homogeneous on linear ones is evaluation at exactly one vector,
    the double dual. The dual space is a carrier only: it gets no
    module structure, and the double dual is stated through [Ψ]'s
    linearity on linear functionals.

    Original over section 9's FreeModuleRec and section 11's
    DotProduct and LinearMap, by the route of
    docs/hints/11-linear-algebra.md (dual spaces, steps 1-4); the
    statements are Axler, Linear Algebra Done Right, 4th ed. (2024),
    3.110 (p. 105), 3.112, 3.114 and 3.116 (pp. 106-107), 3.118
    (p. 107), 3.132 (p. 113) and Exercise 3F.32 (p. 118), whose proofs
    are not followed.

    Contents:
    1. Functionals as dot products
    2. The dual basis
    3. The dual map
    4. The double dual
    5. Over the two-element field

    Layer: LinearAlgebra.
    Dependencies: VectorSpace, LinearMap, DotProduct; Algebra Module,
    ModuleHom, FreeModule, FreeModuleRec, Matrix, MatrixRing,
    MatrixTranspose; Combinatorics ListSum, FiniteSum, FiniteSumRing;
    Hierarchy Operations, Notations, Monoid, Ring, FinSets; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import Module ModuleHom FreeModule FreeModuleRec Matrix MatrixRing
  MatrixTranspose.
From Quince.LinearAlgebra Require Import VectorSpace LinearMap DotProduct.

Local Open Scope hierarchy_scope.

Section Dual.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  (** * 1. Functionals as dot products *)

  (** Axler's [V′ = L(V, F)] (3.110), for [V = Rⁿ]. *)
  Definition dual_space (n : nat) : Type
    := {phi : fvec (R := R) n -> R & IsModuleHom (R := R) phi}.

  Global Instance ismodulehom_dot {n : nat} (a : fvec (R := R) n)
    : IsModuleHom (R := R) (dot a).
  Proof.
    snapply Build_IsModuleHom.
    - exact (dot_plus_r a).
    - exact (fun r v => dot_scalar_r r a v).
  Qed.

  Definition functional_of {n : nat} (a : fvec (R := R) n) : dual_space n
    := (dot a; ismodulehom_dot a).

  Example functional_of_at {n : nat} (a v : fvec (R := R) n)
    : (functional_of a).1 v = dot a v := idpath.

  (** A functional is the dot product with its values on the basis. *)
  Lemma dual_hom_dot {n : nat} (phi : fvec (R := R) n -> R) `{!IsModuleHom (R := R) phi}
    (v : fvec n) : phi v = dot (fun j => phi (fbasis n j)) v.
  Proof.
    exact (fvec_hom_ext n phi (dot (fun j => phi (fbasis n j))) (fun j => (dot_fbasis_r _ j)^) v).
  Qed.

  Theorem equiv_dual (n : nat) : fvec (R := R) n <~> dual_space n.
  Proof.
    snapply equiv_adjointify.
    - exact functional_of.
    - exact (fun phi j => phi.1 (fbasis n j)).
    - intros [phi hphi]. apply path_sigma_hprop, path_forall. intro v.
      exact (dual_hom_dot phi v)^.
    - intro a. apply path_forall. intro j. exact (dot_fbasis_r a j).
  Defined. (* computes: equiv_dual_apply is idpath *)

  Example equiv_dual_apply {n : nat} (a : fvec (R := R) n) : (equiv_dual n a).1 = dot a
    := idpath.

  (** * 2. The dual basis *)

  (** The [i]-th dual functional of the columns of [V], for [W] the
      inverse of [V]: the [i]-th entry of [W v]. *)
  Definition dual_basis {n : nat} (W : matrix (R := R) n n) (i : Fin n) : fvec (R := R) n -> R
    := fun v => matrix_apply W v i.

  Example dual_basis_at {n : nat} (W : matrix (R := R) n n) (i : Fin n) (v : fvec n)
    : dual_basis W i v = matrix_apply W v i := idpath.

  Global Instance ismodulehom_dual_basis {n : nat} (W : matrix (R := R) n n) (i : Fin n)
    : IsModuleHom (R := R) (dual_basis W i).
  Proof.
    snapply Build_IsModuleHom.
    - intros u u'. exact (ap10 (modulehom_plus (matrix_apply W) u u') i).
    - intros r u. exact (ap10 (modulehom_scalar (matrix_apply W) r u) i).
  Qed.

  (** Axler 3.112. *)
  Lemma dual_basis_kronecker {n : nat} (V W : matrix (R := R) n n) (p : matrix_inverse V W)
    (i j : Fin n) : dual_basis W i (matrix_col V j) = kronecker n i j.
  Proof. exact (ap10 (ap10 (snd p) i) j). Qed.

  Lemma matrix_apply_inverse {n : nat} (V W : matrix (R := R) n n) (p : matrix_inverse V W)
    (v : fvec n) : v = matrix_apply V (matrix_apply W v).
  Proof.
    exact ((matrix_apply_identity v)^ @ ap (fun B => matrix_apply B v) (fst p)^
      @ matrix_apply_mult V W v).
  Qed.

  (** Axler 3.114: the dual basis gives the coefficients of [v] in the
      columns of [V]. *)
  Theorem dual_basis_coefficients {n : nat} (V W : matrix (R := R) n n)
    (p : matrix_inverse V W) (v : fvec n)
    : v = fvec_rec n (matrix_col V) (fun i => dual_basis W i v).
  Proof. exact (matrix_apply_inverse V W p v @ matrix_apply_columns V _). Qed.

  Lemma matrix_apply_fbasis {m n : nat} (A : matrix (R := R) m n) (j : Fin n)
    : matrix_apply A (fbasis n j) = matrix_col A j.
  Proof. apply path_forall; intro i. exact (dot_fbasis_r (A i) j). Qed.

  (** Axler 3.116, spanning: a functional is the combination of the
      dual basis weighted by its values on the columns. *)
  Theorem dual_basis_expand {n : nat} (V W : matrix (R := R) n n) (p : matrix_inverse V W)
    (phi : fvec (R := R) n -> R) `{!IsModuleHom (R := R) phi} (v : fvec n)
    : phi v = sum_fin n (fun i => phi (matrix_col V i) * dual_basis W i v).
  Proof.
    refine (ap phi (matrix_apply_inverse V W p v) @ _).
    refine (dual_hom_dot (phi o matrix_apply V) (matrix_apply W v) @ _).
    apply sum_fin_ext; intro i. exact (ap (fun u => phi u * _) (matrix_apply_fbasis V i)).
  Qed.

  (** Axler 3.116, independence. *)
  Theorem dual_basis_indep {n : nat} (V W : matrix (R := R) n n) (p : matrix_inverse V W)
    (c : fvec n) (z : forall v, sum_fin n (fun i => c i * dual_basis W i v) = 0) : c = 0.
  Proof.
    apply path_forall; intro j.
    refine ((sum_kronecker n c j)^ @ _ @ z (matrix_col V j)).
    apply sum_fin_ext; intro i.
    exact (ap (mult (c i)) (kronecker_symm n j i @ (dual_basis_kronecker V W p i j)^)).
  Qed.

  (** * 3. The dual map *)

  (** Axler 3.118: [A′ φ = φ ∘ A]. *)
  Definition dual_map {m n : nat} (A : matrix (R := R) m n) (phi : fvec (R := R) m -> R)
    : fvec (R := R) n -> R
    := fun v => phi (matrix_apply A v).

  Example dual_map_at {m n : nat} (A : matrix (R := R) m n) (phi : fvec m -> R) (v : fvec n)
    : dual_map A phi v = phi (matrix_apply A v) := idpath.

  Global Instance ismodulehom_dual_map {m n : nat} (A : matrix (R := R) m n)
    (phi : fvec (R := R) m -> R) `{!IsModuleHom (R := R) phi}
    : IsModuleHom (R := R) (dual_map A phi).
  Proof. exact (ismodulehom_compose (matrix_apply A) phi). Qed.

  (** Axler 3.132: through [equiv_dual], the dual map is the transpose. *)
  Theorem dual_map_transpose {m n : nat} (A : matrix (R := R) m n) (w : fvec m)
    : dual_map A (dot w) = dot (matrix_apply (matrix_transpose A) w).
  Proof. apply path_forall; intro v. exact (dot_transpose_apply A w v)^. Qed.

  (** * 4. The double dual *)

  Global Instance ismodulehom_sum_fin {n : nat} (k : nat) (f : Fin k -> fvec (R := R) n -> R)
    (hf : forall j, IsModuleHom (R := R) (f j))
    : IsModuleHom (R := R) (fun v => sum_fin k (fun j => f j v)).
  Proof.
    snapply Build_IsModuleHom.
    - intros u u'.
      exact (sum_fin_ext k _ _ (fun j => modulehom_plus (f j) u u') @ sum_fin_plus k _ _).
    - intros r u.
      exact (sum_fin_ext k _ _ (fun j => modulehom_scalar (f j) r u) @ (sum_fin_mult_l r k _)^).
  Qed.

  Section DoubleDual.

    Context {n : nat} (Psi : (fvec (R := R) n -> R) -> R)
      (hplus : forall phi psi, IsModuleHom (R := R) phi -> IsModuleHom (R := R) psi
               -> Psi (fun v => phi v + psi v) = Psi phi + Psi psi)
      (hscal : forall r phi, IsModuleHom (R := R) phi -> Psi (fun v => r * phi v) = r * Psi phi).

    Lemma double_dual_sum (k : nat) (f : Fin k -> fvec (R := R) n -> R)
      (hf : forall j, IsModuleHom (R := R) (f j))
      : Psi (fun v => sum_fin k (fun j => f j v)) = sum_fin k (fun j => Psi (f j)).
    Proof.
      induction k as [|k IH].
      - refine (_ @ hscal 0 (dot 0) _ @ ring_mult_0_l _).
        apply ap, path_forall; intro v. exact (ring_mult_0_l _)^.
      - exact (hplus _ _ (ismodulehom_sum_fin k _ (fun j => hf (inl j))) (hf (inr tt))
          @ ap (fun s => s + _) (IH _ (fun j => hf (inl j)))).
    Qed.

    (** [Ψ] is evaluation at the vector of its values on the
        coordinate functionals. *)
    Lemma double_dual_eval (phi : fvec (R := R) n -> R) `{!IsModuleHom (R := R) phi}
      : Psi phi = phi (fun j => Psi (dot (fbasis n j))).
    Proof.
      transitivity (Psi (fun v => sum_fin n (fun j => phi (fbasis n j) * dot (fbasis n j) v))).
      - apply ap, path_forall; intro v. refine (dual_hom_dot phi v @ _).
        apply sum_fin_ext; intro j. exact (ap (mult _) (dot_comm _ _ @ dot_fbasis_r v j)^).
      - refine (double_dual_sum n _ (fun j => _) @ _ @ (dual_hom_dot phi _)^).
        apply sum_fin_ext; intro j. exact (hscal _ _ _).
    Qed.

    (** Axler, Exercise 3F.32: [Λ : V → V″] is an isomorphism. *)
    Theorem double_dual
      : Contr {v : fvec n & forall phi, IsModuleHom (R := R) phi -> Psi phi = phi v}.
    Proof.
      snapply Build_Contr.
      - exact (_; fun phi h => double_dual_eval phi).
      - intros [v h]. apply path_sigma_hprop, path_forall; intro j.
        exact (h _ _ @ dot_comm _ _ @ dot_fbasis_r v j).
    Defined. (* data: the centre is the vector *)

  End DoubleDual.

End Dual.

(** * 5. Over the two-element field *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool
    iscommutativering_bool.

  (** The second dual functional of the standard basis reads off the
      second entry. *)
  Example dual_basis_bool
    : dual_basis (identity_matrix 2) (inr tt) (fun i => match i with inl _ => false | inr _ => true end)
      = true := idpath.

  (** The dual map of the ones matrix on [dot (1, 1)] at [(0, 1)]:
      [(1, 1) · (1, 1) = 0] in [F₂]. *)
  Example dual_map_bool
    : dual_map (m := 2) (n := 2) (fun _ _ => true) (dot (fun _ => true)) (fbasis 2 (inr tt))
      = false := idpath.

  Example functional_of_bool
    : (functional_of (n := 2) (fun _ => true)).1 (fbasis 2 (inr tt)) = true := idpath.

End Bool.
