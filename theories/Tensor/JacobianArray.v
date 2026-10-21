(** The Jacobian of a map [Rⁿ → Rᵐ] as an array of shape [[m; n]], and
    the chain rule as a contraction. The Jacobian array of a linear map
    [L] has the entry [L eⱼ i] at [(i, j)]; when [L] is the derivative of
    [f] at [x] (Analysis/FrechetDerivative) the entries are the partial
    derivatives of [f], and an array of partial derivatives is the
    Jacobian array. Two contractions act with a Jacobian [J]: the
    Jacobian-vector product [Jᵢⱼ vⱼ], which is the derivative applied to
    [v] (forward mode), and the vector-Jacobian product [wᵢ Jᵢⱼ], which
    is the transpose applied to [w] and satisfies
    [w · (L v) = (wᵀ J) · v] (reverse mode). The chain rule of
    Analysis/VecChainRule becomes [J_{g ∘ f} = J_g J_f], the contraction
    of the middle indices of [J_g ⊗ J_f]; so the partial derivatives of
    [g ∘ f] are [∂ₖ gᵢ ∂ⱼ fₖ], vector-Jacobian products compose in the
    reverse order, and the gradient of [h ∘ f] is the vector-Jacobian
    product of the gradient of [h] with the Jacobian of [f], which is
    back-propagation through one layer.

    Original; Spivak, *Calculus on Manifolds*, chapter 2, for the
    statements; the Jacobian-vector and vector-Jacobian products of
    reverse-mode differentiation for their shapes.

    Contents:
    1. The Jacobian array
    2. Jacobian-vector and vector-Jacobian products
    3. The chain rule as a contraction
    4. Gradients and back-propagation

    Layer: Tensor.
    Dependencies: Contraction, TensorArray, Shape; Analysis Gradient,
    VecChainRule, DirectionalDerivative, FrechetDerivative, Derivatives;
    LinearAlgebra LinearMap, DotProduct; Algebra CRingTactic,
    CRingNormal, MatrixTranspose, MatrixRing, Matrix, FreeModule,
    ModuleHom, Module; Combinatorics ListSum, FiniteSum, FiniteSumRing;
    Reals Axioms, Ring; Hierarchy Operations, Notations, Monoid, Ring,
    Field, OrderedRing, OrderedField; HoTT Basics, Types,
    Spaces.List.Core, Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field OrderedRing OrderedField.
From Quince.Reals Require Import Axioms Ring.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import CRingNormal CRingTactic Module ModuleHom FreeModule Matrix
  MatrixRing MatrixTranspose.
From Quince.LinearAlgebra Require Import DotProduct LinearMap.
From Quince.Analysis Require Import Derivatives FrechetDerivative DirectionalDerivative
  VecChainRule Gradient.
From Quince.Tensor Require Import Shape TensorArray Contraction.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The Jacobian array *)

(** The array [Jᵢⱼ = L eⱼ i] of a map [L : Rⁿ → Rᵐ]. *)
Definition jacobian_array {n m : nat} (L : fvec (R := R) n -> fvec (R := R) m)
  : tensor_array (R := R) (m :: n :: nil)
  := array_of_matrix (matrix_of_hom L).

Example jacobian_array_at {n m : nat} (L : fvec (R := R) n -> fvec (R := R) m) (i : Fin m)
  (j : Fin n)
  : jacobian_array L (i, (j, tt)) = L (fbasis n j) i
  := idpath.

(** * 2. Jacobian-vector and vector-Jacobian products *)

(** [(J v)ᵢ = Jᵢⱼ vⱼ], contracting the last two indices of [J ⊗ v]. *)
Definition array_jvp {m n : nat} (J : tensor_array (R := R) (m :: n :: nil))
  (v : tensor_array (R := R) (n :: nil)) : tensor_array (R := R) (m :: nil)
  := array_contract_at n nil (m :: nil) (array_outer J v).

(** [(wᵀ J)ⱼ = wᵢ Jᵢⱼ], contracting the first two indices of [w ⊗ J]. *)
Definition array_vjp {m n : nat} (w : tensor_array (R := R) (m :: nil))
  (J : tensor_array (R := R) (m :: n :: nil)) : tensor_array (R := R) (n :: nil)
  := array_contract_at m (n :: nil) nil (array_outer w J).

Example array_jvp_at {m n : nat} (J : tensor_array (R := R) (m :: n :: nil))
  (v : tensor_array (R := R) (n :: nil)) (i : Fin m)
  : array_jvp J v (i, tt) = sum_fin n (fun j => J (i, (j, tt)) * v (j, tt))
  := idpath.

Example array_vjp_at {m n : nat} (w : tensor_array (R := R) (m :: nil))
  (J : tensor_array (R := R) (m :: n :: nil)) (j : Fin n)
  : array_vjp w J (j, tt) = sum_fin m (fun i => w (i, tt) * J (i, (j, tt)))
  := idpath.

Section Jacobian.

  Context `{Funext}.

  (** ** The entries of the Jacobian array are the partial derivatives *)

  Theorem jacobian_array_partial {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m)
    (x : fvec n) (L : fvec n -> fvec m) (hf : HasDerivativeAt f x L) (i : Fin m) (j : Fin n)
    : partial f x j i (jacobian_array L (i, (j, tt))).
  Proof. exact (deriv_partial f x L hf j i). Qed.

  (** An array of partial derivatives is the Jacobian array. *)
  Theorem jacobian_array_unique {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m)
    (x : fvec n) (L : fvec n -> fvec m) (hf : HasDerivativeAt f x L)
    (J : tensor_array (R := R) (m :: n :: nil)) (hJ : forall i j, partial f x j i (J (i, (j, tt))))
    : J = jacobian_array L.
  Proof.
    apply path_forall; intros [i [j []]].
    exact (uniqueness_limite _ 0 _ _ (hJ i j) (jacobian_array_partial f x L hf i j)).
  Qed.

  (** * 2. The derivative is the Jacobian-vector product *)

  Theorem deriv_jvp {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
    (L : fvec n -> fvec m) (hf : HasDerivativeAt f x L) (v : fvec n)
    : L v = fvec_of_array (array_jvp (jacobian_array L) (array_of_fvec v)).
  Proof.
    pose proof (fst hf). change (L v = matrix_apply (matrix_of_hom L) v).
    exact (matrix_of_hom_apply L v).
  Qed.

  (** The vector-Jacobian product is the transpose applied to [w]. *)
  Theorem array_vjp_transpose {m n : nat} (w : fvec (R := R) m)
    (J : tensor_array (R := R) (m :: n :: nil))
    : fvec_of_array (array_vjp (array_of_fvec w) J)
      = matrix_apply (matrix_transpose (matrix_of_array J)) w.
  Proof.
    apply path_forall; intro j. apply sum_fin_ext; intro i. exact (cring_mult_comm _ _).
  Qed.

  (** [w · (J v) = (wᵀ J) · v]. *)
  Theorem dot_array_vjp {m n : nat} (J : tensor_array (R := R) (m :: n :: nil))
    (v : fvec (R := R) n) (w : fvec (R := R) m)
    : dot w (fvec_of_array (array_jvp J (array_of_fvec v)))
      = dot (fvec_of_array (array_vjp (array_of_fvec w) J)) v.
  Proof.
    rewrite array_vjp_transpose, (dot_comm _ v).
    refine (dot_comm _ _ @ _). exact (dot_matrix_apply (matrix_of_array J) v w).
  Qed.

  (** * 3. The chain rule as a contraction *)

  (** [J_{M ∘ L} = J_M J_L]: the contraction of the middle indices of
      [J_M ⊗ J_L]. *)
  Theorem jacobian_array_compose {n m k : nat} (L : fvec (R := R) n -> fvec (R := R) m)
    (M : fvec (R := R) m -> fvec (R := R) k) `{!IsModuleHom (R := R) M}
    : jacobian_array (fun v => M (L v))
      = array_contract_at m (n :: nil) (k :: nil) (array_outer (jacobian_array M) (jacobian_array L)).
  Proof.
    apply path_forall; intros [i [j []]].
    exact (ap (fun A => A i j) (matrix_of_hom_compose M L)).
  Qed.

  (** The partial derivatives of [g ∘ f] are [∂ₖ gᵢ ∂ⱼ fₖ]. *)
  Theorem partial_compose_contract {n m k : nat} (f : fvec (R := R) n -> fvec (R := R) m)
    (g : fvec (R := R) m -> fvec (R := R) k) (x : fvec n)
    (L : fvec (R := R) n -> fvec (R := R) m) (M : fvec (R := R) m -> fvec (R := R) k)
    (hf : HasDerivativeAt f x L) (hg : HasDerivativeAt g (f x) M)
    (Jf : tensor_array (R := R) (m :: n :: nil)) (Jg : tensor_array (R := R) (k :: m :: nil))
    (hJf : forall i j, partial f x j i (Jf (i, (j, tt))))
    (hJg : forall i j, partial g (f x) j i (Jg (i, (j, tt))))
    (i : Fin k) (j : Fin n)
    : partial (fun y => g (f y)) x j i
        (array_contract_at m (n :: nil) (k :: nil) (array_outer Jg Jf) (i, (j, tt))).
  Proof.
    rewrite (jacobian_array_unique f x L hf Jf hJf), (jacobian_array_unique g (f x) M hg Jg hJg).
    pose proof (fst hg).
    rewrite <- (jacobian_array_compose L M).
    exact (jacobian_array_partial _ x _ (deriv_compose f g x L M hf hg) i j).
  Qed.

  (** Vector-Jacobian products compose in the reverse order:
      [wᵀ (A B) = (wᵀ A) B]. *)
  Theorem array_vjp_compose {k m n : nat} (w : tensor_array (R := R) (k :: nil))
    (A : tensor_array (R := R) (k :: m :: nil)) (B : tensor_array (R := R) (m :: n :: nil))
    : array_vjp w (array_contract_at m (n :: nil) (k :: nil) (array_outer A B))
      = array_vjp (array_vjp w A) B.
  Proof.
    apply path_forall; intros [j []].
    change (sum_fin k (fun i => w (i, tt) * sum_fin m (fun l => A (i, (l, tt)) * B (l, (j, tt))))
            = sum_fin m (fun l => sum_fin k (fun i => w (i, tt) * A (i, (l, tt))) * B (l, (j, tt)))).
    refine (sum_fin_ext k _ _ (fun i => sum_fin_mult_l _ m _) @ _).
    refine (sum_fin_swap k m _ @ _).
    refine (sum_fin_ext m _ _ (fun l => _ @ (sum_fin_mult_r _ k _)^)).
    apply sum_fin_ext; intro i. cring_paths.
  Qed.

  (** * 4. Gradients and back-propagation *)

  (** The Jacobian array of [v ↦ g · v] is the row [g]. *)
  Theorem jacobian_array_grad_map {n : nat} (g : fvec (R := R) n) (j : Fin n)
    : jacobian_array (grad_map g) (fin_last, (j, tt)) = g j.
  Proof. exact (dot_fbasis_r g j). Qed.

  (** Back-propagation through [f]: the gradient of [h ∘ f] at [x] is
      the vector-Jacobian product of the gradient of [h] at [f x] with
      the Jacobian of [f] at [x]. *)
  Theorem grad_compose_vjp {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m)
    (h : fvec (R := R) m -> R) (x : fvec n) (L : fvec n -> fvec m) (g : fvec m)
    (hf : HasDerivativeAt f x L) (hh : HasGradientAt h (f x) g)
    : HasGradientAt (fun y => h (f y)) x
        (fvec_of_array (array_vjp (array_of_fvec g) (jacobian_array L))).
  Proof.
    pose proof (deriv_compose f (as_vec1 h) x L (grad_map g) hf hh) as hc.
    refine (transport (HasDerivativeAt _ x) _ hc).
    apply path_forall; intro v; apply path_forall; intro t.
    change (dot g (L v) = dot (fvec_of_array (array_vjp (array_of_fvec g) (jacobian_array L))) v).
    rewrite (deriv_jvp f x L hf v). exact (dot_array_vjp _ v g).
  Qed.

End Jacobian.
