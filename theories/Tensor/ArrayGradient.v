(** Gradients with respect to an array. An array of shape [s] is
    flattened into a vector of [Rᵖ], [p] the size of [s], through the
    numbering of its indices in Tensor/Shape, and a vector unflattens
    back; the two are inverse. A map [f] from arrays of shape [s] to [R]
    has gradient [G] at [a], itself an array of shape [s], when the map
    [θ ↦ f (unflatten θ)] has the flattened [G] as gradient at the
    flattened [a]. Such a gradient is unique, and a gradient-descent
    step [θ - η g] on the flattened parameters is the step
    [a - η G] taken entrywise on the array.

    The gradient of [θ ↦ ℓ (M θ + c)], for [M] linear and [ℓ] with
    gradient [δ] at [M θ + c], has entry [δ · M eₖ] at [k], the
    vector-Jacobian product of Tensor/JacobianArray; this is how the
    gradient of a loss reaches the weights of a layer
    (Tensor/AffineLayer).

    Original; Selsam, Liang and Dill, "Developing bug-free machine
    learning systems with formal mathematics" (Certigrad), ICML 2017,
    PMLR 70, section 4.1, page 4, for tensors of a given shape with the
    gradient as an operation on them, and section 4.2, equation (3),
    page 5, for the gradient in a parameter, here an array. No backward
    pass and no expectation here; Tensor/AffineLayer reads a backward
    pass into such a gradient.

    Contents:
    1. Flattening an array
    2. Gradients with respect to an array
    3. The gradient through an affine map

    Layer: Tensor.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module ModuleHom FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import FrechetDerivative Gradient GradientProduct.
From Quince.Tensor Require Import Shape TensorArray JacobianArray.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Flattening an array *)

Definition array_flat {s : shape} (a : tensor_array (R := R) s) : fvec (R := R) (shape_size s)
  := fun k => a ((equiv_idx_fin s)^-1 k).

Definition array_unflat {s : shape} (theta : fvec (R := R) (shape_size s))
  : tensor_array (R := R) s
  := fun ix => theta (equiv_idx_fin s ix).

Example array_unflat_at {s : shape} (theta : fvec (R := R) (shape_size s)) (ix : idx s)
  : array_unflat theta ix = theta (equiv_idx_fin s ix)
  := idpath.

Example array_flat_at {s : shape} (a : tensor_array (R := R) s) (k : Fin (shape_size s))
  : array_flat a k = a ((equiv_idx_fin s)^-1 k)
  := idpath.

Section Flat.

  Context `{Funext}.

  Theorem array_unflat_flat {s : shape} (a : tensor_array (R := R) s)
    : array_unflat (array_flat a) = a.
  Proof. apply path_forall; intro ix. exact (ap a (eissect (equiv_idx_fin s) ix)). Qed.

  Theorem array_flat_unflat {s : shape} (theta : fvec (R := R) (shape_size s))
    : array_flat (array_unflat theta) = theta.
  Proof. apply path_forall; intro k. exact (ap theta (eisretr (equiv_idx_fin s) k)). Qed.

  (** * 2. Gradients with respect to an array *)

  Definition HasArrayGradientAt {s : shape} (f : tensor_array (R := R) s -> R)
    (a G : tensor_array (R := R) s) : Type
    := HasGradientAt (fun theta => f (array_unflat theta)) (array_flat a) (array_flat G).

  Theorem array_grad_unique {s : shape} (f : tensor_array (R := R) s -> R)
    (a G G' : tensor_array (R := R) s)
    (hG : HasArrayGradientAt f a G) (hG' : HasArrayGradientAt f a G')
    : G = G'.
  Proof.
    refine ((array_unflat_flat G)^ @ _ @ array_unflat_flat G').
    exact (ap array_unflat (grad_unique _ _ _ _ hG hG')).
  Qed.

  (** A gradient of the flattened map, read entrywise, is the gradient. *)
  Theorem array_grad_of_flat {s : shape} (f : tensor_array (R := R) s -> R)
    (a G : tensor_array (R := R) s) (g : fvec (R := R) (shape_size s))
    (hg : HasGradientAt (fun theta => f (array_unflat theta)) (array_flat a) g)
    (e : forall ix, g (equiv_idx_fin s ix) = G ix)
    : HasArrayGradientAt f a G.
  Proof.
    refine (grad_gradient_ext _ _ _ _ (fun k => _) hg).
    refine (ap g (eisretr (equiv_idx_fin s) k)^ @ e _).
  Qed.

  (** A descent step on the flattened parameters is the step taken
      entrywise on the array. *)
  Theorem array_descent_step {s : shape} (a G : tensor_array (R := R) s) (eta : R)
    : array_unflat (array_flat a - scalar eta (array_flat G))
      = (fun ix => a ix - eta * G ix).
  Proof.
    apply path_forall; intro ix.
    change (a ((equiv_idx_fin s)^-1 (equiv_idx_fin s ix))
            - eta * G ((equiv_idx_fin s)^-1 (equiv_idx_fin s ix))
            = a ix - eta * G ix).
    rewrite eissect. reflexivity.
  Qed.

  (** * 3. The gradient through an affine map *)

  (** [∇(θ ↦ ℓ (M θ + c))] has entry [δ · M eₖ] at [k]. *)
  Theorem grad_compose_affine {p m : nat} (M : fvec (R := R) p -> fvec (R := R) m)
    `{!IsModuleHom (R := R) M} (c : fvec m) (l : fvec m -> R) (theta : fvec p) (delta : fvec m)
    (hl : HasGradientAt l (M theta + c) delta)
    : HasGradientAt (fun t => l (M t + c)) theta (fun k => dot delta (M (fbasis p k))).
  Proof.
    assert (hM : HasDerivativeAt (fun t => M t + c) theta M).
    { refine (transport (HasDerivativeAt _ theta) _
                (deriv_plus _ _ theta _ _ (deriv_linear M theta) (deriv_const c theta))).
      apply path_forall; intro v; apply path_forall; intro i.
      change (M v i + 0 = M v i). cring_paths. }
    exact (grad_compose_vjp _ l theta M delta hM hl).
  Qed.

End Flat.

End Classical.
