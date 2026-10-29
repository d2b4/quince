(** The double dual of [Rⁿ] over a commutative ring. A map [Ψ] on
    functionals that is additive and homogeneous on linear ones is
    evaluation at exactly one vector, the vector of its values on the
    coordinate functionals. The dual space is a carrier only, so the
    double dual is stated through [Ψ]'s linearity on linear
    functionals.

    Original over section 11's Dual and DotProduct, by the route of
    docs/hints/11-linear-algebra.md (dual spaces, step 4); the
    statement is Axler, Linear Algebra Done Right, 4th ed. (2024),
    Exercise 3F.32 (p. 118), whose proof is not followed.

    Contents:
    1. Sums of linear functionals
    2. The double dual
    3. Over the two-element field

    Layer: LinearAlgebra.
    Dependencies: Dual, DotProduct, VectorSpace; Algebra Module,
    ModuleHom, FreeModule, FreeModuleRec; Combinatorics ListSum,
    FiniteSum, FiniteSumRing; Hierarchy Operations, Notations, Monoid,
    Ring, FinSets; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import Module ModuleHom FreeModule FreeModuleRec.
From Quince.LinearAlgebra Require Import VectorSpace DotProduct Dual.

Local Open Scope hierarchy_scope.

Section DoubleDual.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  (** * 1. Sums of linear functionals *)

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

  (** * 2. The double dual *)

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

  (** [Ψ] is evaluation at the vector of its values on the coordinate
      functionals. *)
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

(** * 3. Over the two-element field *)

Section Bool.

  Context `{Funext}.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool
    iscommutativering_bool.

  (** Evaluation at [(0, 1)] is the double dual of [(0, 1)]: the
      centre's second entry is [1]. *)
  Example double_dual_bool
    : (@center _ (double_dual (n := 2)
         (fun phi => phi (fun i => match i with inl _ => false | inr _ => true end))
         (fun _ _ _ _ => idpath) (fun _ _ _ => idpath))).1 (inr tt)
      = true := idpath.

End Bool.
