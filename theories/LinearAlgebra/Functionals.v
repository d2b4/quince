(** The dual of a module over a commutative ring: the linear
    functionals on [M], themselves a module [M′] under the pointwise
    operations, as a submodule of the functions [M -> R]. The dual map
    [T′ φ = φ ∘ T] of a linear [T] is linear, and the evaluation map
    [Λ : M -> M″], [(Λ v) φ = φ v], is linear and natural:
    [T″ ∘ Λ = Λ ∘ T]. Dual for [Rⁿ] gives the carrier, with the
    dual basis and the transpose; [dual_space n] is [functionals (fvec n)]
    by definition, and DualDimension computes its dimension.

    Original, following Axler, Linear Algebra Done Right, 4th ed.
    (2024): 3.110 (p. 105), the dual space, here of any module; 3.118
    (p. 107), the dual map and its linearity; exercise 3F.32 (p. 118),
    (a) and (b), with [T] any linear map [M -> N] where Axler takes an
    operator on [V]. Part (c) for [Rⁿ] is DoubleDual's [double_dual].

    Contents:
    1. The module of functionals
    2. The dual map
    3. The double dual map
    4. Over the two-element field

    Layer: LinearAlgebra.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Group Ring.
From Quince.Algebra Require Import Subgroup Module ModuleHom Submodule FreeModule.
From Quince.LinearAlgebra Require Import LinearMap.

Local Open Scope hierarchy_scope.

Section Functionals.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  (** * 1. The module of functionals *)

  Section OnModule.

  Context (M : Type) `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}.

  Local Instance plus_fun : Plus (M -> R) := plus_pointwise M.
  Local Instance zero_fun : Zero (M -> R) := zero_pointwise M.
  Local Instance neg_fun : Neg (M -> R) := neg_pointwise M.
  Local Instance scalar_fun : Scalar R (M -> R) := scalar_pointwise (R := R) M.

  (** Axler's [V′ = L(V, F)] (3.110). *)
  Definition functionals : Type := {phi : M -> R & IsModuleHom (R := R) phi}.

  Global Instance issubmodule_functionals
    : IsSubmodule (R := R) (M := M -> R) (fun phi => IsModuleHom (R := R) phi).
  Proof.
    snapply Build_IsSubmodule; [snapply Build_IsSubgroup |].
    - intro phi; exact _.
    - snapply Build_IsModuleHom.
      + intros m m'. exact (monoid_unit_l (op := plus) 0)^.
      + intros r m. exact (ring_mult_0_r r)^.
    - intros phi psi hp hq. cbn in hp, hq. snapply Build_IsModuleHom.
      + intros m m'. exact (ap011 plus (modulehom_plus phi m m') (modulehom_plus psi m m')
          @ abgroup_interchange (op := plus) _ _ _ _).
      + intros r m. exact (ap011 plus (modulehom_scalar phi r m) (modulehom_scalar psi r m)
          @ (ring_distr_l r _ _)^).
    - intros phi hp. cbn in hp. snapply Build_IsModuleHom.
      + intros m m'. exact (ap neg (modulehom_plus phi m m') @ abgroup_inv_op (op := plus) _ _).
      + intros r m. exact (ap neg (modulehom_scalar phi r m) @ (ring_neg_mult_r r _)^).
    - intros r phi hp. cbn in hp. snapply Build_IsModuleHom.
      + intros m m'. exact (ap (mult r) (modulehom_plus phi m m') @ ring_distr_l r _ _).
      + intros s m. exact (ap (mult r) (modulehom_scalar phi s m) @ sg_assoc (op := mult) r s _
          @ ap (fun t => t * _) (cring_mult_comm r s) @ (sg_assoc (op := mult) s r _)^).
  Qed.

  Local Instance isleftmodule_fun : IsLeftModule R (M -> R) := isleftmodule_pointwise M.

  (** The operations are pointwise, so they compute. *)
  Global Instance plus_functionals : Plus functionals
    := plus_submodule (R := R) (M := M -> R) _.
  Global Instance zero_functionals : Zero functionals
    := zero_submodule (R := R) (M := M -> R) _.
  Global Instance neg_functionals : Neg functionals
    := neg_submodule (R := R) (M := M -> R) _.
  Global Instance scalar_functionals : Scalar R functionals
    := scalar_submodule (R := R) (M := M -> R) _.

  Global Instance isleftmodule_functionals : IsLeftModule R functionals
    := isleftmodule_submodule (M := M -> R) _.

  Example plus_functionals_at (phi psi : functionals) (m : M)
    : (phi + psi).1 m = phi.1 m + psi.1 m := idpath.

  Example scalar_functionals_at (r : R) (phi : functionals) (m : M)
    : (scalar r phi).1 m = r * phi.1 m := idpath.

  Example zero_functionals_at (m : M) : (0 : functionals).1 m = 0 := idpath.

  Example neg_functionals_at (phi : functionals) (m : M) : (- phi).1 m = - phi.1 m := idpath.

  (** Functionals with the same values are equal. *)
  Lemma path_functionals (phi psi : functionals) (h : forall m, phi.1 m = psi.1 m) : phi = psi.
  Proof. apply path_sigma_hprop, path_forall. exact h. Qed.

  End OnModule.

  Section Maps.

  Context {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}.

  (** * 2. The dual map *)

  (** Axler 3.118: [T′ φ = φ ∘ T]. *)
  Definition dual_hom (T : M -> N) `{!IsModuleHom (R := R) T}
    : functionals N -> functionals M
    := fun psi => (fun m => psi.1 (T m); ismodulehom_compose (IsModuleHom1 := psi.2) T psi.1).

  Example dual_hom_at (T : M -> N) `{!IsModuleHom (R := R) T} (psi : functionals N) (m : M)
    : (dual_hom T psi).1 m = psi.1 (T m) := idpath.

  (** Axler 3.118: the dual map is linear. *)
  Global Instance ismodulehom_dual_hom (T : M -> N) `{!IsModuleHom (R := R) T}
    : IsModuleHom (R := R) (dual_hom T).
  Proof.
    snapply Build_IsModuleHom.
    - intros psi psi'. apply path_functionals. intro m. reflexivity.
    - intros r psi. apply path_functionals. intro m. reflexivity.
  Qed.

  End Maps.

  Section Composite.

  Context {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}
    {L : Type} `{Plus L, Zero L, Neg L, Scalar R L} `{!IsLeftModule R L}.

  (** The dual of a composite is the composite of the duals, reversed. *)
  Lemma dual_hom_compose (T : M -> N) `{!IsModuleHom (R := R) T} (S : N -> L) `{!IsModuleHom (R := R) S}
    (chi : functionals L)
    : dual_hom (fun m => S (T m)) chi = dual_hom T (dual_hom S chi).
  Proof. apply path_functionals. intro m. reflexivity. Qed.

  End Composite.

  (** * 3. The double dual map *)

  Section DoubleDualMap.

  Context {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}.

  (** Exercise 3F.32's [Λ]: [(Λ v) φ = φ v]. *)
  Definition evaluation_map (v : M) : functionals (functionals M).
  Proof.
    refine (fun phi => phi.1 v; _).
    snapply Build_IsModuleHom.
    - intros phi psi. reflexivity.
    - intros r phi. reflexivity.
  Defined. (* data: its first component is computed with *)

  Example evaluation_map_at (v : M) (phi : functionals M)
    : (evaluation_map v).1 phi = phi.1 v := idpath.

  (** Exercise 3F.32(a): [Λ] is linear. *)
  Global Instance ismodulehom_evaluation_map : IsModuleHom (R := R) evaluation_map.
  Proof.
    snapply Build_IsModuleHom.
    - intros v v'. apply path_functionals. intro phi.
      exact (modulehom_plus (R := R) (IsModuleHom := phi.2) phi.1 v v').
    - intros r v. apply path_functionals. intro phi.
      exact (modulehom_scalar (IsModuleHom := phi.2) phi.1 r v).
  Qed.

  End DoubleDualMap.

  Section Naturality.

  Context {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}.

  (** Exercise 3F.32(b), for any linear [T : M -> N] where Axler takes
      an operator: [T″ ∘ Λ = Λ ∘ T]. *)
  Theorem evaluation_map_natural (T : M -> N) `{!IsModuleHom (R := R) T} (v : M)
    : dual_hom (dual_hom T) (evaluation_map v) = evaluation_map (T v).
  Proof. apply path_functionals. intro psi. reflexivity. Qed.

  End Naturality.

End Functionals.

(** * 4. Over the two-element field *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool
    iscommutativering_bool.

  Context `{Funext}.

  (** The identity, a functional on [F₂]. *)
  Local Definition id_bool : functionals (R := Bool) Bool := (idmap; ismodulehom_idmap).

  (** [Λ 1] at the identity is [1]. *)
  Example evaluation_map_bool : (evaluation_map (R := Bool) true).1 id_bool = true := idpath.

  (** The sum of the identity with itself is zero in [F₂]. *)
  Example plus_functionals_bool : (id_bool + id_bool).1 true = false := idpath.

  (** The dual of the identity map fixes the identity functional. *)
  Example dual_hom_bool : (dual_hom (R := Bool) (M := Bool) idmap id_bool).1 true = true
    := idpath.

End Bool.
