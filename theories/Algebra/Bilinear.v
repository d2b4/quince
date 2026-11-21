(** Bilinear maps between modules. A map [f : M -> N -> P] of left
    modules over a ring [R] is bilinear ([IsBilinear f]) when it is
    additive and commutes with the scalar action in each argument, a
    proposition of [f] (by function extensionality); so
    each [f u] and each [fun u => f u w] is a homomorphism, and [f]
    vanishes when either argument is zero. Bilinearity is kept by a
    homomorphism after [f] and by homomorphisms before either argument.
    Over a commutative ring, its multiplication and the scalar action on
    a module are bilinear. A bilinear form of section 12 is the case
    [M = N] and [P = R].

    Original; Mathlib [LinearMap.mk₂] and [LinearMap.BilinMap]
    ([LinearAlgebra.BilinearMap] at 56a00585) read for the statement
    shapes, there stated as linear maps into linear maps, [BilinMap]
    with both arguments in one module; Coq-HoTT's [istrunc_isbiadditive]
    (Algebra.AbGroups.TensorProduct, at fd312335) states for biadditive
    maps of abelian groups what [ishprop_isbilinear] states here, which
    is proved directly.

    Contents:
    1. Bilinear maps
    2. Composites
    3. Examples

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import Module ModuleHom.

Local Open Scope hierarchy_scope.

(** * 1. Bilinear maps *)

Class IsBilinear {R M N P : Type} `{Plus M, Scalar R M} `{Plus N, Scalar R N} `{Plus P, Scalar R P}
  (f : M -> N -> P) := {
  bilinear_plus_l : forall (u v : M) (w : N), f (u + v) w = f u w + f v w ;
  bilinear_scalar_l : forall (r : R) (u : M) (w : N), f (scalar r u) w = scalar r (f u w) ;
  bilinear_plus_r : forall (u : M) (v w : N), f u (v + w) = f u v + f u w ;
  bilinear_scalar_r : forall (r : R) (u : M) (w : N), f u (scalar r w) = scalar r (f u w) }.

Arguments bilinear_plus_l {R M N P _ _ _ _ _ _} f {_} u v w.
Arguments bilinear_scalar_l {R M N P _ _ _ _ _ _} f {_} r u w.
Arguments bilinear_plus_r {R M N P _ _ _ _ _ _} f {_} u v w.
Arguments bilinear_scalar_r {R M N P _ _ _ _ _ _} f {_} r u w.

(** Being bilinear is a proposition. *)
Section IsBilinearProp.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}
    {P : Type} `{Plus P, Zero P, Neg P, Scalar R P} `{!IsLeftModule R P}.

  Global Instance ishprop_isbilinear (f : M -> N -> P) : IsHProp (IsBilinear (R := R) f).
  Proof.
    apply hprop_allpath. intros [a b c d] [a' b' c' d'].
    destruct (path_ishprop a a'), (path_ishprop b b'), (path_ishprop c c'), (path_ishprop d d').
    reflexivity.
  Qed.
End IsBilinearProp.

Section Bilinear.

  Context {R : Type} `{IsRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}
    {P : Type} `{Plus P, Zero P, Neg P, Scalar R P} `{!IsLeftModule R P}
    (f : M -> N -> P) `{!IsBilinear (R := R) f}.

  Global Instance ismodulehom_bilinear_r (u : M) : IsModuleHom (R := R) (f u).
  Proof. constructor; [exact (bilinear_plus_r f u) | exact (fun r w => bilinear_scalar_r f r u w)]. Qed.

  Global Instance ismodulehom_bilinear_l (w : N) : IsModuleHom (R := R) (fun u => f u w).
  Proof. constructor; [exact (fun u v => bilinear_plus_l f u v w) | exact (fun r u => bilinear_scalar_l f r u w)]. Qed.

  Lemma bilinear_zero_l (w : N) : f 0 w = 0.
  Proof. exact (modulehom_zero (R := R) (fun u => f u w)). Qed.

  Lemma bilinear_zero_r (u : M) : f u 0 = 0.
  Proof. exact (modulehom_zero (R := R) (f u)). Qed.

  Lemma bilinear_neg_l (u : M) (w : N) : f (- u) w = - f u w.
  Proof. exact (modulehom_neg (R := R) (fun u => f u w) u). Qed.

  Lemma bilinear_neg_r (u : M) (w : N) : f u (- w) = - f u w.
  Proof. exact (modulehom_neg (R := R) (f u) w). Qed.

  (** * 2. Composites *)

  Context {L : Type} `{Plus L, Zero L, Neg L, Scalar R L} `{!IsLeftModule R L}.

  Global Instance isbilinear_compose_l (g : P -> L) `{!IsModuleHom (R := R) g}
    : IsBilinear (R := R) (fun u w => g (f u w)).
  Proof.
    constructor; intros.
    - rewrite (bilinear_plus_l f). exact (modulehom_plus g _ _).
    - rewrite (bilinear_scalar_l f). exact (modulehom_scalar g _ _).
    - rewrite (bilinear_plus_r f). exact (modulehom_plus g _ _).
    - rewrite (bilinear_scalar_r f). exact (modulehom_scalar g _ _).
  Qed.

  Global Instance isbilinear_compose_r {M' N' : Type} `{Plus M', Scalar R M'} `{Plus N', Scalar R N'}
    (h : M' -> M) (k : N' -> N) `{!IsModuleHom (R := R) h} `{!IsModuleHom (R := R) k}
    : IsBilinear (R := R) (fun u w => f (h u) (k w)).
  Proof.
    constructor; intros.
    - rewrite (modulehom_plus h). exact (bilinear_plus_l f _ _ _).
    - rewrite (modulehom_scalar h). exact (bilinear_scalar_l f _ _ _).
    - rewrite (modulehom_plus k). exact (bilinear_plus_r f _ _ _).
    - rewrite (modulehom_scalar k). exact (bilinear_scalar_r f _ _ _).
  Qed.
End Bilinear.

(** * 3. Examples *)

Section Examples.

  Context {R : Type} `{IsCommutativeRing R}.

  (** The multiplication of a commutative ring. *)
  Global Instance isbilinear_mult : IsBilinear (R := R) (M := R) (N := R) (P := R) mult.
  Proof.
    constructor; intros; unfold scalar, scalar_self.
    - exact (ring_distr_r _ _ _).
    - exact (sg_assoc _ _ _)^.
    - exact (ring_distr_l _ _ _).
    - rewrite !(sg_assoc (op := mult)), (cring_mult_comm u r). reflexivity.
  Qed.

  (** The scalar action on a module over a commutative ring. *)
  Global Instance isbilinear_scalar {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    : IsBilinear (R := R) (M := R) (N := M) (P := M) scalar.
  Proof.
    constructor; intros.
    - exact (scalar_plus_l _ _ _).
    - exact (scalar_mult _ _ _).
    - exact (scalar_plus_r _ _ _).
    - rewrite <- !scalar_mult, (cring_mult_comm u r). reflexivity.
  Qed.

  Example bilinear_mult_zero (u : R) : u * 0 = 0
    := bilinear_zero_r (R := R) (M := R) (N := R) (P := R) mult u.
End Examples.
