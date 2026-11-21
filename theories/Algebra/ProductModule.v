(** The product of two left modules over one ring. Addition, zero and
    negation on pairs are Algebra/ProductRing's instances, which ask for
    nothing beyond the operations, and the scalar acts in each component.
    The projections are module homomorphisms, and a pair of homomorphisms
    out of a common module pairs to one into the product.

    Original; the additive group is Algebra/Biproduct's.

    Contents:
    1. The product module
    2. Projections and pairing

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations.
From Quince.Algebra Require Import Biproduct Module ModuleHom ProductRing.

Local Open Scope hierarchy_scope.

(** * 1. The product module *)

Global Instance scalar_prod {K A B : Type} `{Scalar K A, Scalar K B} : Scalar K (A * B)
  := fun r p => (scalar r (fst p), scalar r (snd p)).

Example scalar_prod_pair {K A B : Type} `{Scalar K A, Scalar K B} (r : K) (a : A) (b : B)
  : scalar r (a, b) = (scalar r a, scalar r b)
  := idpath.

Section ProductModule.

  Context {K A B : Type} `{Plus K, Mult K, One K}
    `{Plus A, Zero A, Neg A, Scalar K A} `{!IsLeftModule K A}
    `{Plus B, Zero B, Neg B, Scalar K B} `{!IsLeftModule K B}.

  Global Instance isleftmodule_prod : IsLeftModule K (A * B).
  Proof.
    snrefine (Build_IsLeftModule _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact (isabgroup_biprod (opA := plus) (opB := plus)).
    - intros r s [a b]. exact (path_prod' (scalar_plus_l r s a) (scalar_plus_l r s b)).
    - intros r [a b] [c d]. exact (path_prod' (scalar_plus_r r a c) (scalar_plus_r r b d)).
    - intros r s [a b]. exact (path_prod' (scalar_mult r s a) (scalar_mult r s b)).
    - intros [a b]. exact (path_prod' (scalar_one a) (scalar_one b)).
  Qed.

  (** * 2. Projections and pairing *)

  Global Instance ismodulehom_fst : IsModuleHom (R := K) (fst : A * B -> A).
  Proof.
    constructor; reflexivity.
  Qed.

  Global Instance ismodulehom_snd : IsModuleHom (R := K) (snd : A * B -> B).
  Proof.
    constructor; reflexivity.
  Qed.

  Global Instance ismodulehom_pair {C : Type} `{Plus C, Scalar K C} (f : C -> A) (g : C -> B)
    `{!IsModuleHom (R := K) f} `{!IsModuleHom (R := K) g}
    : IsModuleHom (R := K) (fun c => (f c, g c)).
  Proof.
    constructor.
    - intros m m'. exact (path_prod' (modulehom_plus f m m') (modulehom_plus g m m')).
    - intros r m. exact (path_prod' (modulehom_scalar f r m) (modulehom_scalar g r m)).
  Qed.

End ProductModule.
