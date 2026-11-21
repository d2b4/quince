(** Homomorphisms of left modules. A map of modules over the same ring
    is a homomorphism when it preserves sums and scalars, which is a
    proposition. It is then a
    homomorphism of the additive groups, so it preserves zero,
    negatives and differences. Identities and composites of homomorphisms are
    homomorphisms, and so is the inverse of one that is an
    equivalence. Scalar multiplication by a fixed element of a
    commutative ring is a homomorphism of any module over it.

    Re-proved from Coq-HoTT Algebra.Rings.Module
    ([LeftModuleHomomorphism], [lm_homo_id], [lm_homo_compose],
    [lm_iso_inverse]; the module names no author) onto the Quince
    tower: a class on maps rather than a record of bundled modules.

    Contents:
    1. Homomorphisms
    2. Identities, composites and inverses

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Rings.Module; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 718 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import GroupHom Module.

Local Open Scope hierarchy_scope.

(** * 1. Homomorphisms *)

Class IsModuleHom {R M N : Type} `{Plus M, Scalar R M} `{Plus N, Scalar R N} (f : M -> N) := {
  modulehom_plus : forall m m' : M, f (m + m') = f m + f m' ;
  modulehom_scalar : forall (r : R) (m : M), f (scalar r m) = scalar r (f m) }.

Arguments modulehom_plus {R M N _ _ _ _} f {_} m m'.
Arguments modulehom_scalar {R M N _ _ _ _} f {_} r m.

Section ModuleHom.

  Context {R : Type} `{IsRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}.

  (** Being a homomorphism is a proposition. *)
  Global Instance ishprop_ismodulehom `{Funext} (f : M -> N) : IsHProp (IsModuleHom (R := R) f).
  Proof.
    apply hprop_allpath. intros [p s] [p' s'].
    destruct (path_ishprop p p'), (path_ishprop s s'). reflexivity.
  Qed.

  Global Instance isgrouphom_modulehom (f : M -> N) `{!IsModuleHom (R := R) f}
    : IsGroupHom (A := M) plus plus f := Build_IsGroupHom _ _ _ _ f (modulehom_plus f).

  Lemma modulehom_zero (f : M -> N) `{!IsModuleHom (R := R) f} : f 0 = 0.
  Proof. exact (grouphom_unit (eA := 0) (invA := neg) (invB := neg) f). Qed.

  Lemma modulehom_neg (f : M -> N) `{!IsModuleHom (R := R) f} (m : M) : f (- m) = - f m.
  Proof. exact (grouphom_inv (eA := 0) (eB := 0) f m). Qed.

  Lemma modulehom_minus (f : M -> N) `{!IsModuleHom (R := R) f} (m m' : M)
    : f (m - m') = f m - f m'.
  Proof. exact (modulehom_plus f m (- m') @ ap (plus (f m)) (modulehom_neg f m')). Qed.

  (** * 2. Identities, composites and inverses *)

  Global Instance ismodulehom_idmap : IsModuleHom (R := R) (idmap : M -> M)
    := Build_IsModuleHom _ _ _ _ _ _ _ idmap (fun _ _ => idpath) (fun _ _ => idpath).

  Global Instance ismodulehom_inverse (f : M -> N) `{!IsModuleHom (R := R) f} `{!IsEquiv f}
    : IsModuleHom (R := R) f^-1.
  Proof.
    constructor.
    - intros n n'. apply (equiv_inj f).
      rewrite (modulehom_plus f), !eisretr. reflexivity.
    - intros r n. apply (equiv_inj f).
      rewrite (modulehom_scalar f), !eisretr. reflexivity.
  Defined. (* data: an instance whose fields are computed with *)

  Context {L : Type} `{Plus L, Zero L, Neg L, Scalar R L} `{!IsLeftModule R L}.

  Global Instance ismodulehom_compose (f : M -> N) (g : N -> L) `{!IsModuleHom (R := R) f}
    `{!IsModuleHom (R := R) g} : IsModuleHom (R := R) (fun m => g (f m)).
  Proof.
    constructor.
    - intros m m'. exact (ap g (modulehom_plus f m m') @ modulehom_plus g _ _).
    - intros r m. exact (ap g (modulehom_scalar f r m) @ modulehom_scalar g _ _).
  Defined. (* data: an instance whose fields are computed with *)

End ModuleHom.

Global Instance ismodulehom_scalar {R : Type} `{IsCommutativeRing R}
  {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M} (r : R)
  : IsModuleHom (R := R) (scalar (M := M) r).
Proof.
  constructor.
  - exact (scalar_plus_r r).
  - intros s m. rewrite <- !scalar_mult. exact (ap (fun t => scalar t m) (cring_mult_comm r s)).
Qed.

Example ismodulehom_self {R : Type} `{IsCommutativeRing R} (r : R)
  : IsModuleHom (R := R) (fun s : R => r * s) := ismodulehom_scalar r.
