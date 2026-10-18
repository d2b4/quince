(** Left modules over a ring. A scalar action of [R] on [M] is a map
    [R -> M -> M]; with [M] an abelian group under the operation
    classes, it makes [M] a left module when it distributes over the
    sums of [R] and of [M], turns products into composites, and lets
    one act as the identity. For fixed [r], acting by [r] is a group
    homomorphism of [M], and for fixed [m], acting on [m] is one from
    [R]; so zero and negatives act as expected, and a scalar passes
    through a finite sum. A ring is a module over itself by
    multiplication.

    Re-proved from Coq-HoTT Algebra.Rings.Module ([IsLeftModule],
    [lm_zero_l], [lm_zero_r], [lm_minus_one], [lm_neg],
    [isleftmodule_ring]; the module names no author) onto the Quince
    tower: a class over the operation classes with the action as an
    operation class, rather than a record over bundled abelian groups;
    right modules are left out.

    Contents:
    1. Scalar actions and left modules
    2. Zero, negatives and finite sums
    3. The ring as a module over itself

    Layer: Algebra.
    Dependencies: GroupHom, IntPower; Combinatorics ListSum; Hierarchy
    Operations, Notations, Monoid, Ring; HoTT Basics, Types,
    Spaces.Finite.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import GroupHom IntPower.

Local Open Scope hierarchy_scope.

(** * 1. Scalar actions and left modules *)

Class Scalar (R M : Type) := scalar : R -> M -> M.

Class IsLeftModule (R M : Type) `{Plus R, Mult R, One R} `{Plus M, Zero M, Neg M, Scalar R M} := {
  lmodule_group :: IsAbGroup (A := M) plus zero neg ;
  scalar_plus_l : forall (r s : R) (m : M), scalar (r + s) m = scalar r m + scalar s m ;
  scalar_plus_r : forall (r : R) (m n : M), scalar r (m + n) = scalar r m + scalar r n ;
  scalar_mult : forall (r s : R) (m : M), scalar (r * s) m = scalar r (scalar s m) ;
  scalar_one : forall m : M, scalar 1 m = m }.

Arguments scalar_plus_l {R M _ _ _ _ _ _ _ _} r s m.
Arguments scalar_plus_r {R M _ _ _ _ _ _ _ _} r m n.
Arguments scalar_mult {R M _ _ _ _ _ _ _ _} r s m.
Arguments scalar_one {R M _ _ _ _ _ _ _ _} m.

Global Instance iscommutativemonoid_abgroup {M : Type} `{Plus M, Zero M, Neg M}
  `{!IsAbGroup (A := M) plus zero neg} : IsCommutativeMonoid (A := M) plus zero
  := Build_IsCommutativeMonoid _ _ _ _ abgroup_comm.

(** * 2. Zero, negatives and finite sums *)

Section ModuleLemmas.

  Context {R M : Type} `{IsRing R} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}.

  Global Instance isgrouphom_scalar (r : R) : IsGroupHom (A := M) plus plus (scalar r)
    := Build_IsGroupHom _ _ _ _ _ (scalar_plus_r r).

  Global Instance isgrouphom_scalar_l (m : M) : IsGroupHom (A := R) plus plus (fun r => scalar r m)
    := Build_IsGroupHom _ _ _ _ _ (fun r s => scalar_plus_l r s m).

  Lemma scalar_zero_r (r : R) : scalar r (0 : M) = 0.
  Proof. exact (grouphom_unit (eA := 0) (invA := neg) (invB := neg) (scalar r)). Qed.

  Lemma scalar_zero_l (m : M) : scalar 0 m = 0.
  Proof. exact (grouphom_unit (eA := 0) (invA := neg) (invB := neg) (fun r => scalar r m)). Qed.

  Lemma scalar_neg_r (r : R) (m : M) : scalar r (- m) = - scalar r m.
  Proof. exact (grouphom_inv (eA := 0) (eB := 0) (scalar r) m). Qed.

  Lemma scalar_neg_l (r : R) (m : M) : scalar (- r) m = - scalar r m.
  Proof. exact (grouphom_inv (eA := 0) (eB := 0) (fun r => scalar r m) r). Qed.

  Lemma scalar_sum_fin (r : R) (n : nat) (u : Fin n -> M)
    : scalar r (sum_fin n u) = sum_fin n (fun k => scalar r (u k)).
  Proof. exact (grouphom_sum_fin (e := 0) (inv := neg) (eB := 0) (invB := neg) (scalar r) n u). Qed.

  Lemma sum_fin_scalar (n : nat) (u : Fin n -> R) (m : M)
    : scalar (sum_fin n u) m = sum_fin n (fun k => scalar (u k) m).
  Proof.
    exact (grouphom_sum_fin (e := 0) (inv := neg) (eB := 0) (invB := neg) (fun r => scalar r m) n u).
  Qed.

End ModuleLemmas.

(** * 3. The ring as a module over itself *)

Global Instance scalar_self {R : Type} `{Mult R} : Scalar R R := mult.

Example scalar_self_mult {R : Type} `{Mult R} (r s : R) : scalar r s = r * s := idpath.

Global Instance isleftmodule_self {R : Type} `{IsRing R} : IsLeftModule R R.
Proof.
  refine (Build_IsLeftModule R R _ _ _ _ _ _ _ _ ring_distr_r ring_distr_l _ _).
  - intros r s m. exact (sg_assoc (op := mult) r s m)^.
  - exact (monoid_unit_l (op := mult)).
Defined.
