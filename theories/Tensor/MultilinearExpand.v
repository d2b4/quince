(** The expansion of a multilinear map in a basis. A multilinear map [f]
    on [k] vectors of [Rᵐ] is determined by its values at families of
    basis vectors: [f v] is the sum, over the index maps
    [g : Fin k -> Fin m], of [Π_i v i (g i)] times [f (e ∘ g)]. By
    induction on [k]: [f] is linear in its last vector, which is a
    combination of the basis, and, the last vector fixed, multilinear in
    the others.

    Original, over [Tensor/Multilinear], [Algebra/FreeModuleRec] and
    [LinearAlgebra/FunSum]; Mathlib [MultilinearMap.map_sum] and
    [Basis.ext_multilinear] read for the statement shapes.

    Contents:
    1. Sums in a module
    2. The last vector and the others: [fjoin], over any type of
       entries, and its instances over any module
    3. The expansion
    4. Examples

    Layer: Tensor.
    Dependencies: Multilinear; LinearAlgebra FunSum, PermSum; Algebra
    FreeModuleRec, FreeModule, IntPower, GroupHom, Module, ModuleHom; Combinatorics
    FiniteSumTypes, FiniteSum, ListSum; Hierarchy Operations,
    Notations, Monoid, Ring; HoTT Basics, Types, Truncations.Core,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumTypes.
From Quince.Algebra Require Import GroupHom IntPower Module ModuleHom FreeModule FreeModuleRec.
From Quince.LinearAlgebra Require Import PermSum FunSum.
From Quince.Tensor Require Import Multilinear.

Local Open Scope hierarchy_scope.

Section Expand.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}.

  #[local] Instance iscommutativemonoid_plus_expand_R : IsCommutativeMonoid (A := R) plus zero
    := iscommutativemonoid_isabgroup.
  #[local] Instance iscommutativemonoid_plus_expand : IsCommutativeMonoid (A := N) plus zero
    := iscommutativemonoid_isabgroup.

  (** * 1. Sums in a module *)

  Lemma scalar_fsum {X : Type} {fX : Finite X} (r : R) (h : X -> N)
    : scalar r (fsum h) = fsum (fun x => scalar r (h x)).
  Proof.
    pose proof fX as fX'. destruct fX' as [n e]. strip_truncations.
    rewrite !(fsum_enum n e). exact (scalar_sum_fin r n _).
  Qed.

  Lemma fsum_scalar {X : Type} {fX : Finite X} (h : X -> R) (y : N)
    : scalar (fsum h) y = fsum (fun x => scalar (h x) y).
  Proof.
    pose proof fX as fX'. destruct fX' as [n e]. strip_truncations.
    rewrite !(fsum_enum n e). exact (sum_fin_scalar n _ y).
  Qed.

End Expand.

(** * 2. The last vector and the others *)

(** [fjoin w x] extends [k] entries by one more; any type of entries. *)
Section Join.

  Context `{Funext} {V : Type}.

  Definition fjoin {k : nat} (w : Fin k -> V) (x : V) : Fin k.+1 -> V
    := equiv_fun_succ k V (w, x).

  Lemma fjoin_eta {k : nat} (v : Fin k.+1 -> V) : fjoin (fun i => v (inl i)) (v (inr tt)) = v.
  Proof. exact (eisretr (equiv_fun_succ k V) v). Qed.

  Lemma fjoin_update_last {k : nat} (w : Fin k -> V) (x x0 : V)
    : fjoin w x = fupdate (M := fun _ => V) (fjoin w x0) (inr tt) x.
  Proof.
    apply path_forall. intros [i | []].
    - rewrite (fupdate_other (fun _ => V) (fjoin w x0) (fin_last : Fin k.+1) (inl i) x
                 (fun p => inl_ne_inr _ _ p^)).
      reflexivity.
    - exact (fupdate_same (fun _ => V) (fjoin w x0) (fin_last : Fin k.+1) x)^.
  Qed.

  Lemma fjoin_update_init {k : nat} (w : Fin k -> V) (i : Fin k) (y x : V)
    : fjoin (fupdate (M := fun _ => V) w i y) x = fupdate (M := fun _ => V) (fjoin w x) (inl i) y.
  Proof.
    apply path_forall. intros [j | []].
    - change (fupdate (M := fun _ => V) w i y j
              = fupdate (M := fun _ => V) (fjoin w x) (inl i : Fin k.+1) y (inl j)).
      destruct (dec_paths i j) as [p | q].
      + destruct p. rewrite !fupdate_same. reflexivity.
      + rewrite (fupdate_other _ w i j y q), (fupdate_other (fun _ => V) (fjoin w x) (inl i : Fin k.+1)
                                                (inl j) y (fun p => q (path_sum_inl _ p))).
        reflexivity.
    - exact (fupdate_other (fun _ => V) (fjoin w x) (inl i : Fin k.+1) fin_last y (inl_ne_inr _ _))^.
  Qed.

End Join.

Section LastVector.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}
    {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} `{!IsLeftModule R V}.

  Context {k : nat} (f : (Fin k.+1 -> V) -> N) `{!IsMultilinear (R := R) (M := fun _ => V) f}.

  Global Instance ismodulehom_fjoin_last (w : Fin k -> V)
    : IsModuleHom (R := R) (fun x => f (fjoin w x)).
  Proof.
    constructor.
    - intros x y. rewrite (fjoin_update_last w (x + y) 0), (fjoin_update_last w x 0),
        (fjoin_update_last w y 0).
      exact (multilinear_plus (fjoin w 0) (inr tt) x y).
    - intros r x. rewrite (fjoin_update_last w (scalar r x) 0), (fjoin_update_last w x 0).
      exact (multilinear_scalar (fjoin w 0) (inr tt) r x).
  Qed.

  Global Instance ismultilinear_fjoin_init (x : V)
    : IsMultilinear (R := R) (M := fun _ => V) (fun w => f (fjoin w x)).
  Proof.
    constructor.
    - intros w i y z.
      rewrite (fjoin_update_init w i (y + z) x), (fjoin_update_init w i y x), (fjoin_update_init w i z x).
      exact (multilinear_plus (fjoin w x) (inl i) y z).
    - intros w i r y. rewrite (fjoin_update_init w i (scalar r y) x), (fjoin_update_init w i y x).
      exact (multilinear_scalar (fjoin w x) (inl i) r y).
  Qed.

End LastVector.

Section Expansion.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N} {m : nat}.

  #[local] Instance iscommutativemonoid_plus_expansion : IsCommutativeMonoid (A := N) plus zero
    := iscommutativemonoid_isabgroup.

  Local Notation V := (fvec (R := R) m).

  (** * 3. The expansion *)

  Lemma fjoin_basis {k : nat} (h : Fin k -> Fin m) (j : Fin m)
    : fjoin (fun i => fbasis m (h i)) (fbasis m j) = fun i => fbasis m (equiv_fun_succ k (Fin m) (h, j) i).
  Proof. apply path_forall. intros [i | []]; reflexivity. Qed.

  (** The last vector expanded in the basis. *)
  Lemma multilinear_expand_last {k : nat} (f : (Fin k.+1 -> V) -> N)
    `{!IsMultilinear (R := R) (M := fun _ => V) f} (v : Fin k.+1 -> V)
    : f v = fsum (fun j : Fin m => scalar (v (inr tt) j) (f (fjoin (fun i => v (inl i)) (fbasis m j)))).
  Proof.
    refine (ap f (fjoin_eta v)^ @ _). pose (w := fun i => v (inl i)).
    refine (fvec_rec_unique m (fun j => f (fjoin w (fbasis m j))) (fun x => f (fjoin w x))
              (fun _ => idpath) _ @ _).
    exact (fsum_fin _ _)^.
  Qed.

  Theorem multilinear_expand {k : nat} {fF : Finite (Fin k -> Fin m)}
    (f : (Fin k -> V) -> N) `{!IsMultilinear (R := R) (M := fun _ => V) f} (v : Fin k -> V)
    : f v = fsum (fun g : Fin k -> Fin m
                  => scalar (prod_fin k (fun i => v i (g i))) (f (fun i => fbasis m (g i)))).
  Proof.
    revert fF f IsMultilinear0 v; induction k as [| k IH]; intros fF f fm v.
    - pose (c := Build_Contr (Fin 0 -> Fin m) (fun x : Fin 0 => match x with end)
                   (fun g => path_forall _ _ (fun x : Fin 0 => match x with end))).
      refine (_ @ (fsum_contr (Contr0 := c) _)^). refine (_ @ (scalar_one _)^).
      exact (ap f (path_forall _ _ (fun x : Fin 0 => match x with end))).
    - refine (multilinear_expand_last f v @ _). pose (w := fun i => v (inl i)).
      refine (_ @ fsum_equiv (equiv_fun_succ k (Fin m)) _). refine (_ @ (fsum_prod _)^).
      refine (_ @ fsum_swap (fun j h => _)).
      apply fsum_ext. intro j.
      rewrite (IH _ (fun w => f (fjoin w (fbasis m j))) _ w), scalar_fsum.
      apply fsum_ext. intro h. rewrite fjoin_basis.
      change (prod_fin k.+1 (fun i => v i (equiv_fun_succ k (Fin m) (h, j) i)))
        with (prod_fin k (fun i => w i (h i)) * v (inr tt) j).
      rewrite <- scalar_mult, cring_mult_comm. reflexivity.
  Qed.

End Expansion.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} {R : Type} `{IsCommutativeRing R} {m k : nat}.

  (** [fjoin w x] puts [x] after the vectors of [w]. *)
  Example fjoin_last (w : Fin k -> fvec (R := R) m) (x : fvec m) : fjoin w x (inr tt) = x := idpath.

  Example fjoin_init (w : Fin k -> fvec (R := R) m) (x : fvec m) (i : Fin k)
    : fjoin w x (inl i) = w i := idpath.

End Examples.
