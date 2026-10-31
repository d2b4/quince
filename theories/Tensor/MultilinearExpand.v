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
    2. The last vector and the others: Hierarchy/FinSnoc's [fin_snoc],
       over any type of entries, and its instances over any module;
       multilinear from linear in the last and multilinear in the
       others ([ismultilinear_of_fin_snoc])
    3. The expansion

    Layer: Tensor.
    Dependencies: Multilinear; LinearAlgebra FunSum, PermSum; Algebra
    FreeModuleRec, FreeModule, IntPower, GroupHom, Module, ModuleHom;
    Combinatorics FiniteSumTypes, FiniteSum, ListSum, FiniteTypes;
    Hierarchy Operations, Notations, Monoid, Ring, FinSets, FinSnoc, Update; HoTT Basics,
    Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc Operations Notations Monoid Ring Update.
From Quince.Combinatorics Require Import FiniteTypes ListSum FiniteSum
  FiniteSumTypes.
From Quince.Algebra Require Import GroupHom IntPower Module ModuleHom FreeModule FreeModuleRec.
From Quince.LinearAlgebra Require Import PermSum FunSum.
From Quince.Tensor Require Import Multilinear.

Local Open Scope hierarchy_scope.

Section Expand.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}.

  (** * 1. Sums in a module *)

  Lemma scalar_fsum {X : Type} {fX : Finite X} (r : R) (h : X -> N)
    : scalar r (fsum h) = fsum (fun x => scalar r (h x)).
  Proof. exact (fsum_hom (scalar r) (scalar_zero_r r) (scalar_plus_r r) h). Qed.

  Lemma fsum_scalar {X : Type} {fX : Finite X} (h : X -> R) (y : N)
    : scalar (fsum h) y = fsum (fun x => scalar (h x) y).
  Proof. exact (fsum_hom (fun r => scalar r y) (scalar_zero_l y) (fun r s => scalar_plus_l r s y) h). Qed.

End Expand.

(** * 2. The last vector and the others *)

(** [fin_snoc w x] extends [k] entries by one more; any type of entries. *)
Section Join.

  Context `{Funext} {V : Type}.

  Lemma fin_snoc_update_last {k : nat} (w : Fin k -> V) (x x0 : V)
    : fin_snoc w x = update (X := fun _ => V) (fin_snoc w x0) (inr tt) x.
  Proof.
    apply path_forall. intros [i | []].
    - rewrite (update_other (fun _ => V) (fin_snoc w x0) (fin_last : Fin k.+1) (inl i) x
                 (fun p => inl_ne_inr _ _ p^)).
      reflexivity.
    - exact (update_same (fun _ => V) (fin_snoc w x0) (fin_last : Fin k.+1) x)^.
  Qed.

  Lemma fin_snoc_update_init {k : nat} (w : Fin k -> V) (i : Fin k) (y x : V)
    : fin_snoc (update (X := fun _ => V) w i y) x = update (X := fun _ => V) (fin_snoc w x) (inl i) y.
  Proof.
    apply path_forall. intros [j | []].
    - change (update (X := fun _ => V) w i y j
              = update (X := fun _ => V) (fin_snoc w x) (inl i : Fin k.+1) y (inl j)).
      destruct (dec_paths i j) as [p | q].
      + destruct p. rewrite !update_same. reflexivity.
      + rewrite (update_other _ w i j y q), (update_other (fun _ => V) (fin_snoc w x) (inl i : Fin k.+1)
                                                (inl j) y (fun p => q (path_sum_inl _ p))).
        reflexivity.
    - exact (update_other (fun _ => V) (fin_snoc w x) (inl i : Fin k.+1) fin_last y (inl_ne_inr _ _))^.
  Qed.

End Join.

Section LastVector.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}
    {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} `{!IsLeftModule R V}.

  Context {k : nat} (f : (Fin k.+1 -> V) -> N) `{!IsMultilinear (R := R) (M := fun _ => V) f}.

  Global Instance ismodulehom_fin_snoc_last (w : Fin k -> V)
    : IsModuleHom (R := R) (fun x => f (fin_snoc w x)).
  Proof.
    constructor.
    - intros x y. rewrite (fin_snoc_update_last w (x + y) 0), (fin_snoc_update_last w x 0),
        (fin_snoc_update_last w y 0).
      exact (multilinear_plus (fin_snoc w 0) (inr tt) x y).
    - intros r x. rewrite (fin_snoc_update_last w (scalar r x) 0), (fin_snoc_update_last w x 0).
      exact (multilinear_scalar (fin_snoc w 0) (inr tt) r x).
  Qed.

  Global Instance ismultilinear_fin_snoc_init (x : V)
    : IsMultilinear (R := R) (M := fun _ => V) (fun w => f (fin_snoc w x)).
  Proof.
    constructor.
    - intros w i y z.
      rewrite (fin_snoc_update_init w i (y + z) x), (fin_snoc_update_init w i y x), (fin_snoc_update_init w i z x).
      exact (multilinear_plus (fin_snoc w x) (inl i) y z).
    - intros w i r y. rewrite (fin_snoc_update_init w i (scalar r y) x), (fin_snoc_update_init w i y x).
      exact (multilinear_scalar (fin_snoc w x) (inl i) r y).
  Qed.

End LastVector.

(** The converse: a map multilinear in the others for each last vector
    and linear in the last for each choice of the others is
    multilinear. Maps on [k + 1] vectors defined by recursion on [k]
    are multilinear by it. *)
Section FromLastVector.

  Context `{Funext} {R N V : Type} `{Plus N, Scalar R N} `{Plus V, Scalar R V}.

  Lemma ismultilinear_of_fin_snoc {k : nat} (f : (Fin k.+1 -> V) -> N)
    (hi : forall x, IsMultilinear (R := R) (M := fun _ => V) (fun w => f (fin_snoc w x)))
    (hl : forall w, IsModuleHom (R := R) (fun x => f (fin_snoc w x)))
    : IsMultilinear (R := R) (M := fun _ => V) f.
  Proof.
    constructor.
    - intros v [i | []] x y; rewrite <- (fin_snoc_eta v).
      + rewrite <- !fin_snoc_update_init.
        exact (multilinear_plus (f := fun w => f (fin_snoc w (v (inr tt)))) _ i x y).
      + rewrite <- !(fin_snoc_update_last (fun i => v (inl i))). exact (modulehom_plus _ x y).
    - intros v [i | []] r x; rewrite <- (fin_snoc_eta v).
      + rewrite <- !fin_snoc_update_init.
        exact (multilinear_scalar (f := fun w => f (fin_snoc w (v (inr tt)))) _ i r x).
      + rewrite <- !(fin_snoc_update_last (fun i => v (inl i))). exact (modulehom_scalar _ r x).
  Qed.

End FromLastVector.

Section Expansion.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N} {m : nat}.

  Local Notation V := (fvec (R := R) m).

  (** * 3. The expansion *)

  Lemma fin_snoc_basis {k : nat} (h : Fin k -> Fin m) (j : Fin m)
    : fin_snoc (fun i => fbasis m (h i)) (fbasis m j) = fun i => fbasis m (equiv_fun_succ k (Fin m) (h, j) i).
  Proof. apply path_forall. intros [i | []]; reflexivity. Qed.

  (** The last vector expanded in the basis. *)
  Lemma multilinear_expand_last {k : nat} (f : (Fin k.+1 -> V) -> N)
    `{!IsMultilinear (R := R) (M := fun _ => V) f} (v : Fin k.+1 -> V)
    : f v = fsum (fun j : Fin m => scalar (v (inr tt) j) (f (fin_snoc (fun i => v (inl i)) (fbasis m j)))).
  Proof.
    refine (ap f (fin_snoc_eta v)^ @ _). pose (w := fun i => v (inl i)).
    refine (fvec_rec_unique m (fun j => f (fin_snoc w (fbasis m j))) (fun x => f (fin_snoc w x))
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
      rewrite (IH _ (fun w => f (fin_snoc w (fbasis m j))) _ w), scalar_fsum.
      apply fsum_ext. intro h. rewrite fin_snoc_basis.
      change (prod_fin k.+1 (fun i => v i (equiv_fun_succ k (Fin m) (h, j) i)))
        with (prod_fin k (fun i => w i (h i)) * v (inr tt) j).
      rewrite <- scalar_mult, cring_mult_comm. reflexivity.
  Qed.

End Expansion.
