(** The universal property of the free module on a type. A map
    [m : S -> M] into a left module evaluates a formal sum
    [a₁ s₁ + ... + aₙ sₙ] to [a₁ m(s₁) + ... + aₙ m(sₙ)]; evaluation
    turns concatenation into addition and scaling into the action, and
    each step of [Tensor/FormalSum] into an equation of [M], so it
    descends to a homomorphism [fm_rec m] from the free module sending
    each generator [s] to [m s]. It is the only such homomorphism:
    every class is a finite sum of scaled generators. On [Fin n] the
    free module and section 9's [fvec n] are isomorphic modules, the
    generators matching the standard basis.

    Original; Mathlib [Finsupp.linearCombination] and
    [Finsupp.basisSingleOne] read for the statement shapes.

    Contents:
    1. Evaluation of formal sums
    2. The induced homomorphism and its uniqueness
    3. The free module on [Fin n]
    4. Examples

    Layer: Tensor.
    Dependencies: FreeModuleOn, FormalSum; Algebra FreeModuleRec,
    FreeModule, ModuleHom, Module, GroupHom; Combinatorics ListSum;
    Hierarchy Operations,
    Notations, Monoid, Ring; HoTT Basics, Types, Colimits.Quotient,
    Spaces.List, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient Spaces.List.Core Spaces.List.Theory
  Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import GroupHom Module ModuleHom FreeModule FreeModuleRec.
From Quince.Tensor Require Import FormalSum FreeModuleOn.

Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

(** * 1. Evaluation of formal sums *)

Section Rec.

  Context {R : Type} `{IsRing R} (S : Type) {M : Type} `{Plus M, Zero M, Neg M, Scalar R M}
    `{!IsLeftModule R M} (m : S -> M).

  Fixpoint fs_eval (w : formal_sum R S) : M
    := match w with
       | nil => 0
       | (a, s) :: w => scalar a (m s) + fs_eval w
       end.

  Lemma fs_eval_app (u v : formal_sum R S) : fs_eval (u ++ v) = fs_eval u + fs_eval v.
  Proof.
    induction u as [| [a s] u IH]; cbn.
    - exact (monoid_unit_l _)^.
    - rewrite IH. exact (sg_assoc _ _ _).
  Qed.

  Lemma fs_eval_step {w w' : formal_sum R S} (r : fs_step w w') : fs_eval w = fs_eval w'.
  Proof.
    destruct r as [u x y v | u a b s v | u s v]; rewrite !fs_eval_app; apply ap; cbn.
    - destruct x as [a s], y as [b t]. cbn.
      rewrite !(sg_assoc (op := plus)), (abgroup_comm (scalar a (m s))). reflexivity.
    - rewrite (sg_assoc (op := plus)), scalar_plus_l. reflexivity.
    - rewrite scalar_zero_l. exact (monoid_unit_l _).
  Qed.

  Lemma fs_eval_scale (a : R) (w : formal_sum R S) : fs_eval (fs_scale a w) = scalar a (fs_eval w).
  Proof.
    induction w as [| [b s] w IH]; cbn.
    - exact (scalar_zero_r a)^.
    - rewrite IH, scalar_plus_r, scalar_mult. reflexivity.
  Qed.

  (** * 2. The induced homomorphism and its uniqueness *)

  Definition fm_rec : fm_carrier (R := R) S -> M
    := Quotient_rec (fs_step (R := R) (S := S)) M fs_eval (fun w w' r => fs_eval_step r).

  Example fm_rec_class (w : formal_sum R S) : fm_rec (fm_class S w) = fs_eval w := idpath.

  Global Instance ismodulehom_fm_rec : IsModuleHom (R := R) fm_rec.
  Proof.
    constructor.
    - intros x y. revert x; srapply Quotient_ind_hprop; intro u. revert y; srapply Quotient_ind_hprop; intro v.
      exact (fs_eval_app u v).
    - intros a x. revert x; srapply Quotient_ind_hprop; intro w. exact (fs_eval_scale a w).
  Defined.

  Theorem fm_rec_gen (s : S) : fm_rec (fm_gen (R := R) S s) = m s.
  Proof. change (scalar 1 (m s) + 0 = m s). rewrite scalar_one. exact (monoid_unit_r _). Qed.

  (** Every class is a sum of scaled generators. *)
  Lemma fm_class_cons (a : R) (s : S) (w : formal_sum R S)
    : fm_class S ((a, s) :: w) = scalar a (fm_gen (R := R) S s) + fm_class S w.
  Proof. exact (ap (fun c => fm_class S ((c, s) :: w)) (monoid_unit_r (op := mult) a)^). Qed.

  Theorem fm_rec_unique (g : fm_carrier (R := R) S -> M) `{!IsModuleHom (R := R) g}
    (h : forall s, g (fm_gen (R := R) S s) = m s) (x : fm_carrier (R := R) S) : g x = fm_rec x.
  Proof.
    revert x; srapply Quotient_ind_hprop; intro w. change (g (fm_class S w) = fm_rec (fm_class S w)).
    induction w as [| [a s] w IH].
    - exact (modulehom_zero (R := R) g).
    - rewrite fm_class_cons, (modulehom_plus g), (modulehom_scalar g), h, IH.
      rewrite (modulehom_plus fm_rec), (modulehom_scalar fm_rec), fm_rec_gen. reflexivity.
  Qed.
End Rec.

Corollary fm_hom_ext {R : Type} `{IsRing R} (S : Type) {M : Type} `{Plus M, Zero M, Neg M, Scalar R M}
  `{!IsLeftModule R M} (g g' : fm_carrier (R := R) S -> M) `{!IsModuleHom (R := R) g} `{!IsModuleHom (R := R) g'}
  (h : forall s, g (fm_gen (R := R) S s) = g' (fm_gen (R := R) S s)) (x : fm_carrier (R := R) S) : g x = g' x.
Proof.
  refine (fm_rec_unique S (fun s => g' (fm_gen (R := R) S s)) g h x @ _).
  exact (fm_rec_unique S (fun s => g' (fm_gen (R := R) S s)) g' (fun _ => idpath) x)^.
Qed.

(** * 3. The free module on [Fin n] *)

Section Fin.

  Context `{Funext} {R : Type} `{IsRing R} (n : nat).

  Definition fm_to_fvec : fm_carrier (R := R) (Fin n) -> fvec n := fm_rec (Fin n) (fbasis n).

  Definition fvec_to_fm : fvec n -> fm_carrier (R := R) (Fin n) := fvec_rec n (fm_gen (R := R) (Fin n)).

  Theorem fm_to_fvec_to_fm (v : fvec n) : fm_to_fvec (fvec_to_fm v) = v.
  Proof.
    refine (fvec_hom_ext n (fun v => fm_to_fvec (fvec_to_fm v)) idmap (fun j => _) v).
    unfold fvec_to_fm. rewrite fvec_rec_basis. exact (fm_rec_gen (Fin n) (fbasis n) j).
  Qed.

  Theorem fvec_to_fm_to_fvec (x : fm_carrier (R := R) (Fin n)) : fvec_to_fm (fm_to_fvec x) = x.
  Proof.
    refine (fm_hom_ext (Fin n) (fun x => fvec_to_fm (fm_to_fvec x)) idmap (fun j => _) x).
    unfold fm_to_fvec. rewrite fm_rec_gen. exact (fvec_rec_basis n (fm_gen (R := R) (Fin n)) j).
  Qed.

  (** The free module on [Fin n] and [fvec n] are isomorphic, the generators matching the basis. *)
  Definition fm_fin_equiv : fm_carrier (R := R) (Fin n) <~> fvec n
    := equiv_adjointify fm_to_fvec fvec_to_fm fm_to_fvec_to_fm fvec_to_fm_to_fvec.

  Global Instance ismodulehom_fm_fin_equiv : IsModuleHom (R := R) fm_fin_equiv := ismodulehom_fm_rec _ _.

  Example fvec_to_fm_at (v : fvec n)
    : fvec_to_fm v = sum_fin n (fun i => scalar (v i) (fm_gen (R := R) (Fin n) i))
    := idpath.

  Example fm_fin_equiv_gen (j : Fin n) : fm_fin_equiv (fm_gen (R := R) (Fin n) j) = fbasis n j
    := fm_rec_gen (Fin n) (fbasis n) j.
End Fin.

(** * 4. Examples *)

Section Examples.

  Context {R : Type} `{IsRing R} {S : Type}.

  (** The identity of [S] on the ring itself sums the coefficients against the points. *)
  Example fs_eval_pair (m : S -> R) (a b : R) (s t : S)
    : fs_eval S m [(a, s), (b, t)] = scalar a (m s) + (scalar b (m t) + 0)
    := idpath.
End Examples.
