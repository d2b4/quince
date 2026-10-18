(** Fractions over a multiplicative subset. A multiplicative subset of
    a commutative ring contains one and is closed under products; the
    units are an example. A fraction is a numerator with a denominator
    in the subset, and two fractions [a / s] and [b / t] are identified
    when [x a t = x b s] for some [x] in the subset, the factor [x]
    making the relation work without cancellation. Sums, products and
    negatives of fractions are given by the usual formulas, and each
    respects the relation, the witnesses multiplying, so they descend
    to the set quotient by it. Fractions with [a t = b s] are
    identified with the witness one.

    Re-proved from Coq-HoTT Algebra.Rings.Localization
    ([IsMultiplicativeSubset], [ismultiplicative_isinvertible],
    [Fraction], [fraction_eq], [fraction_eq_simple], [frac_add],
    [frac_add_wd], [frac_mult], [frac_negate]; the module names no
    author) onto the Quince tower: the subset is a class over the
    operation classes, and the ring identities are proved by the
    [cring_paths] tactic of [CRingTactic].

    Contents:
    1. Multiplicative subsets
    2. Fractions and their identification
    3. The operations on fractions

    Layer: Algebra.
    Dependencies: CRingNormal, CRingTactic; Hierarchy Operations,
    Notations, Monoid, Ring; HoTT Basics, Types, Colimits.Quotient.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import CRingNormal CRingTactic.

Local Open Scope hierarchy_scope.

(** * 1. Multiplicative subsets *)

Class IsMultiplicative {A : Type} `{Mult A, One A} (S : A -> Type) := {
  multiplicative_one : S 1 ;
  multiplicative_mult : forall x y : A, S x -> S y -> S (x * y) }.

Arguments multiplicative_one {A _ _} S {_}.
Arguments multiplicative_mult {A _ _} S {_} x y _ _.

Global Instance ismultiplicative_units {A : Type} `{IsCommutativeRing A}
  : IsMultiplicative (fun x : A => {u : A & x * u = 1}).
Proof.
  constructor.
  - exact (1; monoid_unit_l (op := mult) _).
  - intros x y [u p] [v q]. refine (u * v; _).
    refine (_ @ ap011 mult p q @ monoid_unit_l (op := mult) _). cring_paths.
Defined.

Section Fractions.

  Context {A : Type} `{IsCommutativeRing A} (S : A -> Type) `{!IsMultiplicative S}.

  (** * 2. Fractions and their identification *)

  Record Fraction := Build_Fraction { frac_num : A ; frac_den : A ; frac_den_in : S frac_den }.

  Definition frac_in (a : A) : Fraction := Build_Fraction a 1 (multiplicative_one S).

  Example frac_in_den (a : A) : frac_den (frac_in a) = 1 := idpath.

  Definition fraction_eq (f g : Fraction) : Type
    := {x : A & prod (S x) (x * frac_num f * frac_den g = x * frac_num g * frac_den f)}.

  Lemma fraction_eq_simple (f g : Fraction)
    (p : frac_num f * frac_den g = frac_num g * frac_den f) : fraction_eq f g.
  Proof.
    refine (1; (multiplicative_one S, _)).
    refine (_ @ ap (mult one) p @ _); cring_paths.
  Defined.

  Definition fraction_eq_refl (f : Fraction) : fraction_eq f f := fraction_eq_simple f f idpath.

  Definition loc_carrier : Type := Quotient fraction_eq.

  Definition loc_class (f : Fraction) : loc_carrier := class_of fraction_eq f.

  Example loc_class_in (a : A) : loc_class (frac_in a) = class_of _ (frac_in a) := idpath.

  Definition loc_path (f g : Fraction) (p : frac_num f * frac_den g = frac_num g * frac_den f)
    : loc_class f = loc_class g
    := qglue (fraction_eq_simple f g p).

  (** * 3. The operations on fractions *)

  Definition frac_plus (f g : Fraction) : Fraction
    := Build_Fraction (frac_num f * frac_den g + frac_num g * frac_den f) (frac_den f * frac_den g)
         (multiplicative_mult S _ _ (frac_den_in f) (frac_den_in g)).

  Definition frac_mult (f g : Fraction) : Fraction
    := Build_Fraction (frac_num f * frac_num g) (frac_den f * frac_den g)
         (multiplicative_mult S _ _ (frac_den_in f) (frac_den_in g)).

  Definition frac_neg (f : Fraction) : Fraction
    := Build_Fraction (- frac_num f) (frac_den f) (frac_den_in f).

  Example frac_mult_in (a b : A) : frac_num (frac_mult (frac_in a) (frac_in b)) = a * b := idpath.

  Lemma frac_plus_wd (f f' g g' : Fraction) (p : fraction_eq f f') (q : fraction_eq g g')
    : fraction_eq (frac_plus f g) (frac_plus f' g').
  Proof.
    destruct f as [a s ss], f' as [a' s' ss'], g as [b t st], g' as [b' t' st'],
      p as [x [sx p]], q as [y [sy q]].
    refine (x * y; (multiplicative_mult S x y sx sy, _)). cbn in *.
    refine (_ @ ap011 (fun u v => u * (y * t * t') + v * (x * s * s')) p q @ _); cring_paths.
  Defined.

  Lemma frac_mult_wd (f f' g g' : Fraction) (p : fraction_eq f f') (q : fraction_eq g g')
    : fraction_eq (frac_mult f g) (frac_mult f' g').
  Proof.
    destruct f as [a s ss], f' as [a' s' ss'], g as [b t st], g' as [b' t' st'],
      p as [x [sx p]], q as [y [sy q]].
    refine (x * y; (multiplicative_mult S x y sx sy, _)). cbn in *.
    refine (_ @ ap011 mult p q @ _); cring_paths.
  Defined.

  Lemma frac_neg_wd (f g : Fraction) (p : fraction_eq f g) : fraction_eq (frac_neg f) (frac_neg g).
  Proof.
    destruct f as [a s ss], g as [b t st], p as [x [sx p]].
    refine (x; (sx, _)). cbn in *. refine (_ @ ap neg p @ _); cring_paths.
  Defined.

  Global Instance plus_loc : Plus loc_carrier
    := Quotient_rec2 fraction_eq loc_carrier (fun f g => loc_class (frac_plus f g))
         (fun f f' g r => qglue (frac_plus_wd f f' g g r (fraction_eq_refl g)))
         (fun f g g' r => qglue (frac_plus_wd f f g g' (fraction_eq_refl f) r)).

  Global Instance mult_loc : Mult loc_carrier
    := Quotient_rec2 fraction_eq loc_carrier (fun f g => loc_class (frac_mult f g))
         (fun f f' g r => qglue (frac_mult_wd f f' g g r (fraction_eq_refl g)))
         (fun f g g' r => qglue (frac_mult_wd f f g g' (fraction_eq_refl f) r)).

  Global Instance neg_loc : Neg loc_carrier
    := Quotient_rec fraction_eq loc_carrier (fun f => loc_class (frac_neg f))
         (fun f g r => qglue (frac_neg_wd f g r)).

  Global Instance zero_loc : Zero loc_carrier := loc_class (frac_in 0).

  Global Instance one_loc : One loc_carrier := loc_class (frac_in 1).

  Example loc_plus_class (f g : Fraction) : loc_class f + loc_class g = loc_class (frac_plus f g)
    := idpath.

End Fractions.


Arguments frac_num {A S} f.
Arguments frac_den {A S} f.
Arguments frac_den_in {A S} f.
