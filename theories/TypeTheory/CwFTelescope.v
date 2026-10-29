(** Partial values and semantic telescopes, for interpreting raw syntax
    into a category with families. A partial value of [X] is a
    proposition, its domain, with a value of [X] for each proof of it;
    [pbind] sequences them and [pguard] defines a value only where a
    proposition holds. A telescope of length [n] is a list of types,
    each in the extension of the context by those before it: the empty
    telescope is [1], and [(t; A)], for [A] a type in the object [tobj t]
    of [t], has the object [tobj t . A]. A semantic context is a
    telescope of some length. Types are sets, so telescopes are too,
    even where the objects of the category are not.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), Theorem 3.35, as the section 17 map row cites it: the
    interpretation of raw syntax there is a partial function, defined by
    recursion on raw syntax. The telescopes are this repository's.

    Contents:
    1. Partial values
    2. Telescopes

    Layer: TypeTheory.
    Dependencies: CwF; Categories Category, Functor, Elements; HoTT
    Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF.

(** * 1. Partial values *)

Record Partial (X : Type) := {
  pdom : Type ;
  pdom_hprop : IsHProp pdom ;
  pval : pdom -> X }.

Arguments pdom {X} p : rename.
Arguments pdom_hprop {X} p : rename.
Arguments pval {X} p d : rename.
Global Existing Instance pdom_hprop.

(** The value [x], always defined. *)
Definition pret {X : Type} (x : X) : Partial X := Build_Partial X Unit _ (fun _ => x).

(** The value defined nowhere. *)
Definition pnone {X : Type} : Partial X := Build_Partial X Empty _ (fun e => Empty_rec e).

(** [p], then [k] at its value. *)
Definition pbind {X Y : Type} (p : Partial X) (k : X -> Partial Y) : Partial Y
  := Build_Partial Y {d : pdom p & pdom (k (pval p d))} _ (fun d => pval (k (pval p d.1)) d.2).

(** A proof of [P], defined where [P] holds. *)
Definition pguard (P : Type) `{IsHProp P} : Partial P := Build_Partial P P _ idmap.

(** [p] is defined with value [x]. *)
Definition PDef {X : Type} (p : Partial X) (x : X) : Type := {d : pdom p & pval p d = x}.

Example pdef_pret {X : Type} (x : X) : PDef (pret x) x := (tt; idpath).

Example pguard_dom (P : Type) `{IsHProp P} : pdom (pguard P) = P := idpath.

Definition pdef_pguard (P : Type) `{IsHProp P} (e : P) : PDef (pguard P) e := (e; idpath).

Example pnone_dom {X : Type} : pdom (@pnone X) = Empty := idpath.

Lemma pdef_unique {X : Type} {p : Partial X} {x y : X} (h : PDef p x) (h' : PDef p y) : x = y.
Proof. destruct h as [d e], h' as [d' e']. exact (e^ @ ap (pval p) (path_ishprop d d') @ e'). Qed.

Definition pdef_pbind {X Y : Type} {p : Partial X} {k : X -> Partial Y} {x : X} {y : Y}
  (h : PDef p x) (h' : PDef (k x) y)
  : PDef (pbind p k) y.
Proof.
  destruct h as [d e]. destruct e. exact ((d; h'.1); h'.2).
Defined. (* data: the proof of definedness is read by [pval] *)

(** A value of [pbind p k] is a value of [k] at a value of [p]. *)
Definition pdef_pbind_inv {X Y : Type} {p : Partial X} {k : X -> Partial Y} {y : Y}
  (h : PDef (pbind p k) y)
  : {x : X & PDef p x * PDef (k x) y}
  := (pval p h.1.1; ((h.1.1; idpath), (h.1.2; h.2))).

Example pdef_pbind_pret {X Y : Type} (x : X) (k : X -> Partial Y) {y : Y} (h : PDef (k x) y)
  : PDef (pbind (pret x) k) y
  := pdef_pbind (pdef_pret x) h.

(** * 2. Telescopes *)

Section Telescope.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).

  (** Telescopes of length [n] with their objects. *)
  Fixpoint tele (n : nat) : {T : Type & T -> C}
    := match n with
       | O => @exist Type (fun T => T -> C) Unit (fun _ => cwf_empty M)
       | S n => ({t : (tele n).1 & Ty ((tele n).2 t)}; fun x => cwf_ext M ((tele n).2 x.1) x.2)
       end.

  Definition Tele (n : nat) : Type := (tele n).1.

  Definition tobj {n : nat} : Tele n -> C := (tele n).2.

  Global Instance ishset_tele (n : nat) : IsHSet (Tele n).
  Proof. induction n; exact _. Qed.

  (** A semantic context: a telescope of some length. *)
  Definition SCtx : Type := {n : nat & Tele n}.

  Global Instance ishset_sctx : IsHSet SCtx := _.

  Definition sobj (t : SCtx) : C := tobj t.2.

  (** The empty telescope, its object [1]. *)
  Definition sempty : SCtx := (O; tt).

  (** [t] extended by [A], its object [tobj t . A]. *)
  Definition sext (t : SCtx) (A : Ty (sobj t)) : SCtx := (S t.1; (t.2; A)).

  Example tele_one : Tele (S O) = {x : Unit & Ty (cwf_empty M)} := idpath.

  Example sobj_sempty : sobj sempty = cwf_empty M := idpath.

  Example sobj_sext (t : SCtx) (A : Ty (sobj t)) : sobj (sext t A) = cwf_ext M (sobj t) A
    := idpath.

  (** A partial value defined only on the empty telescope. *)
  Definition on_empty {Y : SCtx -> Type} (y : Y sempty) (t : SCtx) : Partial (Y t)
    := match t with
       | (n; x) => match n return forall x : Tele n, Partial (Y (n; x)) with
                   | O => fun x => match x with tt => pret y end
                   | S _ => fun _ => pnone
                   end x
       end.

  (** A partial value defined only on extended telescopes, from their parts. *)
  Definition on_ext {Y : SCtx -> Type}
    (k : forall (t : SCtx) (A : Ty (sobj t)), Partial (Y (sext t A))) (t : SCtx)
    : Partial (Y t)
    := match t with
       | (n; x) => match n return forall x : Tele n, Partial (Y (n; x)) with
                   | O => fun _ => pnone
                   | S m => fun x => k (m; x.1) x.2
                   end x
       end.

  Example on_ext_sext {Y : SCtx -> Type}
    (k : forall (t : SCtx) (A : Ty (sobj t)), Partial (Y (sext t A))) (t : SCtx)
    (A : Ty (sobj t))
    : on_ext k (sext t A) = k t A
    := idpath.

  Example on_empty_sempty {Y : SCtx -> Type} (y : Y sempty) : on_empty y sempty = pret y
    := idpath.

End Telescope.

Arguments Tele {_ C} M n : rename.
Arguments tobj {_ C M n} t : rename.
Arguments SCtx {_ C} M : rename.
Arguments sobj {_ C M} t : rename.
Arguments sempty {_ C} M : rename.
Arguments sext {_ C M} t A : rename.
Arguments on_empty {_ C M Y} y t : rename.
Arguments on_ext {_ C M Y} k t : rename.
