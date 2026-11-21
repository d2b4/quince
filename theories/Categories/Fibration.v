(** Cleavings and Grothendieck fibrations. A cartesian lift of
    [f : b -> p e] along a functor [p : E -> B] is an object [e'] with
    [p e' = b] and a cartesian [f' : e' -> e] over [f]; a cleaving
    chooses one for every [e] and [f], and [p] is a fibration when each
    exists merely. A cleaving gives the lifts of the Street form, over
    [f] up to an isomorphism of the base; two lifts of one map have
    isomorphic domains, over the isomorphism of their two paths to
    [b]; the identity functor has the cleaving lifting [f] by itself.

    Translated from UniMath CategoryTheory.DisplayedCats.Fibrations
    ([cartesian_lift], [cleaving], [is_cleaving], the mere existence
    of lifts, here [IsFibration], and [cartesian_lifts_iso], there over
    the identity of the base) and
    CategoryTheory.DisplayedCats.StreetFibration ([street_fib], a
    choice of Street lifts where [IsStreetFibration] asks that each
    merely exist, and [fibration_is_street_fib], from a cleaving there
    and here from [IsFibration]; Niels van der Weide) into the Coq-HoTT
    foundation, for a functor rather than a displayed category; the
    lift's object lies over [b] by a path, the strict form of
    Grothendieck's definition, as Jacobs, "Categorical Logic and Type
    Theory" (1999), Definition 1.1.3, p. 27, states it.

    Contents:
    1. Cartesian lifts, cleavings and fibrations
    2. The Street form; uniqueness of lifts
    3. The identity functor

    Layer: Categories.

    Provenance: UniMath; module
    UniMath.CategoryTheory.DisplayedCats.Fibrations (cartesian_lift, cleaving,
    is_cleaving, cartesian_lifts_iso), StreetFibration (street_fib,
    fibration_is_street_fib); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94;
    3893 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Truncations.Core.
From Quince.Categories Require Import Category Functor Iso CartesianMorphism.

(** * 1. Cartesian lifts, cleavings and fibrations *)

Record CartesianLift {E B : PreCategory} (p : Functor E B) (e : E) {b : B} (f : hom b (p e)) := {
  cl_ob : E ;
  cl_base : p cl_ob = b ;
  cl_mor : hom cl_ob e ;
  cl_over : fmor p cl_mor = cat_comp (idtomor cl_base) f ;
  cl_cart : IsCartesian p cl_mor }.

Arguments cl_ob {E B p e b f} _.
Arguments cl_base {E B p e b f} _.
Arguments cl_mor {E B p e b f} _.
Arguments cl_over {E B p e b f} _.
Arguments cl_cart {E B p e b f} _.

Definition Cleaving {E B : PreCategory} (p : Functor E B) : Type
  := forall (e : E) (b : B) (f : hom b (p e)), CartesianLift p e f.

Definition IsFibration {E B : PreCategory} (p : Functor E B) : Type
  := forall (e : E) (b : B) (f : hom b (p e)), merely (CartesianLift p e f).

Global Instance ishprop_isfibration `{Funext} {E B : PreCategory} (p : Functor E B)
  : IsHProp (IsFibration p).
Proof. unfold IsFibration. exact _. Qed.

Definition isfibration_cleaving {E B : PreCategory} {p : Functor E B} (c : Cleaving p)
  : IsFibration p
  := fun e b f => tr (c e b f).

(** * 2. The Street form; uniqueness of lifts *)

(** [u · f = (u v⁻¹) · (v · f)] for paths [u], [v] into [b]. *)
Lemma idtomor_comp_concat {C : PreCategory} {x y b c : C} (u : x = b) (v : y = b) (f : hom b c)
  : cat_comp (idtomor u) f = cat_comp (idtomor (u @ v^)) (cat_comp (idtomor v) f).
Proof. destruct v, u. exact (ap (cat_comp _) (id_left f)^). Qed.

Section Street.

  Context {E B : PreCategory} (p : Functor E B).

  (** A Street lift of [f] lies over [f] up to an isomorphism
      [p e' ≅ b]. *)
  Definition StreetLift (e : E) {b : B} (f : hom b (p e)) : Type
    := {e' : E & {f' : hom e' e & {i : Iso (p e') b
         & (fmor p f' = cat_comp (iso_mor i) f) * IsCartesian p f'}}}.

  Definition IsStreetFibration : Type
    := forall (e : E) (b : B) (f : hom b (p e)), merely (StreetLift e f).

  Definition street_lift_cartesian_lift {e : E} {b : B} {f : hom b (p e)}
    (L : CartesianLift p e f) : StreetLift e f
    := (cl_ob L; (cl_mor L; (idtoiso (cl_base L);
         (cl_over L @ ap (fun w => cat_comp w f) (idtoiso_mor (cl_base L))^, cl_cart L)))).

  Definition isstreetfibration_isfibration (F : IsFibration p) : IsStreetFibration
    := fun e b f => Trunc_functor (-1) street_lift_cartesian_lift (F e b f).

  (** Two cartesian lifts of one map have isomorphic domains, over the
      composite of their base paths. *)
  Definition cartesian_lift_unique {e : E} {b : B} {f : hom b (p e)}
    (L L' : CartesianLift p e f) : Iso (cl_ob L) (cl_ob L').
  Proof.
    refine (cartesian_lift_iso p (cl_cart L) (cl_cart L') (idtoiso (cl_base L @ (cl_base L')^)) _).
    refine (cl_over L @ _ @ ap (cat_comp _) (cl_over L')^).
    refine (_ @ ap (fun w => cat_comp w _) (idtoiso_mor _)^).
    exact (idtomor_comp_concat (cl_base L) (cl_base L') f).
  Defined. (* data: the isomorphism is the factorisation of one lift through the other *)

  Lemma cartesian_lift_unique_comm {e : E} {b : B} {f : hom b (p e)}
    (L L' : CartesianLift p e f)
    : cat_comp (iso_mor (cartesian_lift_unique L L')) (cl_mor L') = cl_mor L.
  Proof. apply cartesian_lift_iso_comm. Qed.

End Street.

(** * 3. The identity functor *)

(** Over the identity functor [f] is its own lift. *)
Definition cleaving_identity (C : PreCategory) : Cleaving (functor_identity C)
  := fun e b f => Build_CartesianLift _ _ (functor_identity C) e b f
       b idpath f (id_left f)^ (iscartesian_identity f).

Example cleaving_identity_mor (C : PreCategory) (e b : C) (f : hom b e)
  : cl_mor (cleaving_identity C e b f) = f := idpath.

Lemma isfibration_identity (C : PreCategory) : IsFibration (functor_identity C).
Proof. exact (isfibration_cleaving (cleaving_identity C)). Qed.
