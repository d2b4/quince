(** Where two strict morphisms of categories with families agree. For
    [G1 G2 : CwFMor M0 M], a type [A] over [X] agrees when [G1 A],
    carried along any path [G1 X = G2 X], is [G2 A]; a term agrees with
    its type in the same way, and a substitution [s : Y -> X] when
    [G1 s], carried along paths [G1 Y = G2 Y] and [G1 X = G2 X], is
    [G2 s]. The objects of [M]'s category form a set, so such a path is
    unique when it exists. The empty context and a comprehension whose
    parts agree have paths; identities, composites and every
    substitution into [1] agree; type and term substitution preserve
    agreement; and the base type agrees when both morphisms preserve
    it. [p], [q] and substitutions into a comprehension are in
    [CwFMorAgreeExt]; the unit, identity, Π- and Σ-types in
    [CwFMorAgreeUnitId], [CwFMorAgreePi] and [CwFMorAgreeSigma].

    Original, toward the uniqueness half of Castellan, Clairambault and
    Dybjer, "Categories with families: unityped, simply typed,
    dependently typed", arXiv 1904.00827v2, Theorem 10 (page 43): the
    term model is initial in the category of "small cwfs and strict
    cwf-morphisms" (page 10) with the structures. Small categories have
    a set of objects, which is the hypothesis here.

    Contents:
    1. Agreement
    2. Contexts
    3. Substitutions
    4. Types and terms

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFMorphism, CwFTransport,
    CwFMorUnitId, CwFMorSigma; Categories Category, Functor, Elements;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFMorphism CwFTransport CwFMorUnitId
  CwFMorSigma.

(** A substitution carried along paths of its ends, composed. *)
Lemma hom_transport_comp {C : PreCategory} {X X' Y Y' Z Z' : C} (e : X = X') (f : Y = Y')
  (g : Z = Z') (u : hom X Y) (v : hom Y Z)
  : hom_transport e g (cat_comp u v) = cat_comp (hom_transport e f u) (hom_transport f g v).
Proof. destruct e, f, g. reflexivity. Qed.

Lemma hom_transport_id {C : PreCategory} {X X' : C} (e : X = X')
  : hom_transport e e (cat_id X) = cat_id X'.
Proof. destruct e. reflexivity. Qed.

Section Agree.

  Context `{Funext} {C0 C : PreCategory} {M0 : CwF C0} {M : CwF C} `{IsHSet (cat_ob C)}
    (G1 G2 : CwFMor M0 M).

  Local Notation Ty := (cwf_ty M).
  Local Notation TT := (total_tm_ob M).
  Local Notation sub := (total_tm_fmor M).
  Local Notation F1 := (cm_fun G1).
  Local Notation F2 := (cm_fun G2).

  (** * 1. Agreement *)

  Definition AgreeTy {X : C0} (A : cwf_ty M0 X) : Type
    := forall e : F1 X = F2 X, transport (fun Z => Ty Z) e (cm_ty G1 A) = cm_ty G2 A.

  (** A term with its type. *)
  Definition AgreeTot {X : C0} (z : total_tm_ob M0 X) : Type
    := forall e : F1 X = F2 X, transport TT e (cm_total G1 z) = cm_total G2 z.

  Definition AgreeSub {Y X : C0} (s : hom Y X) : Type
    := forall (e : F1 Y = F2 Y) (f : F1 X = F2 X), hom_transport e f (fmor F1 s) = fmor F2 s.

  Example agree_ty_unfold {X : C0} (A : cwf_ty M0 X)
    : AgreeTy A = forall e : F1 X = F2 X, transport (fun Z => Ty Z) e (cm_ty G1 A) = cm_ty G2 A
    := idpath.

  Example agree_sub_unfold {Y X : C0} (s : hom Y X)
    : AgreeSub s = forall (e : F1 Y = F2 Y) (f : F1 X = F2 X),
        hom_transport e f (fmor F1 s) = fmor F2 s
    := idpath.

  Example agree_tot_unfold {X : C0} (z : total_tm_ob M0 X)
    : AgreeTot z = forall e : F1 X = F2 X, transport TT e (cm_total G1 z) = cm_total G2 z
    := idpath.

  Global Instance ishprop_agree_ty {X : C0} (A : cwf_ty M0 X) : IsHProp (AgreeTy A).
  Proof. unfold AgreeTy. exact _. Qed.

  Global Instance ishprop_agree_tot {X : C0} (z : total_tm_ob M0 X) : IsHProp (AgreeTot z).
  Proof. unfold AgreeTot. exact _. Qed.

  Global Instance ishprop_agree_sub {Y X : C0} (s : hom Y X) : IsHProp (AgreeSub s).
  Proof. unfold AgreeSub. exact _. Qed.

  (** A term's type agrees when the term does. *)
  Lemma agree_tot_ty {X : C0} {z : total_tm_ob M0 X} (h : AgreeTot z) : AgreeTy z.1.
  Proof.
    intro e. refine (_ @ ap pr1 (h e)). destruct e. reflexivity.
  Qed.

  (** * 2. Contexts *)

  Definition agree_empty : F1 (cwf_empty M0) = F2 (cwf_empty M0)
    := cm_empty G1 @ (cm_empty G2)^.

  Example agree_empty_unfold : agree_empty = cm_empty G1 @ (cm_empty G2)^ := idpath.

  Definition agree_ext {X : C0} {A : cwf_ty M0 X} (eX : F1 X = F2 X) (hA : AgreeTy A)
    : F1 (cwf_ext M0 X A) = F2 (cwf_ext M0 X A)
    := cm_ext G1 X A @ ext_path M eX _ _ (hA eX) @ (cm_ext G2 X A)^.

  Example agree_ext_unfold {X : C0} {A : cwf_ty M0 X} (eX : F1 X = F2 X) (hA : AgreeTy A)
    : agree_ext eX hA = cm_ext G1 X A @ ext_path M eX _ _ (hA eX) @ (cm_ext G2 X A)^ := idpath.

  (** * 3. Substitutions *)

  Lemma agree_id (X : C0) : AgreeSub (cat_id X).
  Proof.
    intros e f. destruct (path_ishprop e f).
    exact (ap (hom_transport e e) (fmor_id F1 X) @ hom_transport_id e @ (fmor_id F2 X)^).
  Qed.

  Lemma agree_comp {Z Y X : C0} {u : hom Z Y} {v : hom Y X} (eY : F1 Y = F2 Y) (hu : AgreeSub u)
    (hv : AgreeSub v) : AgreeSub (cat_comp u v).
  Proof.
    intros e f.
    refine (ap (hom_transport e f) (fmor_comp F1 u v) @ hom_transport_comp e eY f _ _ @ _).
    exact (ap011 cat_comp (hu e eY) (hv eY f) @ (fmor_comp F2 u v)^).
  Qed.

  (** Every substitution into [1] agrees, [F2 1] being terminal. *)
  Lemma agree_bang {Y : C0} (s : hom Y (cwf_empty M0)) : AgreeSub s.
  Proof.
    intros e f.
    exact (@path_contr _
             (transport (fun Z => Contr (hom (F2 Y) Z)) (cm_empty G2)^ (cwf_empty_terminal M _))
             _ _).
  Qed.

  (** * 4. Types and terms *)

  Lemma agree_ty_sub {Y X : C0} {s : hom Y X} {A : cwf_ty M0 X} (eX : F1 X = F2 X)
    (hA : AgreeTy A) (hs : AgreeSub s) : AgreeTy (ty_subst (cwf_ty M0) s A).
  Proof.
    intro e. refine (ap (transport _ e) (cm_ty_subst G1 s A) @ _).
    refine (ty_subst_transport M e eX _ _ @ _).
    exact (ap011 (ty_subst Ty) (hs e eX) (hA eX) @ (cm_ty_subst G2 s A)^).
  Qed.

  Lemma agree_tot_sub {Y X : C0} {s : hom Y X} {z : total_tm_ob M0 X} (eX : F1 X = F2 X)
    (hz : AgreeTot z) (hs : AgreeSub s) : AgreeTot (total_tm_fmor M0 s z).
  Proof.
    intro e. refine (ap (transport TT e) (cm_total_fmor G1 s z) @ _).
    refine (sub_transport M e eX _ _ @ _).
    exact (ap011 sub (hs e eX) (hz eX) @ (cm_total_fmor G2 s z)^).
  Qed.

  (** The base type, when both morphisms preserve it. *)
  Lemma agree_base {ob0 : cwf_ty M0 (cwf_empty M0)} {ob : Ty (cwf_empty M)}
    (h1 : PreservesBase G1 ob0 ob) (h2 : PreservesBase G2 ob0 ob) : AgreeTy ob0.
  Proof.
    intro e. destruct (path_ishprop agree_empty e). unfold agree_empty.
    refine (transport_pp (fun Z => Ty Z) _ _ _ @ _). refine (ap _ h1 @ _).
    refine (ap _ h2^ @ _). exact (transport_Vp (fun Z => Ty Z) _ _).
  Qed.

End Agree.
