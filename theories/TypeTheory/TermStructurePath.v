(** Isomorphic term-structures are equal, under Univalence. An
    isomorphism of term-structures over [X] is a family of equivalences
    [Tm(Γ) <~> Tm'(Γ)], natural in [Γ], preserving the typing and
    sending each generic term to the generic term. The proof inducts on
    the family: the pairs of a family of sets [G] and equivalences
    [Tm(Γ) <~> G(Γ)] form a contractible type, so it is enough to treat
    the identity equivalences, where the conditions say the action on
    maps, the typing and the generic terms agree pointwise, and what is
    left is property.

    Original, following Ahrens, Lumsdaine and Voevodsky, "Categorical
    structures for type theory in univalent foundations", arXiv
    1705.04310v2, Construction 3.17 (page 9), "for this result ... we
    rely essentially on the univalence axiom": this is the step that
    uses it. Univalence enters only through [equiv_path_trunctype].

    Contents:
    1. Isomorphisms of term-structures
    2. Families of sets with equivalences
    3. Isomorphic term-structures are equal

    Layer: TypeTheory.
    Dependencies: Categories Category, Functor, NaturalTransformation;
    TypeTheory CwF, NaturalModel, TypeCategory, TermStructure; Hierarchy
    Operations, Notations; HoTT Basics, Types, Universes.HSet,
    Universes.TruncType.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Universes.HSet Universes.TruncType.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation.
From Quince.TypeTheory Require Import CwF NaturalModel TypeCategory TermStructure.

(** * 1. Isomorphisms of term-structures *)

Section Isos.

  Context `{Funext} {C : PreCategory} {X : ObjExt C}.

  Local Notation Ty := (ox_ty X).

  Definition TsIso (T T' : TermStr X) : Type
    := {α : forall Γ : C, ts_tm T Γ <~> ts_tm T' Γ &
         (forall (Γ Γ' : C) (f : hom Γ' Γ) (t : ts_tm T Γ),
            α Γ' (ty_subst (ts_tm T) f t) = ty_subst (ts_tm T') f (α Γ t))
         * (forall (Γ : C) (t : ts_tm T Γ), ts_typing T' Γ (α Γ t) = ts_typing T Γ t)
         * (forall (Γ : C) (A : Ty Γ), α _ (ts_te T Γ A) = ts_te T' Γ A)}.

  Definition tsiso_id (T : TermStr X) : TsIso T T
    := (fun Γ => equiv_idmap; ((fun _ _ _ _ => idpath, fun _ _ => idpath), fun _ _ => idpath)).

  Example tsiso_id_component (T : TermStr X) (Γ : C) (t : ts_tm T Γ) : (tsiso_id T).1 Γ t = t
    := idpath.

End Isos.

(** * 2. Families of sets with equivalences *)

Section TermStructurePath.

  Context `{Univalence} {C : PreCategory} {X : ObjExt C} (T : TermStr X).

  Local Notation Ty := (ox_ty X).

  Lemma contr_tm_equiv_family : Contr {G : C -> HSet & forall Γ : C, ts_tm T Γ <~> G Γ}.
  Proof.
    refine (contr_equiv' _ (equiv_sig_coind (fun _ => HSet) (fun Γ B => ts_tm T Γ <~> B))^-1).
    snapply contr_forall. intro Γ.
    refine (contr_equiv' {B : HSet & ts_tm T Γ = B} _).
    apply equiv_functor_sigma_id. intro B. exact (equiv_inverse (equiv_path_trunctype _ _)).
  Qed.

  (** What the identity case proves, for any family with equivalences:
      a term-structure on the family, whose action, typing and generic
      terms the equivalences carry from [T], is [T]. *)
  Definition TsTransfer (W : {G : C -> HSet & forall Γ : C, ts_tm T Γ <~> G Γ}) : Type
    := forall (fm : forall a b : opposite C, hom a b -> hom (W.1 a : hset_precategory) (W.1 b))
         (fid : forall a : opposite C, fm a a (cat_id a) = cat_id (W.1 a : hset_precategory))
         (fcomp : forall (a b c : opposite C) (f : hom a b) (g : hom b c),
            fm a c (cat_comp f g) = cat_comp (fm a b f) (fm b c g))
         (typ : NatTrans (Build_Functor (opposite C) hset_precategory W.1 fm fid fcomp) Ty)
         (te : forall (Γ : C) (A : Ty Γ), W.1 (ox_ext X Γ A))
         (over : forall (Γ : C) (A : Ty Γ), typ _ (te Γ A) = ty_subst Ty (ox_proj X Γ A) A)
         (repn : forall (Γ : C) (A : Ty Γ) (d : C),
            IsEquiv (repn_map typ (ox_proj X Γ A) (te Γ A) (over Γ A) d)),
       (forall (Γ Γ' : C) (f : hom Γ' Γ) (t : ts_tm T Γ),
          W.2 Γ' (ty_subst (ts_tm T) f t) = fm Γ Γ' f (W.2 Γ t))
       -> (forall (Γ : C) (t : ts_tm T Γ), typ Γ (W.2 Γ t) = ts_typing T Γ t)
       -> (forall (Γ : C) (A : Ty Γ), W.2 _ (ts_te T Γ A) = te Γ A)
       -> T = Build_TermStr _ C X (Build_Functor (opposite C) hset_precategory W.1 fm fid fcomp)
                typ te over repn.

  Definition tm_equiv_center : {G : C -> HSet & forall Γ : C, ts_tm T Γ <~> G Γ}
    := (fobj (ts_tm T); fun Γ => equiv_idmap).

  Example tm_equiv_center_family : tm_equiv_center.1 = fobj (ts_tm T) := idpath.

  Lemma tstransfer_center : TsTransfer tm_equiv_center.
  Proof.
    unfold TsTransfer, tm_equiv_center; cbn.
    destruct T as [[G fm0 fid0 fcomp0] [typ0 typn0] te0 over0 repn0]; cbn.
    intros fm fid fcomp [typ typn] te over repn hfm htyp hte.
    assert (p : fm0 = fm).
    { apply path_forall; intro a. apply path_forall; intro b. apply path_forall; intro f.
      apply path_forall; intro t. exact (hfm a b f t). }
    destruct p.
    assert (p : typ0 = typ).
    { apply path_forall; intro Γ. apply path_forall; intro t. exact (htyp Γ t)^. }
    destruct p.
    assert (p : te0 = te).
    { apply path_forall; intro Γ. apply path_forall; intro A. exact (hte Γ A). }
    destruct p.
    destruct (path_ishprop fid0 fid), (path_ishprop fcomp0 fcomp), (path_ishprop typn0 typn).
    destruct (path_ishprop over0 over), (path_ishprop repn0 repn).
    reflexivity.
  Qed.

  (** * 3. Isomorphic term-structures are equal *)

  Theorem path_tsiso (T' : TermStr X) (i : TsIso T T') : T = T'.
  Proof.
    destruct T' as [[G fm fid fcomp] typ te over repn].
    destruct i as [α [[hfm htyp] hte]].
    exact (transport TsTransfer (@path_contr _ contr_tm_equiv_family tm_equiv_center (G; α)) tstransfer_center
             fm fid fcomp typ te over repn hfm htyp hte).
  Qed.

End TermStructurePath.
