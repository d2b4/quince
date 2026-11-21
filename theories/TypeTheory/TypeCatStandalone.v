(** Split type-categories as one record. Definition 3.3 of Ahrens,
    Lumsdaine and Voevodsky gives a split type-category on [C] as: a
    set [Ty(Γ)] for each [Γ]; an object [Γ.A] with [π_A : Γ.A -> Γ];
    reindexing [f* : Ty(Γ) -> Ty(Γ')] for [f : Γ' -> Γ]; a map
    [q(f, A) : Γ'.f*A -> Γ.A] whose square over [f] is a pullback; and
    the split laws, equalities [e : 1*A = A] and [e' : (f'·f)*A = f'*f*A]
    with [q(1, A) = Δ_e] and [q(f'·f, A) = Δ_e' · q(f', f*A) · q(f, A)],
    where [Δ_e] is the map [Γ.B -> Γ.A] that [e : B = A] induces.
    [TypeCategory] regroups the same data as an object extension
    structure, whose types are a presheaf, with a q-morphism structure
    over it. The two are equivalent.

    Original, following Ahrens, Lumsdaine and Voevodsky, "Categorical
    structures for type theory in univalent foundations", arXiv
    1705.04310v2, Definitions 3.2 and 3.3 (page 6), Problem 3.9 and
    Construction 3.10 (page 8), "simply a matter of wrangling Π- and
    Σ-types". The record lists the data, items (1) to (5), before the
    conditions (6) to (9); [Δ_e] is [idtomor] of [ap (Γ.-) e], as
    Definition 3.2 has it.

    Contents:
    1. Standalone split type-categories
    2. To and from the regrouped form
    3. The equivalence

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Equalizer.
From Quince.TypeTheory Require Import CwF TypeCategory.

(** * 1. Standalone split type-categories *)

Record TypeCatStandalone `{Funext} (C : PreCategory) := {
  sa_ty : C -> HSet ;
  sa_ext : forall Γ : C, sa_ty Γ -> C ;
  sa_proj : forall (Γ : C) (A : sa_ty Γ), hom (sa_ext Γ A) Γ ;
  sa_reind : forall (Γ Γ' : C), hom Γ' Γ -> sa_ty Γ -> sa_ty Γ' ;
  sa_q : forall (Γ Γ' : C) (f : hom Γ' Γ) (A : sa_ty Γ),
    hom (sa_ext Γ' (sa_reind Γ Γ' f A)) (sa_ext Γ A) ;
  sa_pullback : forall (Γ Γ' : C) (f : hom Γ' Γ) (A : sa_ty Γ),
    IsPullback (sa_proj Γ A) f (sa_q Γ Γ' f A) (sa_proj Γ' (sa_reind Γ Γ' f A)) ;
  sa_reind_id : forall (Γ : C) (A : sa_ty Γ), sa_reind Γ Γ (cat_id Γ) A = A ;
  sa_q_id : forall (Γ : C) (A : sa_ty Γ),
    sa_q Γ Γ (cat_id Γ) A = idtomor (ap (sa_ext Γ) (sa_reind_id Γ A)) ;
  sa_reind_comp : forall (Γ Γ' Γ'' : C) (f : hom Γ' Γ) (f' : hom Γ'' Γ') (A : sa_ty Γ),
    sa_reind Γ Γ'' (cat_comp f' f) A = sa_reind Γ' Γ'' f' (sa_reind Γ Γ' f A) ;
  sa_q_comp : forall (Γ Γ' Γ'' : C) (f : hom Γ' Γ) (f' : hom Γ'' Γ') (A : sa_ty Γ),
    sa_q Γ Γ'' (cat_comp f' f) A
    = cat_comp (idtomor (ap (sa_ext Γ'') (sa_reind_comp Γ Γ' Γ'' f f' A)))
        (cat_comp (sa_q Γ' Γ'' f' (sa_reind Γ Γ' f A)) (sa_q Γ Γ' f A)) }.

Arguments sa_ty {_ C} S Γ : rename.
Arguments sa_ext {_ C} S Γ A : rename.
Arguments sa_proj {_ C} S Γ A : rename.
Arguments sa_reind {_ C} S {Γ Γ'} f A : rename.
Arguments sa_q {_ C} S {Γ Γ'} f A : rename.

(** [Δ_e] by matching on [e] is [idtomor] of [ap (Γ.-) e]. *)
Lemma ext_delta_idtomor `{Funext} {C : PreCategory} (X : ObjExt C) {Γ : C}
  {A B : ox_ty X Γ} (e : B = A) : ext_delta X e = idtomor (ap (ox_ext X Γ) e).
Proof. destruct e. reflexivity. Qed.

(** * 2. To and from the regrouped form *)

Section Regroup.

  Context `{Funext} {C : PreCategory}.

  (** The presheaf of types of a standalone split type-category. *)
  Definition sa_ty_presheaf (S : TypeCatStandalone C) : Functor (opposite C) hset_precategory
    := Build_Functor (opposite C) hset_precategory (sa_ty S)
         (fun Γ Γ' f => sa_reind S (Γ := Γ) (Γ' := Γ') f)
         (fun Γ => path_forall _ _ (sa_reind_id _ S Γ))
         (fun Γ Γ' Γ'' f f' => path_forall _ _ (sa_reind_comp _ S Γ Γ' Γ'' f f')).

  Definition sa_objext (S : TypeCatStandalone C) : ObjExt C
    := @Build_ObjExt _ C (sa_ty_presheaf S) (sa_ext S) (sa_proj S).

  Definition sa_qmor (S : TypeCatStandalone C) : QMor (sa_objext S).
  Proof.
    snapply (@Build_QMor _ _ (sa_objext S) (fun Γ Γ' f A => sa_q S f A)).
    - exact (sa_pullback _ S).
    - intros Γ A. refine (sa_q_id _ S Γ A @ _).
      refine (_ @ (ext_delta_idtomor (sa_objext S) _)^).
      exact (ap (fun e => idtomor (ap (sa_ext S Γ) e)) (path_ishprop _ _)).
    - intros Γ Γ' Γ'' f f' A. refine (sa_q_comp _ S Γ Γ' Γ'' f f' A @ _).
      refine (ap (fun g => cat_comp g _) _).
      refine (_ @ (ext_delta_idtomor (sa_objext S) _)^).
      exact (ap (fun e => idtomor (ap (sa_ext S Γ'') e)) (path_ishprop _ _)).
  Defined. (* data: its maps are [sa_q] *)

  Definition standalone_to_regrouped (S : TypeCatStandalone C) : SplitTypeCat C
    := @Build_SplitTypeCat _ C (sa_objext S) (sa_qmor S).

  Definition regrouped_to_standalone (T : SplitTypeCat C) : TypeCatStandalone C.
  Proof.
    pose (X := stc_objext T). pose (Z := stc_qmor T).
    snapply (@Build_TypeCatStandalone _ C (ox_ty X) (ox_ext X) (ox_proj X)
               (fun Γ Γ' f A => ty_subst (ox_ty X) f A) (fun Γ Γ' f A => qm_q Z f A)
               (fun Γ Γ' f A => qm_pullback Z f A) (fun Γ A => ty_subst_id (ox_ty X) A) _
               (fun Γ Γ' Γ'' f f' A => ty_subst_comp (ox_ty X) f' f A) _).
    - intros Γ A. exact (qm_id Z Γ A @ ext_delta_idtomor X _).
    - intros Γ Γ' Γ'' f f' A. exact (qm_comp Z f f' A @ ap (fun g => cat_comp g _) (ext_delta_idtomor X _)).
  Defined. (* data: the fields are read off *)

  Example standalone_to_regrouped_q (S : TypeCatStandalone C) {Γ Γ' : C} (f : hom Γ' Γ)
    (A : sa_ty S Γ) : qm_q (stc_qmor (standalone_to_regrouped S)) f A = sa_q S f A := idpath.

  Example regrouped_to_standalone_reind (T : SplitTypeCat C) {Γ Γ' : C} (f : hom Γ' Γ)
    (A : ox_ty (stc_objext T) Γ)
    : sa_reind (regrouped_to_standalone T) f A = ty_subst (ox_ty (stc_objext T)) f A := idpath.

End Regroup.

(** * 3. The equivalence *)

Section Equivalence.

  Context `{Funext} {C : PreCategory}.

  (** Split type-categories whose presheaves differ only in the proofs
      of the functor laws are equal when their q-morphisms agree. *)
  Lemma path_splittypecat_laws (Ty0 : opposite C -> hset_precategory)
    (r : forall a b : opposite C, hom a b -> hom (Ty0 a) (Ty0 b))
    (pid pid' : forall a, r a a (cat_id a) = cat_id (Ty0 a))
    (pc pc' : forall a b c (f : hom a b) (g : hom b c), r a c (cat_comp f g) = cat_comp (r a b f) (r b c g))
    (ext : forall Γ : C, Ty0 Γ -> C) (proj : forall (Γ : C) (A : Ty0 Γ), hom (ext Γ A) Γ)
    (Z : QMor (@Build_ObjExt _ C (Build_Functor _ _ Ty0 r pid pc) ext proj))
    (Z' : QMor (@Build_ObjExt _ C (Build_Functor _ _ Ty0 r pid' pc') ext proj))
    (e : forall (Γ Γ' : C) (f : hom Γ' Γ) (A : Ty0 Γ), qm_q Z f A = qm_q Z' f A)
    : @Build_SplitTypeCat _ C (@Build_ObjExt _ C (Build_Functor _ _ Ty0 r pid pc) ext proj) Z
      = @Build_SplitTypeCat _ C (@Build_ObjExt _ C (Build_Functor _ _ Ty0 r pid' pc') ext proj) Z'.
  Proof.
    destruct (path_ishprop pid pid'), (path_ishprop pc pc').
    apply ap. apply path_qmor. exact e.
  Qed.

  Lemma regrouped_standalone_regrouped (T : SplitTypeCat C)
    : standalone_to_regrouped (regrouped_to_standalone T) = T.
  Proof.
    destruct T as [[[Ty0 r pid pc] ext proj] Z].
    unfold standalone_to_regrouped, sa_objext, sa_ty_presheaf. cbn.
    simple refine (path_splittypecat_laws _ _ _ _ _ _ _ _ _ _ _). intros; reflexivity.
  Qed.

  (** Standalone split type-categories with the same data are equal:
      the conditions are properties. *)
  Lemma path_standalone_laws (ty : C -> HSet) (ext : forall Γ : C, ty Γ -> C)
    (proj : forall (Γ : C) (A : ty Γ), hom (ext Γ A) Γ)
    (reind : forall (Γ Γ' : C), hom Γ' Γ -> ty Γ -> ty Γ')
    (q : forall (Γ Γ' : C) (f : hom Γ' Γ) (A : ty Γ), hom (ext Γ' (reind Γ Γ' f A)) (ext Γ A))
    (pb : forall (Γ Γ' : C) (f : hom Γ' Γ) (A : ty Γ),
      IsPullback (proj Γ A) f (q Γ Γ' f A) (proj Γ' (reind Γ Γ' f A)))
    (rid rid' : forall (Γ : C) (A : ty Γ), reind Γ Γ (cat_id Γ) A = A)
    (qid : forall (Γ : C) (A : ty Γ), q Γ Γ (cat_id Γ) A = idtomor (ap (ext Γ) (rid Γ A)))
    (qid' : forall (Γ : C) (A : ty Γ), q Γ Γ (cat_id Γ) A = idtomor (ap (ext Γ) (rid' Γ A)))
    (rcomp rcomp' : forall (Γ Γ' Γ'' : C) (f : hom Γ' Γ) (f' : hom Γ'' Γ') (A : ty Γ),
      reind Γ Γ'' (cat_comp f' f) A = reind Γ' Γ'' f' (reind Γ Γ' f A))
    (qcomp : forall (Γ Γ' Γ'' : C) (f : hom Γ' Γ) (f' : hom Γ'' Γ') (A : ty Γ),
      q Γ Γ'' (cat_comp f' f) A
      = cat_comp (idtomor (ap (ext Γ'') (rcomp Γ Γ' Γ'' f f' A)))
          (cat_comp (q Γ' Γ'' f' (reind Γ Γ' f A)) (q Γ Γ' f A)))
    (qcomp' : forall (Γ Γ' Γ'' : C) (f : hom Γ' Γ) (f' : hom Γ'' Γ') (A : ty Γ),
      q Γ Γ'' (cat_comp f' f) A
      = cat_comp (idtomor (ap (ext Γ'') (rcomp' Γ Γ' Γ'' f f' A)))
          (cat_comp (q Γ' Γ'' f' (reind Γ Γ' f A)) (q Γ Γ' f A)))
    : @Build_TypeCatStandalone _ C ty ext proj reind q pb rid qid rcomp qcomp
      = @Build_TypeCatStandalone _ C ty ext proj reind q pb rid' qid' rcomp' qcomp'.
  Proof.
    destruct (path_ishprop rid rid'), (path_ishprop rcomp rcomp').
    destruct (path_ishprop qid qid'), (path_ishprop qcomp qcomp').
    reflexivity.
  Qed.

  Lemma standalone_regrouped_standalone (S : TypeCatStandalone C)
    : regrouped_to_standalone (standalone_to_regrouped S) = S.
  Proof.
    destruct S as [ty ext proj reind q pb rid qid rcomp qcomp].
    unfold regrouped_to_standalone. cbn.
    simple refine (path_standalone_laws _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  Qed.

  (** Problem 3.9: standalone and regrouped split type-categories are
      equivalent. *)
  Theorem equiv_standalone_regrouped : TypeCatStandalone C <~> SplitTypeCat C.
  Proof.
    exact (equiv_adjointify standalone_to_regrouped regrouped_to_standalone
             regrouped_standalone_regrouped standalone_regrouped_standalone).
  Defined. (* data: the maps compute *)

  Example equiv_standalone_regrouped_apply (S : TypeCatStandalone C)
    : equiv_standalone_regrouped S = standalone_to_regrouped S := idpath.

End Equivalence.
