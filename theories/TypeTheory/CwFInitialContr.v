(** Initiality of the renamings and of the free simply typed category
    with families, with uniqueness as equality of strict morphisms. Over
    a category whose objects form a set, every strict morphism from the
    renamings to a unityped category with families [M] is the morphism
    [renaming_mor] of [CwFRenamingInitial], so the type of such
    morphisms is contractible. Likewise every strict morphism from the
    free category with families over [B] that sends each base type in
    the empty context to [I A] is [free_mor] of [FreeSCwFInitial], and
    the type of such morphisms, paired with that condition, is
    contractible. Both follow from the agreement those files prove along
    the paths of contexts, by [CwFMorPath.path_cwfmor].

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Proposition 1 (page 12): the category of small ucwfs
    and strict cwf-morphisms has an initial object; and Proposition 4
    (page 18): for every set [B] the category of small scwfs with an
    interpretation of [B], and strict morphisms commuting with it, has an
    initial object. "Small" is read as a category whose objects form a
    set. A ucwf here is a category with families whose types are
    contractible ([IsUnityped]), and the target of Proposition 4 need
    not be simply typed, as in the files it builds on.

    Contents:
    1. The renamings (Proposition 1)
    2. The free simply typed one (Proposition 4)

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF CwFMorphism CwFTransport CwFRenaming UnitypedTuples
  CwFMorPath CwFRenamingInitial FreeSCwF FreeSCwFInitial.

(** * 1. The renamings (Proposition 1) *)

Section Renaming.

  Context `{Funext} {C : PreCategory} `{IsHSet (cat_ob C)} (M : CwF C) {hM : IsUnityped M}.

  (** Every strict morphism from the renamings is [renaming_mor]. *)
  Theorem renaming_mor_unique (G : CwFMor renaming_cwf M) : G = renaming_mor M.
  Proof.
    refine (path_cwfmor G (renaming_mor M) (cm_ctx_path M G) _ _ _).
    - intros n A e. apply path_contr.
    - intros n m s e f.
      refine (_ @ cm_subst_unique M G s).
      exact (ap011 (fun a b => hom_transport a b _) (path_ishprop _ _) (path_ishprop _ _)).
    - intros n [[] i] e.
      refine (ap (fun a => transport _ a _) (path_ishprop e (cm_ctx_path M G n)) @ _).
      exact (cm_var_unique M G n i @ (ucast_total M _ _)^).
  Qed.

  (** The renamings are initial: the strict morphisms from them form a
      contractible type. *)
  Global Instance contr_cwfmor_renaming : Contr (CwFMor renaming_cwf M)
    := Build_Contr _ (renaming_mor M) (fun G => (renaming_mor_unique G)^).

  Example center_cwfmor_renaming : center (CwFMor renaming_cwf M) = renaming_mor M := idpath.

End Renaming.

(** * 2. The free simply typed one (Proposition 4) *)

Section Free.

  Context `{Funext} {C : PreCategory} `{IsHSet (cat_ob C)} (M : CwF C) {B : HSet}
    (I : B -> cwf_ty M (cwf_empty M)).

  (** A strict morphism from the free one commuting with the
      interpretations of [B]. *)
  Definition FreeInterpMor : Type
    := { G : CwFMor (free_scwf B) M
       & forall A : B, transport (fun Z => cwf_ty M Z) (cm_empty G) (cm_ty G (Γ := nil) A) = I A }.

  (** Every strict morphism from the free one commuting with [I] is
      [free_mor]. *)
  Theorem free_mor_unique (G : CwFMor (free_scwf B) M)
    (hG : forall A : B, transport (fun Z => cwf_ty M Z) (cm_empty G) (cm_ty G (Γ := nil) A) = I A)
    : G = free_mor M I.
  Proof.
    refine (path_cwfmor G (free_mor M I) (free_cm_ctx_path M I G hG) _ _ _).
    - intros Γ A e. exact (free_cm_ty_closed M I G hG e A).
    - intros Δ Γ s e f.
      refine (_ @ free_cm_subst_unique M I G hG s).
      exact (ap011 (fun a b => hom_transport a b _) (path_ishprop _ _) (path_ishprop _ _)).
    - intros Γ [A v] e.
      refine (ap (fun a => transport _ a _) (path_ishprop e (free_cm_ctx_path M I G hG Γ)) @ _).
      exact (free_cm_var_unique M I G hG Γ A v).
  Qed.

  (** The free one is initial: the strict morphisms from it commuting
      with [I] form a contractible type. *)
  Global Instance contr_free_interp_mor : Contr FreeInterpMor.
  Proof.
    apply (Build_Contr _ (free_mor M I; free_mor_interp M I)).
    intros [G hG]. apply path_sigma_hprop. exact (free_mor_unique G hG)^.
  Defined. (* data: its centre is computed with, in [center_free_interp_mor] *)

  Example center_free_interp_mor : (center FreeInterpMor).1 = free_mor M I := idpath.

End Free.
