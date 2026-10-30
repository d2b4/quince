(** The standard universal Kripke model. A world is a consistent
    scoped context, one that does not derive [⊥], ordered as in
    [Logic/UniversalModel]; the domain at it is its terms. An atom is
    forced when it is not refuted to be merely G3-derivable ([¬¬]), and
    [⊥] is never forced, so the model is standard. A formula is usable
    at a world when adding it to any later consistent context derives
    nothing new up to [¬¬].

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory (extended
    version)", arXiv 2006.04399v2, Definition 51 and Lemma 52 (2) (p. 19), there with
    unscoped contexts and LJT derivations; here with
    [Logic/UniversalModel]'s scoped worlds and G3.

    Contents:
    1. Consistent worlds
    2. The model
    3. Usable formulas

    Layer: Logic.
    Dependencies: Logic Syntax, ContextIncl, NaturalDeduction,
    SequentG3, G3Structural, KripkeModel, KripkeSound, UniversalModel,
    KripkeComplete; TypeTheory Binding, Substitution; Hierarchy
    Operations, Notations, Orders, FinSets, List, ListLength; HoTT
    Basics, Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax ContextIncl NaturalDeduction SequentG3 G3Structural
  KripkeModel KripkeSound UniversalModel KripkeComplete.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section Standard.

  Context `{Funext} {Sg : FolSig}.

  (** * 1. Consistent worlds *)

  Definition Consistent (w : uworld Sg) : Type := g3i w.2 fbot -> Empty.

  (** The empty context in scope 0 is consistent, by soundness in a
      standard model. *)
  Example consistent_nil : Consistent ((0%nat; nil) : uworld Sg).
  Proof.
    intro d. pose proof (iskripkemodel_two_worlds (Sg := Sg)).
    exact (kripke_sound two_worlds (standard_exploding _ two_worlds_standard) (g3i_nd d)
             true (fun _ => tt) (kforce_ctx_nil _ _ _)).
  Qed.

  Definition cworld : Type := {w : uworld Sg & Consistent w}.

  Global Instance le_cworld : Le cworld := fun w v => w.1 ≤ v.1.

  Example le_cworld_unfold (w v : cworld) : (w ≤ v) = (w.1 ≤ v.1) := idpath.

  Global Instance ispreorder_cworld : IsPreOrder cworld.
  Proof.
    constructor.
    - intros w v. exact (preorder_mere (A := uworld Sg) w.1 v.1).
    - intro w. exact (reflexivity (R := le_uworld) w.1).
    - intros u v w h g. exact (transitivity (R := le_uworld) h g).
  Qed.

  (** * 2. The model *)

  Definition cmodel : KripkeInterp Sg cworld
    := {| kdom := fun w => term Sg w.1.1 ;
          kdom_map := fun w v h t => tlift h.1 t ;
          kfunc := fun w f xs => top (Sg := term_sig Sg) f xs ;
          kpred := fun w P xs => Build_HProp (~ ~ merely (g3i w.1.2 (fatom P xs))) ;
          kbot := fun w => Build_HProp Empty |}.

  Example cmodel_kpred (w : cworld) (P : fol_pred Sg)
    (xs : Fin (fol_pred_arity P) -> term Sg w.1.1)
    : (kpred cmodel w P xs : Type) = ~ ~ merely (g3i w.1.2 (fatom P xs))
    := idpath.

  Global Instance iskripkemodel_cmodel : IsKripkeModel Sg cworld cmodel.
  Proof.
    simple refine (Build_IsKripkeModel _ _ _ _ ispreorder_cworld _ _ _ _ _).
    - intros w h t. exact (tlift_refl h.1 t).
    - intros u v w h h' t. exact (tlift_tlift h.1 h'.1 _ t).
    - intros. reflexivity.
    - intros w v h P xs a k. apply a. intro d. strip_truncations.
      apply k. exact (g3i_uworld h d).
    - intros w v h e. exact e.
  Qed.

  Theorem cmodel_standard : IsStandard cmodel.
  Proof.
    intros w e. exact e.
  Qed.

  Lemma keval_cmodel {w : cworld} {m : nat} (t : term Sg m) (σ : Fin m -> term Sg w.1.1)
    : keval cmodel (w := w) t σ = subst t σ.
  Proof.
    induction t as [m x | m f ts IH]; cbn.
    - reflexivity.
    - exact (ap (top f) (path_forall _ _ (fun i => IH i σ))).
  Qed.

  (** * 3. Usable formulas *)

  (** [φ[σ]] adds nothing, up to [¬¬], to any later consistent context. *)
  Definition CUsable {m : nat} (φ : form Sg m) (w : cworld) (σ : Fin m -> term Sg w.1.1)
    : Type
    := forall (v : cworld) (h : w ≤ v) (χ : form Sg v.1.1),
         g3i (fsubst φ (ulift (w := w.1) (v := v.1) h σ) :: v.1.2) χ
         -> ~ ~ merely (g3i v.1.2 χ).

  Example cusable_fbot (w : cworld) (σ : Fin 0 -> term Sg w.1.1)
    : CUsable fbot w σ
      = forall (v : cworld) (h : w ≤ v) (χ : form Sg v.1.1),
          g3i (fbot :: v.1.2) χ -> ~ ~ merely (g3i v.1.2 χ)
    := idpath.

  (** A formula usable in the universal model is usable here. *)
  Lemma usable_cusable {m : nat} {φ : form Sg m} {w : cworld} {σ : Fin m -> term Sg w.1.1}
    (u : Usable φ w.1 σ) : CUsable φ w σ.
  Proof.
    intros v h χ d k. exact (k (u v.1 h χ d)).
  Qed.

  Lemma cusable_self {m : nat} {φ : form Sg m} {w : cworld} {σ : Fin m -> term Sg w.1.1}
    (u : CUsable φ w σ) (χ : form Sg w.1.1) (d : g3i (fsubst φ σ :: w.1.2) χ)
    : ~ ~ merely (g3i w.1.2 χ).
  Proof.
    apply (u w (reflexivity w) χ).
    refine (transport (fun ψ => g3i (ψ :: w.1.2) χ) _ d).
    exact (fsubst_ext φ _ _ (fun x => (tlift_refl _ (σ x))^)).
  Qed.

  Lemma cusable_mono {m : nat} {φ : form Sg m} {w : cworld} {σ : Fin m -> term Sg w.1.1}
    (u : CUsable φ w σ) (v : cworld) (h : w ≤ v)
    : CUsable φ v (ulift (w := w.1) (v := v.1) h σ).
  Proof.
    intros z g χ d. apply (u z (transitivity h g) χ).
    refine (transport (fun ψ => g3i (ψ :: z.1.2) χ) _ d).
    exact (fsubst_ext φ _ _ (fun x => tlift_tlift h.1 g.1 _ (σ x))).
  Qed.

  Lemma cusable_and_l {m : nat} {φ ψ : form Sg m} {w : cworld} {σ : Fin m -> term Sg w.1.1}
    (u : CUsable (fand φ ψ) w σ) : CUsable φ w σ.
  Proof.
    intros v h χ d. apply (u v h χ).
    refine (g3_andL (inlist_here _ _) (g3i_weaken d _ _)).
    exact (ctx_incl_cons _ (ctx_incl_trans (ctx_incl_tl _ _) (ctx_incl_tl _ _))).
  Qed.

  Lemma cusable_and_r {m : nat} {φ ψ : form Sg m} {w : cworld} {σ : Fin m -> term Sg w.1.1}
    (u : CUsable (fand φ ψ) w σ) : CUsable ψ w σ.
  Proof.
    intros v h χ d. apply (u v h χ).
    refine (g3_andL (inlist_here _ _) (g3i_weaken d _ _)).
    exact (ctx_incl_trans (ctx_incl_cons _ (ctx_incl_tl _ _)) (ctx_incl_tl _ _)).
  Qed.

End Standard.

Arguments cworld Sg : clear implicits.
