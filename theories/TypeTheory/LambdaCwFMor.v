(** The strict morphism from the λ-terms up to βη to a category with
    families with a ⇒-structure and an interpretation [I] of the base
    types. Since convertible terms have equal interpretations
    ([LambdaInterp]), the interpretation is defined on classes and
    commutes with substitution of classes. The morphism sends a list
    [Γ] to [⟦Γ⟧], a simple type [A] in [Γ] to the closed type [⟦A⟧] in
    [⟦Γ⟧], a class of terms to its interpretation and a substitution to
    the tuple of the interpretations of its terms. It preserves the
    empty context and comprehension on the nose, sends each base type
    in the empty context to [I b], and preserves the ⇒-structure: it
    sends [A ⇒ A'] to [⟦A⟧ ⇒ ⟦A'⟧], abstraction to abstraction and
    application to application.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 22 and Proposition 7 (pages 27-28): a
    strict cwf-morphism preserving ⇒-structure, [F(A ⇒ B) = F A ⇒ F B]
    and [F(ap(c, a)) = ap(F c, F a)], and commuting with the
    interpretation of the base types; its uniqueness, which makes the
    syntax initial, is [LambdaCwFInitial].

    Contents:
    1. The interpretation of classes
    2. The strict morphism
    3. Preservation of the interpretation and of ⇒

    Layer: TypeTheory.
    Dependencies: CwF, CwFMorphism, CwFTransport, CwFWeaken,
    NaturalModelCwF, SimplyTyped, CwFArrow, SimplyTypedTuples, FreeSCwF,
    SimpleTypes, SimpleLambda, SimpleLambdaSubst, SimpleLambdaQuot,
    LambdaCwF, LambdaInterp; Categories Category, Functor, Elements;
    Hierarchy Operations, Notations; HoTT Basics, Types,
    Truncations.Core, Colimits.Quotient, Spaces.List.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFMorphism CwFTransport CwFWeaken NaturalModelCwF
  SimplyTyped CwFArrow FreeSCwF SimplyTypedTuples SimpleTypes SimpleLambda SimpleLambdaSubst
  SimpleLambdaQuot LambdaCwF LambdaInterp.

Section Mor.

  Context `{Funext} {C : PreCategory} (M : CwF C) (P : ArrowStr M) {B : HSet}
    (I : B -> cwf_ty M (cwf_empty M)).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation T := (stype_hset B).
  Local Notation L := (lctx_precategory B).
  Local Notation ity := (ity P I).
  Local Notation sty X A := (closed_ty M X (ity A)).
  Local Notation sctx := (sctx M (B := T) ity).
  Local Notation svar := (svar M (B := T) ity).
  Local Notation stuple := (stuple M (B := T) ity).

  (** * 1. The interpretation of classes *)

  Definition qinterp {Γ : list T} {A : T} : qtm B Γ A -> Tm (sctx Γ; sty (sctx Γ) A)
    := Quotient_rec _ _ (interp P I) (fun t t' h => interp_conv M P I h).

  Example qinterp_qcl {Γ : list T} {A : T} (t : ltm B Γ A) : qinterp (qcl t) = interp P I t
    := idpath.

  (** A substitution of classes as a tuple. *)
  Definition qtuple {Γ Δ : list T} (σ : QSub Γ Δ) : hom (sctx Δ) (sctx Γ)
    := stuple Γ (fun A v => qinterp (σ A v)).

  Example qtuple_var (Γ : list T) : qtuple (fun A v => qcl (lvar v)) = stuple Γ (svar Γ)
    := idpath.

  Theorem qinterp_qsubst {Γ Δ : list T} {A : T} (t : qtm B Γ A) (σ : QSub Γ Δ)
    : qinterp (qsubst t σ) = closed_tm_subst M (qtuple σ) (qinterp t).
  Proof.
    revert t. srapply Quotient_ind_hprop. intro t.
    pose proof (qsub_merely_rep σ) as hσ. strip_truncations. destruct hσ as [σ' hσ].
    refine (ap qinterp (qsubst_rep_reps t σ σ' hσ) @ interp_lsubst M P I t σ' @ _).
    apply (ap (fun u => closed_tm_subst M u _)). apply (stuple_ext M P I).
    intros A0 v. exact (ap qinterp (hσ A0 v)).
  Qed.

  (** * 2. The strict morphism *)

  Definition lambda_functor : Functor L C.
  Proof.
    snapply (Build_Functor L C sctx (fun Δ Γ (σ : QSub Γ Δ) => qtuple σ)).
    - intro Γ. exact (stuple_svar_id M ity Γ).
    - intros Θ Δ Γ u s. refine (_ @ (stuple_comp M ity Γ _ _)^). apply (stuple_ext M P I).
      intros A v. exact (qinterp_qsubst (s A v) u).
  Defined. (* data: the morphism's action on substitutions *)

  Example lambda_functor_ob (Γ : L) (A : T)
    : lambda_functor (cons A Γ) = cwf_ext M (sctx Γ) (sty (sctx Γ) A)
    := idpath.

  Lemma lambda_mor_tm_subst (Γ Δ : L) (s : hom Δ Γ) (A : T) (a : qtm B Γ A)
    : transport (fun T => Tm (sctx Δ; T)) (closed_ty_subst M (qtuple s) (ity A))^
        (qinterp (qsubst a s))
      = tm_subst Ty Tm (qtuple s) (qinterp a).
  Proof.
    apply (total_path_transport M).
    refine (ap (stot M ity) (qinterp_qsubst a s) @ _).
    exact (stot_subst M ity _ _).
  Qed.

  Definition lambda_mor : CwFMor (lambda_cwf B) M.
  Proof.
    snapply (@Build_CwFMor _ _ _ (lambda_cwf B) M lambda_functor (fun Γ A => sty (sctx Γ) A)
               (fun Γ Δ s A => (closed_ty_subst M _ _)^) (fun Γ A => qinterp)
               lambda_mor_tm_subst idpath (fun Γ A => idpath)).
    intros Γ A. cbn. apply (path_cwf_ext_data M); cbn.
    - exact (sp_stuple M ity Γ A)^.
    - refine (total_transport_fwd M _ _ @ _). exact (stot_sq M ity Γ A).
  Defined. (* data: the morphism's maps are computed with *)

  Example lambda_mor_ext (Γ : L) (A : T) : cm_ext lambda_mor Γ A = idpath := idpath.

  (** * 3. Preservation of the interpretation and of ⇒ *)

  (** It sends the base type [b] in the empty context to [I b]. *)
  Lemma lambda_mor_interp (b : B) : cm_ty lambda_mor (Γ := nil) (tbase b) = I b.
  Proof. exact (closed_ty_empty M (I b)). Qed.

  (** [F(A ⇒ A') = F A ⇒ F A'], at closed types. *)
  Example lambda_mor_arr (Γ : L) (A A' : T)
    : cm_ty lambda_mor (Γ := Γ) (tarr A A') = closed_ty M (sctx Γ) (arr_ty P (ity A) (ity A'))
    := idpath.

  Lemma lambda_mor_lam {Γ : L} {A A' : T} (b : qtm B (cons A Γ) A')
    : cm_tm lambda_mor (A := tarr A A') (qlam b) = arr_lam P (cm_tm lambda_mor (A := A') b).
  Proof. revert b. srapply Quotient_ind_hprop. intro b. reflexivity. Qed.

  (** [F(ap(c, a)) = ap(F c, F a)]. *)
  Lemma lambda_mor_app {Γ : L} {A A' : T} (c : qtm B Γ (tarr A A')) (a : qtm B Γ A)
    : cm_tm lambda_mor (A := A') (qapp c a)
      = arr_app P (cm_tm lambda_mor (A := tarr A A') c) (cm_tm lambda_mor (A := A) a).
  Proof.
    revert c. srapply Quotient_ind_hprop. intro c.
    revert a. srapply Quotient_ind_hprop. intro a. reflexivity.
  Qed.

End Mor.
