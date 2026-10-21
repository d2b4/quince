(** The simply typed λ-terms up to βη-conversion as a simply typed
    category with families with a ⇒-structure. Over a set [B] of base
    types, contexts are lists of simple types, the comprehension of [Γ]
    by [A] being [A :: Γ]; a substitution from [Δ] to [Γ] sends each
    variable of [Γ] to a class of terms of [Δ] of its type, and
    composition is substitution of classes. The types are the simple
    types in every context, and the terms of [A] in [Γ] the classes of
    terms. Abstraction is the ⇒-structure: its inverse sends [c] to
    [c[p] q], an inverse by β and η.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Proposition 7, Construction 2 (page 28): the
    construction of Proposition 4 with the terms [var], [λ], [ap]
    quotiented by βη-conversion; substitutions are here functions on
    the variables rather than tuples.

    Contents:
    1. The precategory of contexts
    2. The category with families
    3. The ⇒-structure

    Layer: TypeTheory.
    Dependencies: CwF, SimplyTyped, CwFArrow, SimpleTypes, SimpleLambda,
    SimpleLambdaSubst, SimpleConversion, SimpleLambdaQuot, FreeSCwF;
    Categories Category, Functor, Terminal, Elements, Presheaf;
    Hierarchy Operations, Notations; HoTT Basics, Types,
    Colimits.Quotient, Spaces.List.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Terminal Elements Presheaf.
From Quince.TypeTheory Require Import CwF SimplyTyped CwFArrow SimpleTypes FreeSCwF SimpleLambda
  SimpleLambdaSubst SimpleConversion SimpleLambdaQuot.

Section Lambda.

  Context `{Funext} (B : HSet).

  Local Notation T := (stype_hset B).
  Local Notation Q := (qtm B).

  (** * 1. The precategory of contexts *)

  #[local] Instance hom_lctx : Hom (list T) := fun Δ Γ => QSub Γ Δ.
  #[local] Instance catid_lctx : CatId (list T) := fun Γ A v => qcl (lvar v).
  #[local] Instance catcomp_lctx : CatComp (list T) := fun Θ Δ Γ u s A v => qsubst (s A v) u.

  #[local] Instance isprecategory_lctx : IsPreCategory (list T).
  Proof.
    snapply Build_IsPreCategory.
    - intros Δ Γ. unfold hom, hom_lctx, QSub. exact _.
    - intros Δ Γ s. apply path_forall; intro A; apply path_forall; intro v. exact (qsubst_var _).
    - intros Δ Γ s. reflexivity.
    - intros Ξ Θ Δ Γ u s t. apply path_forall; intro A; apply path_forall; intro v.
      exact (qsubst_qsubst _ _ _).
  Qed.

  Definition lctx_precategory : PreCategory := Build_PreCategory (list T) _ _ _ _.

  Example lctx_comp_var {Θ Δ Γ : lctx_precategory} (u : hom Θ Δ) (s : hom Δ Γ) (A : T)
    (v : fvar Γ A) : (cat_comp u s : QSub Γ Θ) A v = qsubst (s A v) u
    := idpath.

  (** * 2. The category with families *)

  Local Notation Ty := (constant_presheaf lctx_precategory T).

  Definition ltm_fmor {a b : elements Ty} (f : hom a b) : Q a.1 a.2 -> Q b.1 b.2
    := fun t => transport (Q b.1) f.2 (qsubst t f.1).

  Definition ltm_functor : Functor (elements Ty) hset_precategory.
  Proof.
    srefine (Build_Functor (elements Ty) hset_precategory
               (fun a => Build_HSet (Q a.1 a.2)) (@ltm_fmor) _ _).
    - intros [Γ A]. apply path_forall. intro t. exact (qsubst_var t).
    - intros [Γ A] [Δ A'] [Θ A''] [s e] [u e']. cbn in s, u, e, e'.
      destruct e, e'. apply path_forall. intro t. exact (qsubst_qsubst t _ _)^.
  Defined. (* data: substitution of classes *)

  Example ltm_subst {Γ Δ : lctx_precategory} (s : hom Δ Γ) (A : T) (t : Q Γ A)
    : tm_subst Ty ltm_functor s (A := A) t = qsubst t s := idpath.

  Lemma isterminal_lctx_nil : IsTerminal (C := lctx_precategory) nil.
  Proof.
    intro Δ. snapply Build_Contr.
    - intros A v. destruct v.
    - intro s. apply path_forall; intro A; apply path_forall; intro v. destruct v.
  Qed.

  (** [p : A :: Γ -> Γ], the weakened variables. *)
  Definition lp (Γ : list T) (A : T) : QSub Γ (cons A Γ)
    := fun A' v => qcl (lvar (inl v : fvar (cons A Γ) A')).

  Example lp_var (Γ : list T) (A A' : T) (v : fvar Γ A')
    : lp Γ A A' v = qcl (lvar (inl v : fvar (cons A Γ) A')) := idpath.

  (** [⟨s, a⟩], the inverse of the comprehension. *)
  Definition lpair {Δ Γ : list T} {A : T} (s : QSub Γ Δ) (a : Q Δ A) : QSub (cons A Γ) Δ
    := fun A' v => match v with
                   | inl v => s A' v
                   | inr e => transport (Q Δ) e a
                   end.

  Example lpair_last {Δ Γ : list T} {A : T} (s : QSub Γ Δ) (a : Q Δ A)
    : lpair s a A (inr idpath) = a := idpath.

  Lemma isequiv_lambda_ext_map (Γ : lctx_precategory) (A : T) (Δ : lctx_precategory)
    : IsEquiv (cwf_ext_map Ty ltm_functor (E := cons A Γ) (A := A) (lp Γ A) (qcl lzero) Δ).
  Proof.
    snapply (isequiv_adjointify _ (fun sa => lpair sa.1 sa.2 : hom Δ (cons A Γ))).
    - intros [s a]. reflexivity.
    - intro u. apply path_forall; intro A'; apply path_forall; intros [v | e].
      + reflexivity.
      + destruct e. reflexivity.
  Defined. (* data: [cwf_pair] computes to [lpair] *)

  Definition lambda_cwf : CwF lctx_precategory
    := Build_CwF _ lctx_precategory Ty ltm_functor nil isterminal_lctx_nil (fun Γ A => cons A Γ)
         lp (fun Γ A => qcl lzero) isequiv_lambda_ext_map.

  Example lambda_cwf_pair {Γ Δ : lctx_precategory} (A : T) (s : hom Δ Γ) (a : Q Δ A)
    : cwf_pair lambda_cwf (A := A) s a = lpair s a := idpath.

  (** Its types are the simple types in every context. *)
  Example lambda_closed_ty (Γ : lctx_precategory) (A : T) : closed_ty lambda_cwf Γ A = A
    := idpath.

  Lemma issimplytyped_lambda : IsSimplyTyped lambda_cwf.
  Proof. intro Γ. exact (isequiv_idmap T). Qed.

  (** * 3. The ⇒-structure *)

  (** Substituting a term of a closed type is substituting its class. *)
  Lemma lambda_closed_tm_subst {Γ Δ : lctx_precategory} (s : hom Δ Γ) {A : T} (t : Q Γ A)
    : closed_tm_subst lambda_cwf s (A := A) t = qsubst t s.
  Proof.
    unfold closed_tm_subst.
    exact (ap (fun e => transport (fun A' => Q Δ A') e (qsubst t s)) (path_ishprop _ idpath)).
  Qed.

  Lemma lambda_cweaken {Γ Δ : lctx_precategory} (s : hom Δ Γ) (A : T)
    : forall A' v, (cweaken lambda_cwf s A : QSub (cons A Γ) (cons A Δ)) A' v
                   = qlift_sub s A A' v.
  Proof.
    unfold cweaken. rewrite (path_ishprop (closed_ty_subst lambda_cwf s A) idpath).
    intros A' [v | e]; cbn.
    - exact (qren_as_qsubst _ _)^.
    - destruct e. reflexivity.
  Qed.

  Definition lambda_unlam {Γ : list T} {A A' : T} (c : Q Γ (tarr A A')) : Q (cons A Γ) A'
    := qapp (qren c (wk_ren Γ A)) (qcl lzero).

  Example lambda_unlam_qcl {Γ : list T} {A A' : T} (c : ltm B Γ (tarr A A'))
    : lambda_unlam (qcl c) = qcl (lapp (lren c (wk_ren Γ A)) lzero) := idpath.

  Lemma lambda_unlam_qlam {Γ : list T} {A A' : T} (b : Q (cons A Γ) A')
    : lambda_unlam (qlam b) = b.
  Proof.
    revert b. srapply Quotient_ind_hprop. intro b.
    refine (qcl_conv (cv_beta (lren b (llift_ren (wk_ren Γ A) A)) lzero) @ ap qcl _).
    unfold linst. rewrite lren_as_lsubst, lsubst_lsubst. refine (_ @ lsubst_lvar b).
    apply lsubst_ext. intros A0 [v | e]; cbn; [reflexivity | destruct e; reflexivity].
  Qed.

  Definition lambda_arrow : ArrowStr lambda_cwf.
  Proof.
    snapply (@Build_ArrowStr _ _ lambda_cwf (fun A A' : T => tarr A A') (fun Γ A A' => qlam)).
    - intros Γ A A'. exact (isequiv_adjointify qlam lambda_unlam qeta lambda_unlam_qlam).
    - intros Γ Δ s A A' b. refine (lambda_closed_tm_subst s _ @ qsubst_qlam b s @ _).
      apply ap. refine (_ @ (lambda_closed_tm_subst (cweaken lambda_cwf s A) b)^).
      apply qsubst_ext. intros A0 v. exact (lambda_cweaken s A A0 v)^.
  Defined. (* data: the ⇒-structure *)

  Example lambda_arrow_ty (A A' : T) : arr_ty lambda_arrow A A' = tarr A A' := idpath.

End Lambda.
