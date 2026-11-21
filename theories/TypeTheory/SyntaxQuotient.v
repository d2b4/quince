(** The terms of a binding signature up to conversion, as a relative
    monad. For axioms [Ax] stable under substitution, the terms of scope
    [n] up to the conversion [sconv Ax] they generate form a set, the
    quotient. Substituting a substitution of classes [σ : Fin m -> Tm/∼]
    in a class is defined on representatives: by [FinQuotient], a map
    from substitutions of terms that respects conversion variable by
    variable descends to substitutions of classes, since a scope has
    finitely many variables. The classes of the variables and this
    substitution are a relative monad on [Fin], and taking classes is a
    relative monad morphism from the syntax ([SyntaxMonad]). When every
    axiom of [Ax] is a conversion of [Ax'], the classes of [Ax] map to
    those of [Ax'] by a relative monad morphism.

    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, Example
    2.4 (page 5): "the relative monads [Lamβ] and [Lamβη] over [Jf]"
    obtained "by quotienting over β-equality (resp. βη-equality)", here
    for any signature and any axioms stable under substitution; the
    quotient is HoTT's set quotient. The morphisms between the
    quotients are not in the paper.

    Contents:
    1. Terms up to conversion
    2. Substitution of classes
    3. The relative monad
    4. Morphisms from the syntax and between quotients

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import FinSets FinQuotient.
From Quince.Categories Require Import Category RelativeMonad RelativeMonadMor.
From Quince.TypeTheory Require Import Binding Substitution SyntaxMonad SyntaxConversion.

(** * 1. Terms up to conversion *)

Section Quot.

  Context `{Funext} {Sg : BindingSig} (Ax : forall n : nat, Tm Sg n -> Tm Sg n -> Type).

  Definition qterm (n : nat) : Type := Quotient (@sconv Sg Ax n).

  Global Instance ishset_qterm (n : nat) : IsHSet (qterm n) := _.

  Definition qcls {n : nat} (t : Tm Sg n) : qterm n := class_of _ t.

  Definition qcls_conv {n : nat} {s t : Tm Sg n} (h : sconv Ax s t) : qcls s = qcls t
    := qglue h.

  (** * 2. Substitution of classes *)

  Context (hAx : AxSubstStable Ax).

  (** Substituting terms in a class. *)
  Definition qbind_rep {m n : nat} (σ : Fin m -> Tm Sg n) : qterm m -> qterm n
    := Quotient_rec _ _ (fun t => qcls (subst t σ))
         (fun s t h => qcls_conv (sconv_subst Ax hAx h σ)).

  Example qbind_rep_qcls {m n : nat} (σ : Fin m -> Tm Sg n) (t : Tm Sg m)
    : qbind_rep σ (qcls t) = qcls (subst t σ)
    := idpath.

  Lemma qbind_rep_compat {m n : nat}
    : FinCompatible (B := fun _ : Fin m => Tm Sg n) (fun _ => @sconv Sg Ax n) qbind_rep.
  Proof.
    intros σ σ' h. apply path_forall. srapply Quotient_ind_hprop. intro t.
    exact (qcls_conv (subst_sconv Ax hAx t σ σ' h)).
  Qed.

  (** Substituting classes in a class. *)
  Definition qbind {m n : nat} (σ : Fin m -> qterm n) : qterm m -> qterm n
    := fin_quotient_rec (B := fun _ : Fin m => Tm Sg n) (fun _ => @sconv Sg Ax n)
         qbind_rep qbind_rep_compat σ.

  Lemma qbind_qcls {m n : nat} (σ : Fin m -> Tm Sg n) (t : Tm Sg m)
    : qbind (fun x => qcls (σ x)) (qcls t) = qcls (subst t σ).
  Proof.
    exact (ap10 (fin_quotient_rec_beta (B := fun _ : Fin m => Tm Sg n)
                   (fun _ => @sconv Sg Ax n) qbind_rep qbind_rep_compat σ) (qcls t)).
  Qed.

  (** A statement about substitutions of classes holds when it holds
      for the classes of substitutions of terms. *)
  Definition qsub_ind_hprop {m n : nat} (P : (Fin m -> qterm n) -> Type)
    `{forall σ, IsHProp (P σ)} (h : forall σ : Fin m -> Tm Sg n, P (fun x => qcls (σ x)))
    : forall σ, P σ
    := fin_quotient_ind_hprop m (B := fun _ : Fin m => Tm Sg n) (fun _ => @sconv Sg Ax n) P h.

  Lemma qbind_compose_qcls {l m n : nat} (σ : Fin l -> Tm Sg m) (τ : Fin m -> Tm Sg n)
    : (fun x => qbind (fun y => qcls (τ y)) (qcls (σ x))) = (fun x => qcls (subst (σ x) τ)).
  Proof. apply path_forall. intro x. exact (qbind_qcls τ (σ x)). Qed.

  (** * 3. The relative monad *)

  Definition quot_relmonad : RelMonad fin_functor.
  Proof.
    snapply (Build_RelMonad scope_precategory hset_precategory fin_functor
               (fun n => Build_HSet (qterm n)) (fun n x => qcls (tvar x))
               (fun m n σ => qbind σ)).
    - exact _.
    - intros m n. cbn.
      refine (qsub_ind_hprop (fun σ => (fun x => qbind σ (qcls (tvar x))) = σ) _).
      intro σ. apply path_forall. intro x. exact (qbind_qcls σ (tvar x)).
    - intro m. apply path_forall. srapply Quotient_ind_hprop. intro t.
      exact (qbind_qcls tvar t @ ap qcls (subst_var t)).
    - intros l m n.
      refine (qsub_ind_hprop (fun σ => forall τ, _) _). intro σ.
      refine (qsub_ind_hprop _ _). intro τ. cbn.
      unfold catcomp_hset. rewrite (qbind_compose_qcls σ τ).
      apply path_forall. srapply Quotient_ind_hprop. intro t. cbn.
      rewrite qbind_qcls, qbind_qcls, qbind_qcls.
      exact (ap qcls (subst_subst t σ τ)).
  Defined. (* data: its unit and Kleisli extension compute *)

  Example quot_relmonad_eta (n : nat) (x : Fin n)
    : r_eta quot_relmonad n x = qcls (tvar x)
    := idpath.

  Example quot_relmonad_bind {m n : nat} (σ : Fin m -> qterm n)
    : r_bind quot_relmonad (c := m) (d := n) σ = qbind σ
    := idpath.

  (** * 4. Morphisms from the syntax and between quotients *)

  (** Taking classes. *)
  Theorem qcls_relmonadmor `{IsHSet (sig_op Sg)}
    : IsRelMonadMor (syntax_relmonad Sg) quot_relmonad (fun n => qcls).
  Proof.
    split.
    - intro c. reflexivity.
    - intros c d k. apply path_forall. intro t. exact (qbind_qcls k t).
  Qed.

  Definition qcls_mor `{IsHSet (sig_op Sg)} : RelMonadMor (syntax_relmonad Sg) quot_relmonad
    := ((fun n => qcls); qcls_relmonadmor).

  Example qcls_mor_apply `{IsHSet (sig_op Sg)} (n : nat) (t : Tm Sg n)
    : qcls_mor.1 n t = qcls t
    := idpath.

End Quot.

Arguments qcls {Sg} Ax {n} t.
Arguments qcls_conv {Sg} Ax {n s t} h.
Arguments qbind {_ Sg Ax} hAx {m n} σ.
Arguments qbind_qcls {_ Sg Ax} hAx {m n} σ t.
Arguments quot_relmonad {_ Sg} Ax hAx.

Section Coarser.

  Context `{Funext} {Sg : BindingSig} (Ax Ax' : forall n : nat, Tm Sg n -> Tm Sg n -> Type)
    (hAx : AxSubstStable Ax) (hAx' : AxSubstStable Ax')
    (hle : forall n s t, Ax n s t -> sconv Ax' s t).

  Lemma sconv_coarser {n : nat} {s t : Tm Sg n} (h : sconv Ax s t) : sconv Ax' s t.
  Proof.
    induction h as [n s t a | n t | n s t _ IH | n s t u _ IH1 _ IH2 | n c ts ts' _ IH].
    - exact (hle _ s t a).
    - exact (sc_refl _ _).
    - exact (sc_sym _ _ _ IH).
    - exact (sc_trans _ _ _ _ IH1 IH2).
    - exact (sc_top _ c _ _ IH).
  Qed.

  (** A class of [Ax] lies in one class of [Ax']. *)
  Definition qcoarsen {n : nat} : qterm Ax n -> qterm Ax' n
    := Quotient_rec _ _ (fun t => qcls Ax' t) (fun s t h => qcls_conv Ax' (sconv_coarser h)).

  Example qcoarsen_qcls {n : nat} (t : Tm Sg n) : qcoarsen (qcls Ax t) = qcls Ax' t
    := idpath.

  Theorem qcoarsen_relmonadmor
    : IsRelMonadMor (quot_relmonad Ax hAx) (quot_relmonad Ax' hAx') (fun n => qcoarsen).
  Proof.
    split.
    - intro c. reflexivity.
    - intros c d. cbn.
      refine (qsub_ind_hprop Ax (fun k => _ = _) _). intro k.
      apply path_forall. srapply Quotient_ind_hprop. intro t. cbn.
      exact (qbind_qcls hAx' k t @ ap qcoarsen (qbind_qcls hAx k t)^).
  Qed.

  Definition qcoarsen_mor : RelMonadMor (quot_relmonad Ax hAx) (quot_relmonad Ax' hAx')
    := ((fun n => qcoarsen); qcoarsen_relmonadmor).

End Coarser.
