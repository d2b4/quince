(** The syntax of a binding signature as a relative monad. Scopes form a
    precategory whose objects are numbers and whose morphisms from [m]
    to [n] are the renamings [Fin m -> Fin n]; it includes into sets by
    [Fin]. The terms of a signature whose operations form a set are a
    relative monad on that inclusion: the unit sends a variable to
    itself as a term and the Kleisli extension of [σ : Fin m -> Tm n] is
    substitution by [σ], so the three laws are [Substitution]'s. The
    functor of the relative monad is renaming, and its Kleisli category
    has the scopes as objects and the substitutions as morphisms,
    composed by substituting.

    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, Example
    2.4 (page 5): the well-scoped λ-terms a relative monad on [Fin] in
    sets, here for any signature; the Kleisli category of section 2.3
    (page 8).

    Contents:
    1. Scopes and their inclusion into sets
    2. The syntax relative monad
    3. Renaming and the Kleisli category of substitutions

    Layer: TypeTheory.
    Dependencies: Binding, Substitution, TermSet; Categories Category,
    Functor, RelativeMonad, RelativeKleisli; HoTT Basics, Types,
    Spaces.Nat.Core, Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Categories Require Import Category Functor RelativeMonad RelativeKleisli.
From Quince.TypeTheory Require Import Binding Substitution TermSet.

(** * 1. Scopes and their inclusion into sets *)

Section Scopes.

  Context `{Funext}.

  #[local] Instance hom_scope : Hom nat := fun m n => Fin m -> Fin n.
  #[local] Instance catid_scope : CatId nat := fun n => idmap.
  #[local] Instance catcomp_scope : CatComp nat := fun l m n ρ ρ' => ρ' o ρ.

  #[local] Instance isprecategory_scope : IsPreCategory nat.
  Proof.
    snapply Build_IsPreCategory; intros.
    - unfold hom, hom_scope. exact _.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.

  (** Scopes and renamings. *)
  Definition scope_precategory : PreCategory := Build_PreCategory nat _ _ _ _.

  Definition fin_functor : Functor scope_precategory hset_precategory.
  Proof.
    snapply (Build_Functor scope_precategory hset_precategory (fun n => Build_HSet (Fin n))
               (fun m n ρ => ρ)).
    - exact _.
    - intro n. reflexivity.
    - intros l m n ρ ρ'. reflexivity.
  Defined. (* data: the relative monad below is on it, and its Examples compute *)

  Example fin_functor_fmor (m n : nat) (ρ : hom (A := scope_precategory) m n)
    : fmor fin_functor ρ = ρ
    := idpath.

End Scopes.

(** * 2. The syntax relative monad *)

Section SyntaxMonad.

  Context `{Funext} (Sg : BindingSig) `{IsHSet (sig_op Sg)}.

  Definition syntax_relmonad : RelMonad fin_functor.
  Proof.
    snapply (Build_RelMonad scope_precategory hset_precategory fin_functor
               (fun n => Build_HSet (Tm Sg n)) (fun n => tvar)
               (fun m n σ t => subst t σ)).
    - exact _.
    - intros m n σ. reflexivity.
    - intro m. apply path_forall. exact subst_var.
    - intros l m n σ τ. apply path_forall. intro t. exact (subst_subst t σ τ).
  Defined. (* data: renaming and the Kleisli category below compute with it *)

  (** * 3. Renaming and the Kleisli category of substitutions *)

  (** The functor of the relative monad is renaming. *)
  Lemma syntax_relmonad_fmor {m n : nat} (ρ : Fin m -> Fin n) (t : Tm Sg m)
    : fmor (relmonad_functor syntax_relmonad) ρ t = rename t ρ.
  Proof. exact (rename_as_subst t ρ)^. Qed.

  (** Scopes and substitutions. *)
  Definition syntax_kleisli : PreCategory := rel_kleisli syntax_relmonad.

  Example syntax_kleisli_comp (l m n : nat) (σ : Fin l -> Tm Sg m) (τ : Fin m -> Tm Sg n)
    (x : Fin l)
    : @cat_comp syntax_kleisli _ _ (rkl (C := scope_precategory) l) (rkl (C := scope_precategory) m)
        (rkl (C := scope_precategory) n) σ τ x = subst (σ x) τ
    := idpath.

End SyntaxMonad.

(** In the λ-calculus, the functor of the relative monad weakens
    [λy. z y] past a new variable, sending the free [z] along. *)
Example syntax_relmonad_rename `{Funext}
  : lam_tree (fmor (relmonad_functor (syntax_relmonad lam_sig)) (a := 1%nat) (b := 2%nat) inl
                (lam_abs (lam_app (tvar var1) (tvar var0))))
    = lt_abs (lt_app (lt_var 2) (lt_var 0))
  := idpath.
