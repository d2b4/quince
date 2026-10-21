(** Unityped categories with families and the category with families of
    renamings. A category with families is unityped when each context
    has exactly one type. The renamings are the opposite of the scopes:
    contexts are numbers, a substitution from [n] to [m] is a renaming
    [Fin m -> Fin n], the one type is the point of the terminal
    presheaf, and the terms of arity [n] are the variables [Fin n],
    substituted by applying the renaming. The empty context is [0], and
    the comprehension of [n] is [n + 1], with [p] the inclusion of
    [Fin n] and [q] the last variable; a renaming from [Fin (n + 1)] is
    a renaming from [Fin n] with one more variable.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 5 (pages 10-11), a category with families
    with one type, here a [CwF] whose types are contractible, and
    Construction 2 of Proposition 1 (page 12), the presheaf of
    variables over the category of renamings.

    Contents:
    1. Unityped categories with families
    2. The category with families of renamings

    Layer: TypeTheory.
    Dependencies: CwF, SyntaxMonad; Categories Category, Functor,
    Terminal, Elements, Presheaf; HoTT Basics, Types,
    Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Terminal Elements Presheaf.
From Quince.TypeTheory Require Import CwF SyntaxMonad.

(** * 1. Unityped categories with families *)

Definition IsUnityped `{Funext} {C : PreCategory} (M : CwF C) : Type
  := forall Γ : C, Contr (cwf_ty M Γ).

Existing Class IsUnityped.

Global Instance contr_unityped_ty `{Funext} {C : PreCategory} (M : CwF C) {hM : IsUnityped M}
  (Γ : C) : Contr (cwf_ty M Γ)
  := hM Γ.

(** * 2. The category with families of renamings *)

Section Renaming.

  Context `{Funext}.

  (** Contexts are numbers; a substitution from [n] to [m] is a renaming
      [Fin m -> Fin n]. *)
  Definition renaming_precategory : PreCategory := opposite scope_precategory.

  Local Notation Ty := (terminal_presheaf renaming_precategory).

  Definition renaming_tm : Functor (elements Ty) hset_precategory.
  Proof.
    snapply (Build_Functor (elements Ty) hset_precategory (fun a => Build_HSet (Fin a.1))
               (fun a b f => f.1)).
    - exact _.
    - intro a. reflexivity.
    - intros a b c f g. reflexivity.
  Defined. (* data: substitution applies the renaming *)

  Example renaming_tm_subst {m n : renaming_precategory} (s : hom n m) (i : Fin m)
    : tm_subst Ty renaming_tm s (A := tt) i = s i := idpath.

  Lemma isterminal_renaming_zero : IsTerminal (C := renaming_precategory) 0%nat.
  Proof. intro n. change (Contr (Fin 0 -> Fin n)). exact _. Qed.

  (** A renaming from [Fin (n + 1)] is a renaming from [Fin n] with the
      image of the last variable. *)
  Definition renaming_ext_inv {n m : nat} (sa : {s : Fin n -> Fin m & Fin m})
    : Fin (S n) -> Fin m
    := sum_ind (fun _ => Fin m) sa.1 (fun _ => sa.2).

  Lemma isequiv_renaming_ext_map (n : renaming_precategory) (A : Ty n) (m : renaming_precategory)
    : IsEquiv (cwf_ext_map Ty renaming_tm (Γ := n) (E := S n) (A := A) fin_incl fin_last m).
  Proof.
    snapply (isequiv_adjointify _ renaming_ext_inv).
    - intros [s a]. reflexivity.
    - intro u. apply path_forall. intros [i | []]; reflexivity.
  Defined. (* computes: substitution extension adds the last variable *)

  Definition renaming_cwf : CwF renaming_precategory
    := Build_CwF _ renaming_precategory Ty renaming_tm 0%nat isterminal_renaming_zero
         (fun n _ => S n) (fun n _ => fin_incl) (fun n _ => fin_last) isequiv_renaming_ext_map.

  Global Instance isunityped_renaming : IsUnityped renaming_cwf
    := fun _ => contr_unit.

  (** [⟨s, i⟩] sends the last variable to [i]. *)
  Example renaming_pair_last {n m : nat} (s : Fin n -> Fin m) (i : Fin m)
    : cwf_pair renaming_cwf (Γ := n) (Δ := m) (A := tt) s i fin_last = i := idpath.

  Example renaming_p (n : nat) (i : Fin n) : cwf_p renaming_cwf n tt i = fin_incl i := idpath.

End Renaming.
