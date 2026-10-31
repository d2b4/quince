(** Terms of a first-order signature as morphisms between the powers
    of an object, in a category with a terminal object and chosen
    pullbacks. Given a morphism [X^k -> X] for each function symbol of
    arity [k] ([func]), with the powers of [Logic/FinitePowers], a term
    in scope [n] is a morphism [X^n -> X] ([tinterp_term]): a variable
    its projection, and [f(t₁, ..., t_k)] the tuple of the [tᵢ]
    followed by [func f]. A substitution [σ : Fin m -> term n] is the
    tuple [⟦σ⟧ : X^n -> X^m] of its terms ([tinterp_sub]).

    Substituting [σ] in a term composes with [⟦σ⟧]
    ([tinterp_term_subst]); renaming along the inclusion of scopes
    composes with the first projection ([tinterp_term_rename_incl]),
    so a lifted substitution is [⟦σ⟧ × 1] ([tinterp_sub_lift]). The
    interpretations of [Logic/RegularSemantics] and
    [Logic/HyperdoctrineSemantics] are instances; this was moved out
    of the first so that the second needs no regular category.

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 3: the
    interpretation (T1)-(T3) of terms (p. 13), and the term case of
    Lemma 3.4 (pp. 14-15).

    Contents:
    1. Terms
    2. Substitution in terms
    3. Examples

    Layer: Logic.
    Dependencies: FinitePowers, ExtensionSquare, Syntax, Subobject;
    TypeTheory Binding, Substitution; Categories Category, Terminal;
    Hierarchy FinSets; HoTT Basics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import FinSets.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Categories Require Import Category Terminal.
From Quince.Logic Require Import Syntax Subobject FinitePowers ExtensionSquare.

(** * 1. Terms *)

Section Terms.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (X : C)
    {Sg : FolSig} (func : forall f : fol_func Sg, hom (fpow tz PB X (fol_func_arity f)) X).

  Local Notation pw := (fpow tz PB X).

  Fixpoint tinterp_term {n : nat} (t : term Sg n) : hom (pw n) X
    := match t in Tm _ n return hom (pw n) X with
       | @tvar _ _ x => fpow_proj tz PB X x
       | @top _ _ f ts => cat_comp (ftuple tz PB X (fun i => tinterp_term (ts i))) (func f)
       end.

  (** The tuple of a substitution's terms. *)
  Definition tinterp_sub {m n : nat} (σ : Fin m -> term Sg n) : hom (pw n) (pw m)
    := ftuple tz PB X (fun x => tinterp_term (σ x)).

End Terms.

(** * 2. Substitution in terms *)

Section Substitution.

  Context `{Funext} {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (X : C)
    {Sg : FolSig} (func : forall f : fol_func Sg, hom (fpow tz PB X (fol_func_arity f)) X).

  Local Notation tinterp_term := (tinterp_term tz PB X func).
  Local Notation tinterp_sub := (tinterp_sub tz PB X func).

  Theorem tinterp_term_subst {m : nat} (t : term Sg m) {n : nat} (σ : Fin m -> term Sg n)
    : tinterp_term (subst t σ) = cat_comp (tinterp_sub σ) (tinterp_term t).
  Proof.
    revert n σ. induction t as [m x | m f ts IH]; intros n σ.
    - exact (ftuple_proj tz PB X _ x)^.
    - refine (_ @ (assoc _ _ _)^).
      refine (ap (fun w => cat_comp w (func f)) _).
      refine (_ @ (ftuple_comp tz PB X _ _)^).
      apply ftuple_ext. intro i. exact (IH i n σ).
  Qed.

  Lemma tinterp_term_rename_incl {n : nat} (t : term Sg n)
    : tinterp_term (rename t fin_incl) = cat_comp (pbpr1 tz PB) (tinterp_term t).
  Proof.
    refine (ap tinterp_term (rename_as_subst t fin_incl) @ tinterp_term_subst _ _ @ _).
    exact (ap (fun w => cat_comp w _) (ftuple_fproj_incl tz PB X)).
  Qed.

  (** A lifted substitution is [⟦σ⟧ × 1]. *)
  Lemma tinterp_sub_lift {m n : nat} (σ : Fin m -> term Sg n)
    : tinterp_sub (lift_sub 1 σ) = fext tz PB X (tinterp_sub σ).
  Proof.
    refine (ap (fun w => pbpair tz PB w _) _).
    refine (_ @ (ftuple_comp tz PB X _ _)^).
    apply ftuple_ext. intro x. exact (tinterp_term_rename_incl (σ x)).
  Qed.

End Substitution.

(** * 3. Examples *)

Example tinterp_term_var {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (X : C)
  {Sg : FolSig} (func : forall f : fol_func Sg, hom (fpow tz PB X (fol_func_arity f)) X)
  {n : nat} (x : Fin n)
  : tinterp_term tz PB X func (tvar x : term Sg n) = fpow_proj tz PB X x := idpath.

Example tinterp_sub_unfold {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  (X : C) {Sg : FolSig} (func : forall f : fol_func Sg, hom (fpow tz PB X (fol_func_arity f)) X)
  {m n : nat} (σ : Fin m -> term Sg n)
  : tinterp_sub tz PB X func σ = ftuple tz PB X (fun x => tinterp_term tz PB X func (σ x))
  := idpath.
