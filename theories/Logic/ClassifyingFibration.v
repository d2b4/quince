(** The classifying fibration of a single-sorted first-order theory.
    The base [Cl(Σ)] ([tmcat]) has the scopes [n] as objects; a morphism
    [m -> n] is an [n]-tuple of terms in scope [m], the identity is the
    tuple of variables and composition is substitution. Over [n] the
    fibre ([lfib_form]) is the formulas in scope [n], ordered by mere
    derivability from the theory [T]; reindexing along a tuple is
    substitution ([lfib_rx]). This is an indexed preorder
    ([isindexedpreorder_lfib]), and its total category with the
    projection is the fibration [L(Σ, T) -> Cl(Σ)] ([lfib_total],
    [lfib_proj]), cloven by substitution ([lfib_cleaving]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), section 4.3, pp. 246-248: the classifying
    fibration [L(Σ, Π, A)] over [Cl(Σ)], whose fibred preorder
    structure "is given by derivability of the sequent [Γ | φ ⊢ ψ]
    from the axioms in [A]" (p. 248). Differences: the signature is
    single-sorted, as [Logic/Syntax]'s [FolSig] is, so a context is
    its length, where Jacobs's contexts are typed; his total category
    has the propositions in context, which here are the pairs
    [(n; φ)]. That [L(Σ, T)] is a
    first-order fibration (Jacobs's Example 4.2.2) is not proved here.

    Contents:
    1. The base category Cl(Σ)
    2. The classifying fibration
    3. Examples

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders.
From Quince.TypeTheory Require Import Binding Substitution TermSet.
From Quince.Categories Require Import Category Functor Fibration.
From Quince.Logic Require Import Syntax FirstOrderSyntax FirstOrderCalculus Hyperdoctrine
  FibredPreorder IndexedFibration.

Local Open Scope hierarchy_scope.

(** * 1. The base category Cl(Σ) *)

Section TermCategory.

  Context {Sg : FolSig}.

  (** A morphism [m -> n]: an [n]-tuple of terms in scope [m]. *)
  Definition tmcat_hom (m n : nat) : Type := Fin n -> term Sg m.

  Definition tmcat_id (n : nat) : tmcat_hom n n := tvar.

  (** [σ] then [τ]: substitute [σ] into each term of [τ]. *)
  Definition tmcat_comp {l m n : nat} (σ : tmcat_hom l m) (τ : tmcat_hom m n) : tmcat_hom l n
    := fun x => subst (τ x) σ.

End TermCategory.

Section TermCategoryLaws.

  Context `{Funext} (Sg : FolSig) `{IsHSet (fol_func Sg)}.

  Definition tmcat : PreCategory.
  Proof.
    refine {| cat_ob := nat ; cat_hom := @tmcat_hom Sg ;
              cat_idm := @tmcat_id Sg ; cat_compm := fun _ _ _ => tmcat_comp |}.
    snapply Build_IsPreCategory.
    - intros m n. exact (istrunc_forall (n := 0)).
    - intros m n σ. apply path_forall. intro x. exact (subst_var (σ x)).
    - intros m n σ. reflexivity.
    - intros k l m n σ τ υ. apply path_forall. intro x. exact (subst_subst (υ x) τ σ).
  Defined. (* data: its value is computed with *)

End TermCategoryLaws.

(** * 2. The classifying fibration *)

(** The fibre over [n]: the formulas in scope [n], with [T]'s order. *)
Definition lfib_form {Sg : FolSig} (T : FoTheory Sg) (n : nat) : Type := foform Sg n.

Section Classifying.

  Context {Sg : FolSig} (T : FoTheory Sg).

  Local Notation lfib_form := (lfib_form T).

  Global Instance lfib_le (n : nat) : Le (lfib_form n)
    := fun φ ψ => merely (foderiv T φ ψ).

  (** Reindexing along a tuple of terms is substitution. *)
  Definition lfib_rx {m n : nat} (σ : tmcat_hom m n) (φ : lfib_form n) : lfib_form m
    := fosubst φ σ.

  Lemma lfib_le_of_deriv {n : nat} {φ ψ : lfib_form n} (d : foderiv T φ ψ) : φ ≤ ψ.
  Proof. exact (tr d). Qed.

  Global Instance ispreorder_lfib (n : nat) : IsPreOrder (lfib_form n).
  Proof.
    split.
    - intros φ ψ. exact _.
    - intro φ. exact (tr (fod_refl (T := T) φ)).
    - intros φ ψ χ d e. strip_truncations. exact (tr (fod_cut (T := T) _ _ _ d e)).
  Qed.

  Lemma lfib_le_path {n : nat} {φ ψ : lfib_form n} (e : φ = ψ) : φ ≤ ψ.
  Proof. destruct e. exact (reflexivity φ). Qed.

  Lemma lfib_rx_mono {m n : nat} (σ : tmcat_hom m n) {φ ψ : lfib_form n}
    : φ ≤ ψ -> lfib_rx σ φ ≤ lfib_rx σ ψ.
  Proof. intro d. strip_truncations. exact (tr (fod_subst (T := T) _ _ σ d)). Qed.

End Classifying.

Section ClassifyingFibration.

  Context `{Funext} {Sg : FolSig} `{IsHSet (fol_func Sg)} (T : FoTheory Sg).

  Theorem isindexedpreorder_lfib
    : IsIndexedPreorder (C := tmcat Sg) (lfib_form T) (fun m n σ φ => lfib_rx T σ φ).
  Proof.
    snapply Build_IsIndexedPreorder.
    - exact (ispreorder_lfib T).
    - intros m n σ φ ψ. exact (lfib_rx_mono T σ).
    - intros n φ. exact (lfib_le_path T (fosubst_var φ)).
    - intros n φ. exact (lfib_le_path T (fosubst_var φ)^).
    - intros l m n σ τ φ. exact (lfib_le_path T (fosubst_fosubst φ τ σ)^).
    - intros l m n σ τ φ. exact (lfib_le_path T (fosubst_fosubst φ τ σ)).
  Qed.

  (** The total category [L(Σ, T)]: pairs [(n; φ)], with a morphism
      [(m; φ) -> (n; ψ)] a tuple [σ] with [φ ⊢ ψ[σ]]. *)
  Definition lfib_total : PreCategory := ipf_total _ isindexedpreorder_lfib.

  Definition lfib_proj : Functor lfib_total (tmcat Sg) := ipf_proj _ isindexedpreorder_lfib.

  Definition lfib_cleaving : Cleaving lfib_proj := ipf_cleaving _ isindexedpreorder_lfib.

  Lemma lfib_fibred_preorder : IsFibredPreorder lfib_proj.
  Proof. exact (ipf_fibred_preorder _ isindexedpreorder_lfib). Qed.

End ClassifyingFibration.

(** * 3. Examples *)

Section Examples.

  Context {Sg : FolSig}.

  (** Composing with the variables leaves a tuple as it was. *)
  Example tmcat_comp_id_r {m n : nat} (σ : tmcat_hom (Sg := Sg) m n) (x : Fin n)
    : tmcat_comp σ (tmcat_id n) x = σ x := idpath.

  (** Composition substitutes into a function symbol's arguments. *)
  Example tmcat_comp_top {l m : nat} (σ : tmcat_hom (Sg := Sg) l m) (f : fol_func Sg)
    (ts : Fin (fol_func_arity f) -> term Sg m)
    : tmcat_comp σ (fun _ : Fin 1 => top (Sg := term_sig Sg) f ts) var0
      = top (Sg := term_sig Sg) f (fun i => subst (ts i) σ) := idpath.

  Example lfib_rx_foand (T : FoTheory Sg) {m n : nat} (σ : tmcat_hom m n) (φ ψ : foform Sg n)
    : lfib_rx T σ (foand φ ψ) = foand (lfib_rx T σ φ) (lfib_rx T σ ψ) := idpath.

  (** A conjunction lies below its left conjunct in every fibre. *)
  Example lfib_le_and_l (T : FoTheory Sg) {n : nat} (φ ψ : foform Sg n)
    : (foand φ ψ : lfib_form T n) ≤ φ
    := lfib_le_of_deriv T (fod_and_l T _ _ _ (fod_refl _)).

  Context `{Funext} `{IsHSet (fol_func Sg)}.

  Example tmcat_id_unfold (n : nat) : cat_id (A := tmcat Sg) n = tvar := idpath.

  Example lfib_proj_ob (T : FoTheory Sg) (n : nat) (φ : foform Sg n)
    : lfib_proj T ((n; φ) : lfib_total T) = n := idpath.

  (** The chosen lift of [σ] at [(n; ψ)] starts at [(m; ψ[σ])]. *)
  Example lfib_cleaving_ob (T : FoTheory Sg) {m n : nat} (σ : tmcat_hom m n) (ψ : foform Sg n)
    : cl_ob (lfib_cleaving T ((n; ψ) : lfib_total T) m σ) = ((m; fosubst ψ σ) : lfib_total T)
    := idpath.

End Examples.
