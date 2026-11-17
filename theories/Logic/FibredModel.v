(** Models of a first-order specification as morphisms of fibrations.
    A model of a theory [T] in a first-order hyperdoctrine [P] over [C]
    ([FoFibModel]) is a carrier [X] with an arrow [X^k -> X] for each
    function symbol, which gives the base functor [Cl(Σ) -> C],
    [n ↦ X^n] and [σ ↦ ⟦σ⟧] ([fm_base]), together with a map [N] from
    the fibre of the classifying fibration over [n] to [P(X^n)] that is
    monotone for derivability from [T], commutes with reindexing, and
    preserves [⊤], [⊥], [∧], [∨], [⊃], [∃], [∀] and equality, each up to
    the fibre's equivalence. On total categories it is a functor
    [L(Σ, T) -> ∫P] over [fm_base] ([fm_total], [fm_total_over]) that
    sends the chosen cartesian lifts to cartesian morphisms
    ([fm_total_cartesian]).

    Soundness ([fm_soundness]) is then the monotonicity of [N]: a
    sequent derivable from [T] holds in every such model. Such models
    are the structures satisfying [T] of
    [Logic/HyperdoctrineSoundness]; [Logic/FibredModelStructure] passes
    between the two.

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), section 4.3, pp. 246-249: the interpretation
    clauses (pp. 247-248), Definition 4.3.1 for morphisms of first-order
    fibrations, Definition 4.3.2 (a model of a specification), and
    Lemma 4.3.3 (Soundness), stated without proof there. Differences:
    the signature is single-sorted; the target is the total category of
    a first-order hyperdoctrine ([Logic/IndexedFibration]) rather than
    any first-order fibration; the morphism is given by its action on
    formulas with the clauses of pp. 247-248 as conditions, since that
    [L(Σ, T)] is itself a first-order fibration (Example 4.2.2) is not
    proved, so preserving its structure is stated through the syntax;
    only the first-order case is treated, the regular and coherent ones
    keeping fewer of the clauses; and Jacobs's external equations
    (p. 249) are left out.

    Contents:
    1. Models as morphisms of fibrations
    2. Soundness
    3. The functor of total categories
    4. Examples

    Layer: Logic.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Categories Require Import Category Functor Terminal Fibration CartesianMorphism.
From Quince.Logic Require Import Syntax FirstOrderSyntax FirstOrderCalculus
  Subobject FinitePowers ExtensionSquare TermInterp HeytingPreorder Hyperdoctrine HyperdoctrineLaws
  FibredPreorder IndexedFibration ClassifyingFibration.

Local Open Scope hierarchy_scope.

(** * 1. Models as morphisms of fibrations *)

Section FibredModel.

  Context `{Funext} {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b) -> P a}
    {eq0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b)
           -> P (hd_prod (pbprod_binproduct tz PB) (hd_prod (pbprod_binproduct tz PB) a b) b)}
    (D : IsFoHyperdoctrine (pbprod_binproduct tz PB) P rx0 imp0 ex0 all0 eq0)
    {Sg : FolSig} (T : FoTheory Sg).

  Local Notation rx := (rx0 _ _).
  Local Notation imp := (imp0 _).
  Local Notation pair := (pbpair tz PB).
  Local Notation bang := (term_mor tz).
  Local Notation pw X := (fpow tz PB X).

  (** [x] and [y] equivalent in a fibre. *)
  Local Notation fsame x y := (prod (x ≤ y) (y ≤ x)).

  Local Instance fm_heyting_fibre (c : C) : IsHeytingPreorder (P c) (imp0 c) := hd_heyting D c.

  Local Notation le_trans := (hpo_trans (imp := imp0 _)).
  Local Notation le_refl := (hpo_refl (imp := imp0 _)).

  (** Definition 4.3.2, for a first-order theory in a first-order
      hyperdoctrine: the base part interprets the function symbols, the
      fibre part sends each formula to a predicate, and the conditions
      say that it is a morphism of first-order fibrations
      (Definition 4.3.1) out of [L(Σ, T)]. *)
  Record FoFibModel := {
    fm_carrier : C ;
    fm_func : forall f : fol_func Sg, hom (pw fm_carrier (fol_func_arity f)) fm_carrier ;
    fm_form : forall {n : nat}, lfib_form T n -> P (pw fm_carrier n) ;
    fm_mono : forall {n : nat} {φ ψ : lfib_form T n}, φ ≤ ψ -> fm_form φ ≤ fm_form ψ ;
    fm_rx : forall {m n : nat} (σ : tmcat_hom m n) (φ : lfib_form T n),
      fsame (fm_form (lfib_rx T σ φ))
        (rx (tinterp_sub tz PB fm_carrier fm_func σ) (fm_form φ)) ;
    fm_top : forall n : nat, fsame (fm_form (n := n) fotop) ⊤ ;
    fm_bot : forall n : nat, fsame (fm_form (n := n) fobot) ⊥ ;
    fm_eq : forall {n : nat} (s t : term Sg n),
      fsame (fm_form (foeq s t))
        (rx (pair (pair (bang _) (tinterp_term tz PB fm_carrier fm_func s))
               (tinterp_term tz PB fm_carrier fm_func t))
           (eq0 z fm_carrier ⊤)) ;
    fm_and : forall {n : nat} (φ ψ : foform Sg n),
      fsame (fm_form (foand φ ψ)) (fm_form φ ⊓ fm_form ψ) ;
    fm_or : forall {n : nat} (φ ψ : foform Sg n),
      fsame (fm_form (foor φ ψ)) (fm_form φ ⊔ fm_form ψ) ;
    fm_imp : forall {n : nat} (φ ψ : foform Sg n),
      fsame (fm_form (foimp φ ψ)) (imp (fm_form φ) (fm_form ψ)) ;
    fm_ex : forall {n : nat} (φ : foform Sg (S n)),
      fsame (fm_form (foex φ)) (ex0 (pw fm_carrier n) fm_carrier (fm_form φ)) ;
    fm_all : forall {n : nat} (φ : foform Sg (S n)),
      fsame (fm_form (foall φ)) (all0 (pw fm_carrier n) fm_carrier (fm_form φ)) }.

  Arguments fm_form _ {n} _.
  Arguments fm_mono _ {n φ ψ} _.

  (** * 2. Soundness *)

  (** Lemma 4.3.3: a sequent derivable from [T] holds in every model. *)
  Theorem fm_soundness (F : FoFibModel) {n : nat} {φ ψ : foform Sg n} (d : foderiv T φ ψ)
    : fm_form F φ ≤ fm_form F ψ.
  Proof. exact (fm_mono F (lfib_le_of_deriv T d)). Qed.

  Corollary fm_axiom (F : FoFibModel) {n : nat} {φ ψ : foform Sg n} (a : T n φ ψ)
    : fm_form F φ ≤ fm_form F ψ.
  Proof. exact (fm_soundness F (fod_ax φ ψ a)). Qed.

  (** * 3. The functor of total categories *)

  Context `{IsHSet (fol_func Sg)}.

  Section Total.

    Context (F : FoFibModel).

    Local Notation X := (fm_carrier F).
    Local Notation tsub := (tinterp_sub tz PB X (fm_func F)).

    Lemma fm_base_id (n : nat) : tsub (tmcat_id n) = cat_id (pw X n).
    Proof. exact (ftuple_fproj tz PB X). Qed.

    Lemma fm_base_comp {l m n : nat} (σ : tmcat_hom l m) (τ : tmcat_hom m n)
      : tsub (tmcat_comp σ τ) = cat_comp (tsub σ) (tsub τ).
    Proof.
      refine (_ @ (ftuple_comp tz PB X _ _)^).
      apply ftuple_ext. intro x. exact (tinterp_term_subst tz PB X (fm_func F) (τ x) σ).
    Qed.

    (** The functorial model of [Σ]: [n ↦ X^n], [σ ↦ ⟦σ⟧]. *)
    Definition fm_base : Functor (tmcat Sg) C.
    Proof.
      snapply (Build_Functor (tmcat Sg) C (pw X) (fun m n σ => tsub σ)).
      - exact fm_base_id.
      - intros l m n σ τ. exact (fm_base_comp σ τ).
    Defined. (* data: its value is computed with *)

    Local Notation PT := (ipf_total rx0 (hd_indexed D)).

    Definition fm_total_hom {s d : lfib_total T} (k : hom s d)
      : hom (A := PT) (pw X s.1; fm_form F s.2) (pw X d.1; fm_form F d.2)
      := ipf_mor rx0 (s := (pw X s.1; fm_form F s.2)) (d := (pw X d.1; fm_form F d.2)) (tsub k.1)
           (le_trans (fm_mono F k.2) (fst (fm_rx F k.1 d.2))).

    (** The morphism of fibrations on total categories. *)
    Definition fm_total : Functor (lfib_total T) PT.
    Proof.
      snapply (Build_Functor (lfib_total T) PT
        (fun s => (pw X s.1; fm_form F s.2)) (fun s d k => fm_total_hom k)).
      - intro s. refine (path_ipf_hom rx0 (hd_indexed D) _ _ _). exact (fm_base_id s.1).
      - intros s d e k k'. refine (path_ipf_hom rx0 (hd_indexed D) _ _ _). exact (fm_base_comp k.1 k'.1).
    Defined. (* data: its value is computed with *)

    (** It lies over [fm_base]. *)
    Lemma fm_total_over {s d : lfib_total T} (k : hom s d)
      : fmor (ipf_proj rx0 (hd_indexed D)) (fmor fm_total k)
        = fmor fm_base (fmor (lfib_proj T) k).
    Proof. reflexivity. Qed.

    (** It sends the chosen cartesian lifts of [L(Σ, T)] to cartesian
        morphisms. *)
    Theorem fm_total_cartesian (d : lfib_total T) {m : nat} (σ : tmcat_hom m d.1)
      : IsCartesian (ipf_proj rx0 (hd_indexed D)) (fmor fm_total (cl_mor (lfib_cleaving T d m σ))).
    Proof. apply ipf_cart_of_le. exact (snd (fm_rx F σ d.2)). Qed.

  End Total.

End FibredModel.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
    {P : C -> Type} `{forall c, Le (P c), forall c, Meet (P c), forall c, Join (P c),
      forall c, Top (P c), forall c, Bot (P c)}
    {rx0 : forall a b : C, hom a b -> P b -> P a}
    {imp0 : forall c : C, P c -> P c -> P c}
    {ex0 all0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b) -> P a}
    {eq0 : forall a b : C, P (hd_prod (pbprod_binproduct tz PB) a b)
           -> P (hd_prod (pbprod_binproduct tz PB) (hd_prod (pbprod_binproduct tz PB) a b) b)}
    (D : IsFoHyperdoctrine (pbprod_binproduct tz PB) P rx0 imp0 ex0 all0 eq0)
    {Sg : FolSig} `{IsHSet (fol_func Sg)}.

  Local Notation FoFibModel := (FoFibModel tz PB (rx0 := rx0) (imp0 := imp0) (ex0 := ex0)
    (all0 := all0) (eq0 := eq0)).

  Example fm_base_ob (T : FoTheory Sg) (F : FoFibModel T) (n : nat)
    : fm_base tz PB T F n = fpow tz PB (fm_carrier tz PB T F) n := idpath.

  Example fm_total_ob (T : FoTheory Sg) (F : FoFibModel T) {n : nat} (φ : foform Sg n)
    : fm_total tz PB D T F ((n; φ) : lfib_total T)
      = (fpow tz PB (fm_carrier tz PB T F) n; fm_form tz PB T F φ) := idpath.

End Examples.
