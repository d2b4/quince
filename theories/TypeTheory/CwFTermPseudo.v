(** The term model's structure-preserving pseudo cwf-morphisms. Over a
    category with families [M] with a unit type, extensional identity
    types, Π- and Σ-types and a closed base type [o], the strict
    morphism [term_cwf_mor] of [CwFTermMor] is a pseudo cwf-morphism
    ([CwFMorPseudo]) preserving the base type, the unit, identity and
    Π-types up to isomorphism ([CwFPseudoPreserves]); Σ-types are
    preserved by every pseudo cwf-morphism ([CwFPseudoSigma],
    [CwFPseudoSigmaTm]). Every structure-preserving strict morphism from
    the term model gives this same pseudo morphism, when [M]'s objects
    form a set.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 10 (page 43): the term model is bi-initial in
    the 2-category of cwfs with these structures and pseudo
    cwf-morphisms preserving them, where "an object [I] is bi-initial in
    a 2-category iff for any [A] there is an arrow [I -> A] and for any
    two arrows [f, g : I -> A] there exists a unique 2-cell
    [f ⇒ g]" (page 43). This file proves the first half, the arrow.
    The unique 2-cell is not proved here: the paper takes the 2-cells
    to be natural transformations between the base functors (page 34,
    Theorem 7), while Clairambault and Dybjer, arXiv 1112.3456v1,
    Definition 9 (page 9), take pseudo cwf-transformations [(φ, ψ)],
    with [ψ] on types; the corrected
    definition of the authors' arXiv 1504.03995v3 is in [CwFPseudoTrans].

    Contents:
    1. The structures preserved up to isomorphism
    2. The pseudo morphism from the term model

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF CwFUnit CwFIdentity CwFPi CwFSigma CwFMorphism
  CwFTermModel CwFTermUnitId CwFTermLam CwFTermProj CwFTermMor CwFTermMorUnitId CwFTermMorPi
  CwFTermContr CwFPseudoMor CwFMorPseudo CwFPseudoPreserves CwFPseudoSigmaTm.

Section TermPseudo.

  Context `{Univalence} {C : PreCategory} {M : CwF C}
    (U : UnitStr M) (J : IdStr M) (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M)).

  (** * 1. The structures preserved up to isomorphism *)

  (** A pseudo morphism from the term model preserving the base type, the
      unit, identity and Π-types up to isomorphism; Σ-types need no
      condition. *)
  Definition PseudoPreservesTermStr (G : PseudoCwFData term_cwf M) : Type
    := PseudoPreservesBase G term_cwf_base ob * PseudoPreservesUnit G term_unit_str U
       * PseudoPreservesId G term_id_str J * PseudoPreservesPi G term_pi_str P.

  Example pseudo_preserves_term_str_unit (G : PseudoCwFData term_cwf M)
    (h : PseudoPreservesTermStr G)
    : PseudoPreservesUnit G term_unit_str U
    := snd (fst (fst h)).

  (** * 2. The pseudo morphism from the term model *)

  (** [term_cwf_mor] as a pseudo cwf-morphism. *)
  Definition term_pseudo_mor : PseudoCwFMor term_cwf M
    := cwfmor_pseudo (term_cwf_mor M U J P S ob).

  Example term_pseudo_mor_fun : pm_fun term_pseudo_mor = cm_fun (term_cwf_mor M U J P S ob)
    := idpath.

  (** It preserves the structures, by the strict preservation of [CwFTermContr]. *)
  Definition term_pseudo_preserves : PseudoPreservesTermStr term_pseudo_mor
    := (cm_pseudo_preserves_base _ (term_cwf_mor_base M U J P S ob),
        cm_pseudo_preserves_unit _ (term_cwf_mor_unit M U J P S ob),
        cm_pseudo_preserves_id _ (term_cwf_mor_id M U J P S ob),
        cm_pseudo_preserves_pi _ (term_cwf_mor_pi M U J P S ob)).

  Example term_pseudo_preserves_unit
    : snd (fst (fst term_pseudo_preserves))
      = cm_pseudo_preserves_unit _ (term_cwf_mor_unit M U J P S ob)
    := idpath.

  (** The first half of bi-initiality: an arrow from the term model. *)
  Theorem term_pseudo_exists : {G : PseudoCwFMor term_cwf M & PseudoPreservesTermStr G}.
  Proof. exact (term_pseudo_mor; term_pseudo_preserves). Defined. (* data: the arrow *)

  (** Every structure-preserving strict morphism from the term model gives it. *)
  Corollary term_pseudo_of_strict `{IsHSet (cat_ob C)} (G : CwFMor term_cwf M)
    (h : PreservesTermStr U J P S ob G)
    : cwfmor_pseudo G = term_pseudo_mor.
  Proof. exact (ap cwfmor_pseudo (term_cwf_mor_path U J P S ob G h)). Qed.

  (** Its Σ-types: [fst(s_{A,B}(σc)) = σ(fst c)]. *)
  Corollary term_pseudo_sigma_fst {Γ}
    (A : cwf_ty term_cwf Γ) (B : cwf_ty term_cwf (cwf_ext term_cwf Γ A))
    (c : cwf_tm term_cwf (Γ; sig_ty term_sigma_str A B))
    : sig_fst S (pseudo_sigma_tm term_pseudo_mor term_sigma_str S A B c)
      = pm_tm term_pseudo_mor (sig_fst term_sigma_str c).
  Proof. exact (pseudo_sigma_tm_fst term_pseudo_mor term_sigma_str S A B c). Qed.

End TermPseudo.
