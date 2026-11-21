(** The term model is bi-initial among the democratic cwfs. A democratic
    category with families [M] with extensional identity types, Π- and
    Σ-types and a closed base type [o] has a unit type,
    [dem_unit_str] of [CwFDemocratic], so the pseudo morphism
    [term_pseudo_mor] of [CwFTermPseudo] goes from the term model to
    [M] ([term_dem_pseudo_mor]). It preserves the base type, identity
    and Π-types ([term_dem_pseudo_preserves]), Π-types stably
    ([term_dem_pseudo_preserves_pi_stable], by [CwFMorPseudoPiStable]).
    A pseudo morphism need not be asked to preserve [N₁]: every one does
    ([CwFPseudoUnitIso]), so a morphism preserving the other structures
    ([PseudoPreservesDemStr]) preserves all those of
    [PseudoPreservesTermStr] ([dem_preserves_term_str]), and
    [term_two_cell_contr] of [CwFTermTwoCell] gives the unique 2-cell
    over the base type between any two ([term_dem_two_cell_contr]).
    With [term_democratic] of [CwFTermDemocratic], the term model is
    democratic and bi-initial ([term_dem_bi_initial]).

    Original. The last statement of Theorem 10 of Castellan,
    Clairambault and Dybjer, "Categories with families: unityped,
    simply typed, dependently typed", arXiv 1904.00827v2 (page 43): the
    term model "is democratic and bi-initial in [Cwf^{2,Iext,Σ,Π,o}_dem]",
    with bi-initiality as the paragraph after it defines it, an arrow to
    every object and a unique 2-cell between any two arrows. The
    differences: the 2-category is read as the democratic cwfs with
    these structures and the pseudo cwf-morphisms preserving the base
    type up to isomorphism (as that paragraph says), identity and
    Π-types, Π-types stably (Definition 4.15 (page 18) of Castellan,
    Clairambault and Dybjer, arXiv 1504.03995v3); Σ-types are preserved
    by every pseudo morphism ([CwFPseudoSigma]), so they carry no
    condition; the 2-cells are pseudo cwf-transformations over the base
    type, [PseudoTransBase] of [CwFPseudoTrans]; the term model is the
    one of [CwFTermModel] without a universe; and [M]'s contexts form a
    set, as [CwFTermTwoCell] needs.

    Contents:
    1. The structures preserved
    2. The arrow
    3. The unique 2-cell
    4. Bi-initiality

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF CwFIdentity CwFPi CwFSigma CwFPseudoMor
  CwFPseudoPreserves CwFPseudoTrans CwFPseudoPiStable CwFDemocratic CwFPseudoUnitIso
  CwFTermModel CwFTermUnitId CwFTermLam CwFTermPseudo CwFMorPseudoPiStable CwFTermTwoCell
  CwFTermDemocratic.

Section Dem.

  Context `{Univalence} {C : PreCategory} {M : CwF C} (DM : Democratic M)
    (J : IdStr M) (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M)).

  Local Notation U := (dem_unit_str M DM).

  (** * 1. The structures preserved *)

  (** Preserving the base type, identity and Π-types up to isomorphism; not [N₁]. *)
  Definition PseudoPreservesDemStr (G : PseudoCwFData term_cwf M) : Type
    := PseudoPreservesBase G term_cwf_base ob * PseudoPreservesId G term_id_str J
       * PseudoPreservesPi G term_pi_str P.

  (** Such a morphism preserves the unit type of democracy as well. *)
  Definition dem_preserves_term_str (G : PseudoCwFData term_cwf M)
    (h : PseudoPreservesDemStr G)
    : PseudoPreservesTermStr U J P ob G
    := (fst (fst h), pseudo_preserves_unit_iso G term_unit_str U, snd (fst h), snd h).

  Example dem_preserves_term_str_pi (G : PseudoCwFData term_cwf M)
    (h : PseudoPreservesDemStr G)
    : snd (dem_preserves_term_str G h) = snd h
    := idpath.

  (** * 2. The arrow *)

  (** [term_pseudo_mor], with the unit type of democracy. *)
  Definition term_dem_pseudo_mor : PseudoCwFMor term_cwf M := term_pseudo_mor U J P S ob.

  Example term_dem_pseudo_mor_eq : term_dem_pseudo_mor = term_pseudo_mor U J P S ob
    := idpath.

  Definition term_dem_pseudo_preserves : PseudoPreservesDemStr term_dem_pseudo_mor
    := (fst (fst (fst (term_pseudo_preserves U J P S ob))),
        snd (fst (term_pseudo_preserves U J P S ob)),
        snd (term_pseudo_preserves U J P S ob)).

  Example term_dem_pseudo_preserves_pi
    : snd term_dem_pseudo_preserves = snd (term_pseudo_preserves U J P S ob)
    := idpath.

  Definition term_dem_pseudo_preserves_pi_stable
    : PseudoPreservesPiStable (snd term_dem_pseudo_preserves)
    := term_pseudo_preserves_pi_stable U J P S ob.

  (** * 3. The unique 2-cell *)

  (** The 2-cells over the base type between two such pseudo morphisms form a contractible type. *)
  Corollary term_dem_two_cell_contr `{IsHSet (cat_ob C)}
    (Q : PseudoCwFMor term_cwf M) (hQ : PseudoPreservesDemStr Q)
    (hs : PseudoPreservesPiStable (snd hQ))
    (Q' : PseudoCwFMor term_cwf M) (hQ' : PseudoPreservesDemStr Q')
    (hs' : PseudoPreservesPiStable (snd hQ'))
    : Contr {u : PseudoCwFTrans Q Q' & PseudoTransBase term_cwf_base ob (fst (fst hQ)) (fst (fst hQ')) u}.
  Proof.
    exact (term_two_cell_contr U J P S ob Q (dem_preserves_term_str Q hQ) hs
             Q' (dem_preserves_term_str Q' hQ') hs').
  Qed.

End Dem.

(** * 4. Bi-initiality *)

(** Theorem 10's last statement: the term model is democratic, has an
    arrow to every democratic cwf with these structures, and a unique
    2-cell between any two such arrows. *)
Theorem term_dem_bi_initial `{Univalence}
  : Democratic term_cwf
    * forall {C : PreCategory} `{IsHSet (cat_ob C)} {M : CwF C} (DM : Democratic M)
        (J : IdStr M) (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M)),
      {Q : PseudoCwFMor term_cwf M
        & {hQ : PseudoPreservesDemStr J P ob Q & PseudoPreservesPiStable (snd hQ)}}
      * forall (Q : PseudoCwFMor term_cwf M) (hQ : PseudoPreservesDemStr J P ob Q)
          (hs : PseudoPreservesPiStable (snd hQ))
          (Q' : PseudoCwFMor term_cwf M) (hQ' : PseudoPreservesDemStr J P ob Q')
          (hs' : PseudoPreservesPiStable (snd hQ')),
        Contr {u : PseudoCwFTrans Q Q'
               & PseudoTransBase term_cwf_base ob (fst (fst hQ)) (fst (fst hQ')) u}.
Proof.
  refine (term_democratic, _).
  intros C hC M DM J P S ob. split.
  - exact (term_dem_pseudo_mor DM J P S ob;
           (term_dem_pseudo_preserves DM J P S ob; term_dem_pseudo_preserves_pi_stable DM J P S ob)).
  - intros. exact (term_dem_two_cell_contr DM J P S ob Q hQ hs Q' hQ' hs').
Qed.
