(** The unique 2-cell between two pseudo morphisms from the term
    model. For [M] with a unit type, extensional identity types, Π- and
    Σ-types, a closed base type [o] and a set of objects, and two pseudo
    cwf-morphisms [Q], [Q'] from the term model preserving the
    structures and Π-types stably, let [t_Q : term_pseudo_mor ⇒ Q] be
    the 2-cell of [CwFTermGlueTrans]. Its [φ] is a natural isomorphism
    ([CwFPseudoTransTermIso]), so [t_Q⁻¹ · t_Q'] is a 2-cell [Q ⇒ Q']
    over the base type ([term_two_cell], [term_two_cell_base]). It is
    the only one: for any such [u], [t_Q · u] is a 2-cell over the base
    type from [term_pseudo_mor] to [Q'], hence [t_Q'] by the uniqueness
    of [CwFPseudoTransTerm], and [u = t_Q⁻¹ · t_Q · u = t_Q⁻¹ · t_Q']
    ([term_two_cell_unique]). So the 2-cells over the base type from [Q]
    to [Q'] form a contractible type ([term_two_cell_contr]), and the
    unique one is invertible, with the unique 2-cell [Q' ⇒ Q] as its
    inverse ([term_two_cell_inv_l]).

    Original. The 2-cell half of the bi-initiality in Theorem 10 of
    Castellan, Clairambault and Dybjer, "Categories with families:
    unityped, simply typed, dependently typed", arXiv 1904.00827v2
    (page 43), as the paragraph after it defines bi-initiality: "for
    any two arrows f, g : I → A there exists a unique 2-cell θ : f ⇒ g.
    It follows that θ is invertible", with the 2-cells over the base
    type read as [PseudoTransBase] of [CwFPseudoTrans], after
    Definition 3.9 (page 11) of Castellan, Clairambault and Dybjer, "Undecidability of
    equality in the free locally cartesian closed category (extended
    version)", Logical Methods in Computer Science 13(4), 2017, arXiv
    1504.03995v3.

    Contents:
    1. The 2-cell [t_Q⁻¹ · t_Q']
    2. Uniqueness

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Iso.
From Quince.TypeTheory Require Import CwF CwFUnit CwFIdentity CwFPi CwFSigma
  CwFPseudoMor CwFPseudoTrans CwFPseudoTransComp CwFPseudoTransInv CwFPseudoPiStable
  CwFTermCategory CwFTermModel CwFTermPseudo CwFPseudoTransTerm CwFPseudoTransTermIso
  CwFTermGlueTrans.

(** * 1. The 2-cell [t_Q⁻¹ · t_Q'] *)

Section TwoCell.

  Context `{Univalence} {C : PreCategory} `{IsHSet (cat_ob C)} {M : CwF C}
    (U : UnitStr M) (J : IdStr M) (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (Q : PseudoCwFMor term_cwf M) (hQ : PseudoPreservesTermStr U J P ob Q)
    (hs : PseudoPreservesPiStable (snd hQ))
    (Q' : PseudoCwFMor term_cwf M) (hQ' : PseudoPreservesTermStr U J P ob Q')
    (hs' : PseudoPreservesPiStable (snd hQ')).

  Local Notation tQ := (term_glue_trans U J P S ob Q hQ hs).
  Local Notation tQ' := (term_glue_trans U J P S ob Q' hQ' hs').
  Local Notation hb0 := (fst (fst (fst (term_pseudo_preserves U J P S ob)))).
  Local Notation hb := (fst (fst (fst hQ))).
  Local Notation hb' := (fst (fst (fst hQ'))).

  (** [t_Q⁻¹ · t_Q' : Q ⇒ Q']. *)
  Definition term_two_cell : PseudoCwFTrans Q Q'
    := pseudo_trans_comp (term_pseudo_trans_inv tQ) tQ'.

  Example term_two_cell_phi (X : TCtxU false)
    : pt_phi term_two_cell X = cat_comp (iso_inv (pt_phi_term_isiso tQ X)) (pt_phi tQ' X)
    := idpath.

  (** It is a 2-cell over the base type. *)
  Theorem term_two_cell_base : PseudoTransBase term_cwf_base ob hb hb' term_two_cell.
  Proof.
    apply (pseudo_trans_comp_base term_cwf_base ob hb hb0 hb').
    - exact (pseudo_trans_inv_base term_cwf_base ob hb0 hb tQ _
               (term_glue_trans_base U J P S ob Q hQ hs)).
    - exact (term_glue_trans_base U J P S ob Q' hQ' hs').
  Qed.

  (** * 2. Uniqueness *)

  (** Every 2-cell over the base type from [Q] to [Q'] is [t_Q⁻¹ · t_Q']. *)
  Theorem term_two_cell_unique (u : PseudoCwFTrans Q Q')
    (bu : PseudoTransBase term_cwf_base ob hb hb' u)
    : u = term_two_cell.
  Proof.
    assert (e : pseudo_trans_comp tQ u = tQ').
    { apply (term_pseudo_trans_unique U J P S ob Q' hQ').
      - exact (pseudo_trans_comp_base term_cwf_base ob hb0 hb hb' tQ u
                 (term_glue_trans_base U J P S ob Q hQ hs) bu).
      - exact (term_glue_trans_base U J P S ob Q' hQ' hs'). }
    unfold term_two_cell. rewrite <- e, <- pseudo_trans_comp_assoc.
    unfold term_pseudo_trans_inv. rewrite pseudo_trans_inv_r.
    exact (pseudo_trans_comp_id_l u)^.
  Qed.

  (** The 2-cells over the base type from [Q] to [Q'] form a contractible type. *)
  Corollary term_two_cell_contr
    : Contr {u : PseudoCwFTrans Q Q' & PseudoTransBase term_cwf_base ob hb hb' u}.
  Proof.
    apply (Build_Contr _ (term_two_cell; term_two_cell_base)).
    intros [u bu]. apply path_sigma_hprop. exact (term_two_cell_unique u bu)^.
  Qed.

End TwoCell.

Section Inverse.

  Context `{Univalence} {C : PreCategory} `{IsHSet (cat_ob C)} {M : CwF C}
    (U : UnitStr M) (J : IdStr M) (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (Q : PseudoCwFMor term_cwf M) (hQ : PseudoPreservesTermStr U J P ob Q)
    (hs : PseudoPreservesPiStable (snd hQ))
    (Q' : PseudoCwFMor term_cwf M) (hQ' : PseudoPreservesTermStr U J P ob Q')
    (hs' : PseudoPreservesPiStable (snd hQ')).

  Local Notation θ := (term_two_cell U J P S ob Q hQ hs Q' hQ' hs').
  Local Notation θ' := (term_two_cell U J P S ob Q' hQ' hs' Q hQ hs).

  (** The unique 2-cell [Q ⇒ Q'] is invertible, with the unique 2-cell [Q' ⇒ Q] as its inverse. *)
  Corollary term_two_cell_inv_l : pseudo_trans_comp θ θ' = pseudo_trans_id Q.
  Proof.
    transitivity (term_two_cell U J P S ob Q hQ hs Q hQ hs).
    - refine (term_two_cell_unique U J P S ob Q hQ hs Q hQ hs _ _).
      exact (pseudo_trans_comp_base term_cwf_base ob _ _ _ θ θ'
               (term_two_cell_base U J P S ob Q hQ hs Q' hQ' hs')
               (term_two_cell_base U J P S ob Q' hQ' hs' Q hQ hs)).
    - symmetry. refine (term_two_cell_unique U J P S ob Q hQ hs Q hQ hs _ _).
      exact (pseudo_trans_id_base Q term_cwf_base ob _).
  Qed.

End Inverse.
