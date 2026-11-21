(** The 2-cell from the term model's pseudo morphism, by gluing. For
    [M] with a unit type, extensional identity types, Π- and Σ-types,
    a closed base type [o] and a set of objects, and a pseudo
    cwf-morphism [Q : term_cwf -> M] preserving the structures and
    Π-types stably, the section [sect_trans] of [CwFGlueSectTrans] for
    the term model's [R : term_cwf -> Gl(Q)], moved along
    [pr_M · R = term_cwf_mor] ([term_glue_pr_m]), is a pseudo
    cwf-transformation from [term_pseudo_mor] to [Q] ([term_glue_trans]).
    It is a 2-cell over the base type ([term_glue_trans_base]): [R]
    sends [o] to the glued base type [(o', o, α⁻¹)] of [CwFGlueUnit],
    whose isomorphism [α] is built from [Q]'s, so [ψ_o] followed by
    [Q]'s isomorphism is a path of types ([glue_base_along]). With the
    uniqueness of [CwFPseudoTransTerm], these 2-cells form a
    contractible type ([term_pseudo_trans_base_contr]).

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules,
    with the base condition of its Definition 3.9 (page 11) read as
    [PseudoTransBase] of [CwFPseudoTrans]; towards the 2-cell half of
    Theorem 10 of Castellan, Clairambault and Dybjer, "Categories with
    families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2 (page 43).

    Contents:
    1. The base condition moved along a path of strict morphisms
    2. The glued base type
    3. The base condition for a section
    4. The 2-cell from the term model

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import CwF CwFTypeCat CwFTySubst CwFTySubstLaws CwFUnit CwFIdentity
  CwFPi CwFSigma CwFMorphism CwFMorUnitId CwFPseudoMor CwFMorPseudo CwFPseudoPreserves
  CwFPseudoTrans CwFPseudoPiStable CwFGlueTy CwFGlueExt CwFGlue CwFGlueUnit CwFGluePiMap
  CwFGlueSectTrans CwFTermModel CwFTermMorUnitId CwFTermPseudo CwFPseudoTransTerm CwFTermGlue CwFTyPaths.

(** * 1. The base condition moved along a path of strict morphisms *)

Section Along.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} {Q : PseudoCwFData M N}
    (ob : cwf_ty M (cwf_empty M)) (ob' : cwf_ty N (cwf_empty N))
    (hQ : PseudoPreservesBase Q ob ob').

  (** A 2-cell over the base type out of [G] stays one out of [G'] along [G = G']. *)
  Lemma pseudo_trans_base_along {G G' : CwFMor M N} (p : G = G') (hG : PreservesBase G ob ob')
    (hG' : PreservesBase G' ob ob') (t : PseudoCwFTrans (cwfmor_pseudo G) Q)
    (b : PseudoTransBase ob ob' (cm_pseudo_preserves_base _ hG) hQ t)
    : PseudoTransBase ob ob' (cm_pseudo_preserves_base _ hG') hQ
        (transport (fun P => PseudoCwFTrans P Q)
           (ap (fun K => pcm_data _ _ (cwfmor_pseudo K)) p) t).
  Proof.
    destruct p. destruct (path_ishprop hG hG'). exact b.
  Qed.

End Along.

(** * 2. The glued base type *)

Section BaseAlong.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} `{IsHSet (cat_ob D)}
    (Q : PseudoCwFMor N M)
    (ob : cwf_ty N (cwf_empty N)) (ob' : cwf_ty M (cwf_empty M))
    (hQ : PseudoPreservesBase Q ob ob').

  (** [ψ_o] of a glued type moved to the glued base type, followed by
      [Q]'s isomorphism under [φ], is the morphism of a path of types:
      [ψ_o] is the inverse of [glue_base_iso_inv]. *)
  Lemma glue_base_along {x : glue_ctx Q} (c : glue_empty Q = x) (z : GlueTy Q x)
    (hz : transport (GlueTy Q) c (glue_base Q ob ob' hQ) = z) (px : x.2.1 = cwf_empty N)
    (eB : transport (fun Y => cwf_ty N Y) px z.2.1 = ob)
    (p : z.1 = ty_subst (cwf_ty M) (glue_phi_along Q x px)
                 (ty_subst (cwf_ty M) (pm_bang_inv Q) ob'))
    : ty_comp M _ (iso_mor (glue_psi_along Q z px eB))
        (ty_subst_hom M (glue_phi_along Q x px) (iso_mor hQ))
      = iso_mor (idtoiso (C := ty_precategory M _) p).
  Proof.
    destruct c, hz. destruct (path_ishprop idpath px), (path_ishprop idpath eB). cbn.
    rewrite ty_assoc, <- ty_subst_hom_comp.
    change (ty_comp M (pm_fun Q (cwf_empty N)) (iso_inv (iso_is_iso hQ)) (iso_mor hQ))
      with (cat_comp (A := ty_precategory M _) (iso_inv (iso_is_iso hQ)) (iso_mor hQ)).
    rewrite (iso_retr (iso_is_iso hQ)).
    rewrite (ty_subst_hom_id M _ (ty_subst (cwf_ty M) (pm_bang_inv Q) ob')), ty_id_r.
    rewrite idtoiso_inv_tymor. apply tymor_hset.
  Qed.

End BaseAlong.

(** * 3. The base condition for a section *)

Section SectBase.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} `{IsHSet (cat_ob D)}
    (Q : PseudoCwFMor N M) (R : CwFMor N (cwf_glue Q))
    (e : cwfmor_compose R (cwf_glue_pr_n Q) = cwfmor_id N)
    (ob : cwf_ty N (cwf_empty N)) (ob' : cwf_ty M (cwf_empty M)) (hQ : PseudoPreservesBase Q ob ob')
    (hR : PreservesBase R ob (glue_base Q ob ob' hQ)).

  (** If [R] sends [o] to the glued base type, [sect_trans] is a 2-cell over the base type. *)
  Lemma sect_trans_base (hRM : PreservesBase (cwfmor_compose R (cwf_glue_pr_m Q)) ob ob')
    : PseudoTransBase ob ob' (cm_pseudo_preserves_base _ hRM) hQ (sect_trans Q R e).
  Proof.
    unfold PseudoTransBase, cm_pseudo_preserves_base. rewrite tymor_pp.
    refine (glue_base_along Q ob ob' hQ (cm_empty R)^ (cm_ty R ob) _ (sect_ob Q R e _)
              (cm_ty_along e _ ob) _).
    apply moveR_transport_V. exact hR^.
  Qed.

End SectBase.

(** * 4. The 2-cell from the term model *)

Section TermTrans.

  Context `{Univalence} {C : PreCategory} {M : CwF C}
    (U : UnitStr M) (J : IdStr M) (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (Q : PseudoCwFMor term_cwf M) (hQ : PseudoPreservesTermStr U J P ob Q)
    (hs : PseudoPreservesPiStable (snd hQ)).

  Local Notation R := (term_glue_mor U J P S ob Q hQ hs).
  Local Notation G := (cwf_glue Q).
  Local Notation hb := (fst (fst (fst hQ))).
  Local Notation hb0 := (fst (fst (fst (term_pseudo_preserves U J P S ob)))).

  (** The section of the term model's [R] is a 2-cell over the base type. *)
  Lemma term_sect_trans_base
    (hR : PreservesBase (cwfmor_compose R (cwf_glue_pr_m Q)) term_cwf_base ob)
    : PseudoTransBase term_cwf_base ob (cm_pseudo_preserves_base _ hR) hb
        (sect_trans Q R (term_glue_pr_n U J P S ob Q hQ hs)).
  Proof.
    exact (sect_trans_base Q R _ term_cwf_base ob hb
             (term_cwf_mor_base G (glue_term_unit U J P ob Q hQ) (glue_term_id U J P ob Q hQ)
                (glue_term_pi U J P ob Q hQ hs) (glue_term_sigma S Q)
                (glue_term_base U J P ob Q hQ))
             hR).
  Qed.

  (** The pseudo cwf-transformation from [term_pseudo_mor] to [Q]. *)
  Definition term_glue_trans `{IsHSet (cat_ob C)}
    : PseudoCwFTrans (term_pseudo_mor U J P S ob) Q
    := transport (fun F => PseudoCwFTrans F Q)
         (ap (fun K => pcm_data _ _ (cwfmor_pseudo K)) (term_glue_pr_m U J P S ob Q hQ hs))
         (sect_trans Q R (term_glue_pr_n U J P S ob Q hQ hs)).

  Example term_glue_trans_def `{IsHSet (cat_ob C)}
    : term_glue_trans
      = transport (fun F => PseudoCwFTrans F Q)
          (ap (fun K => pcm_data _ _ (cwfmor_pseudo K)) (term_glue_pr_m U J P S ob Q hQ hs))
          (sect_trans Q R (term_glue_pr_n U J P S ob Q hQ hs))
    := idpath.

  (** It is a 2-cell over the base type. *)
  Theorem term_glue_trans_base `{IsHSet (cat_ob C)}
    : PseudoTransBase term_cwf_base ob hb0 hb term_glue_trans.
  Proof.
    exact (pseudo_trans_base_along term_cwf_base ob hb (term_glue_pr_m U J P S ob Q hQ hs)
             (fst (fst (fst (fst (term_glue_pr_m_preserves U J P S ob Q hQ hs))))) _ _
             (term_sect_trans_base _)).
  Qed.

  (** The 2-cells over the base type from [term_pseudo_mor] to [Q] form a contractible type. *)
  Corollary term_pseudo_trans_base_contr `{IsHSet (cat_ob C)}
    : Contr {t : PseudoCwFTrans (term_pseudo_mor U J P S ob) Q
             & PseudoTransBase term_cwf_base ob hb0 hb t}.
  Proof.
    apply (Build_Contr _ (term_glue_trans; term_glue_trans_base)).
    intros [t bt]. apply path_sigma_hprop.
    exact (term_pseudo_trans_unique U J P S ob Q hQ _ _ term_glue_trans_base bt).
  Qed.

End TermTrans.
