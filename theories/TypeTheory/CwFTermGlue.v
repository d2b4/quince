(** The term model into the glued cwf. For [M] with a unit type,
    extensional identity types, Π- and Σ-types and a closed base type
    [o], and a pseudo cwf-morphism [Q : term_cwf -> M] preserving the
    structures ([PseudoPreservesTermStr]) and Π-types stably
    ([PseudoPreservesPiStable]), the glued cwf [Gl(Q)] has the same
    structures ([glue_term_unit], [glue_term_id], [glue_term_pi],
    [glue_term_sigma], [glue_term_base]), so the term model has its
    interpretation [R : term_cwf -> Gl(Q)] ([term_glue_mor]). Both
    projections preserve the structures on the nose, so, by the
    initiality of the term model ([term_cwf_mor_path]), [pr_N · R] is
    the identity ([term_glue_pr_n]) and [pr_M · R] is the interpretation
    [term_cwf_mor] into [M] ([term_glue_pr_m]), when the objects of [M]
    form a set.

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules:
    it constructs the pseudo cwf-transformation from the interpretation
    to [Q] by induction on the inference rules, where this route takes
    it from [R] (row (e3c3c5c2d6c) of the concept map).

    Contents:
    1. The structures on the glued cwf
    2. The term model into the glued cwf
    3. Its composites with the projections

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Comma.
From Quince.TypeTheory Require Import CwF CwFUnit CwFIdentity CwFPi CwFSigma CwFMorphism
  CwFMorUnitId CwFMorPi CwFMorSigma CwFMorComposePreserves CwFPseudoMor CwFPseudoPreserves
  CwFPseudoPiStable CwFGlueTy CwFGlueTm CwFGlueExt CwFGlue CwFGlueUnit CwFGlueId CwFGlueSigmaTy
  CwFGlueSigma CwFGluePiTy CwFGluePi CwFTermClasses CwFTermCategory CwFTermTypes CwFTermInterp
  CwFTermModel CwFTermUnitId CwFTermLam CwFTermProj CwFTermMor CwFTermMorUnitId
  CwFTermMorPi CwFTermMorSigma CwFTermContr CwFTermPseudo.

(** The contexts of the term model form a set. *)
Global Instance ishset_tctx_ob `{Univalence} (u : Bool) : IsHSet (cat_ob (tctx_precategory_u u))
  := ishset_perquot _.

Example ishset_tctx_ob_def `{Univalence} : ishset_tctx_ob false = ishset_perquot _ := idpath.

(** The identity of the term model preserves its structures. *)
Definition term_cwf_id_preserves `{Univalence}
  : PreservesTermStr term_unit_str term_id_str term_pi_str term_sigma_str term_cwf_base
      (cwfmor_id term_cwf)
  := (cwfmor_id_preserves_base term_cwf term_cwf_base,
      cwfmor_id_preserves_unit term_cwf term_unit_str,
      cwfmor_id_preserves_id term_cwf term_id_str,
      cwfmor_id_preserves_pi term_cwf term_pi_str,
      cwfmor_id_preserves_sigma term_cwf term_sigma_str).

Example term_cwf_id_preserves_unit `{Univalence} (X : TCtx)
  : snd (fst (fst (fst term_cwf_id_preserves))) X = idpath
  := idpath.

Section TermGlue.

  Context `{Univalence} {C : PreCategory} {M : CwF C}
    (U : UnitStr M) (J : IdStr M) (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (Q : PseudoCwFMor term_cwf M) (hQ : PseudoPreservesTermStr U J P ob Q)
    (hs : PseudoPreservesPiStable (snd hQ)).

  Local Notation G := (cwf_glue Q).

  (** * 1. The structures on the glued cwf *)

  Definition glue_term_base : cwf_ty G (cwf_empty G)
    := glue_base Q term_cwf_base ob (fst (fst (fst hQ))).

  Definition glue_term_unit : UnitStr G := glue_unit Q term_unit_str U (snd (fst (fst hQ))).

  Definition glue_term_id : IdStr G := glue_id Q term_id_str J (snd (fst hQ)).

  Definition glue_term_pi : PiStr G := glue_pi Q term_pi_str P (snd hQ) hs.

  Definition glue_term_sigma : SigmaStr G := glue_sigma Q S term_sigma_str.

  Example glue_term_base_n : PreservesBase (cwf_glue_pr_n Q) glue_term_base term_cwf_base
    := idpath.

  Example glue_term_unit_ty (x : glue_ctx Q)
    : unit_ty glue_term_unit x = glue_unit_ty Q term_unit_str U (snd (fst (fst hQ))) x
    := idpath.

  Example glue_term_id_n {x : glue_ctx Q} (z : GlueTy Q x) (t t' : cwf_tm G (x; z))
    : (id_ty glue_term_id z t t').2.1
      = id_ty term_id_str z.2.1 (glue_tm_n Q t) (glue_tm_n Q t')
    := idpath.

  Example glue_term_pi_ty {x : glue_ctx Q} (z : GlueTy Q x) (z₂ : GlueTy Q (cwf_glue_ext Q x z))
    : pi_ty glue_term_pi z z₂ = glue_pi_ty Q term_pi_str P (snd hQ) z z₂
    := idpath.

  Example glue_term_sigma_ty {x : glue_ctx Q} (z : GlueTy Q x)
    (z₂ : GlueTy Q (cwf_glue_ext Q x z))
    : sig_ty glue_term_sigma z z₂ = glue_sig_ty Q S term_sigma_str z z₂
    := idpath.

  (** * 2. The term model into the glued cwf *)

  Definition term_glue_mor : CwFMor term_cwf G
    := term_cwf_mor G glue_term_unit glue_term_id glue_term_pi glue_term_sigma glue_term_base.

  Example term_glue_mor_ty {X : TCtx} (A : TTy X)
    : cm_ty term_glue_mor A
      = int_tty G glue_term_unit glue_term_id glue_term_pi glue_term_sigma glue_term_base A
    := idpath.

  (** * 3. Its composites with the projections *)

  Local Notation GU := glue_term_unit.
  Local Notation GJ := glue_term_id.
  Local Notation GP := glue_term_pi.
  Local Notation GS := glue_term_sigma.
  Local Notation Gob := glue_term_base.

  Definition term_glue_pr_n_preserves
    : PreservesTermStr term_unit_str term_id_str term_pi_str term_sigma_str term_cwf_base
        (cwfmor_compose term_glue_mor (cwf_glue_pr_n Q))
    := (preserves_base_compose _ _ (term_cwf_mor_base G GU GJ GP GS Gob)
          (glue_pr_n_preserves_base Q term_cwf_base ob (fst (fst (fst hQ)))),
        preserves_unit_compose _ _ (term_cwf_mor_unit G GU GJ GP GS Gob)
          (glue_pr_n_preserves_unit Q term_unit_str U (snd (fst (fst hQ)))),
        preserves_id_compose _ _ (term_cwf_mor_id G GU GJ GP GS Gob)
          (glue_pr_n_preserves_id Q term_id_str J (snd (fst hQ))),
        preserves_pi_compose _ _ (term_cwf_mor_pi G GU GJ GP GS Gob)
          (glue_pr_n_preserves_pi Q term_pi_str P (snd hQ) hs),
        preserves_sigma_compose _ _ (term_cwf_mor_sigma G GU GJ GP GS Gob)
          (glue_pr_n_preserves_sigma Q S term_sigma_str)).

  Definition term_glue_pr_m_preserves
    : PreservesTermStr U J P S ob (cwfmor_compose term_glue_mor (cwf_glue_pr_m Q))
    := (preserves_base_compose _ _ (term_cwf_mor_base G GU GJ GP GS Gob)
          (glue_pr_m_preserves_base Q term_cwf_base ob (fst (fst (fst hQ)))),
        preserves_unit_compose _ _ (term_cwf_mor_unit G GU GJ GP GS Gob)
          (glue_pr_m_preserves_unit Q term_unit_str U (snd (fst (fst hQ)))),
        preserves_id_compose _ _ (term_cwf_mor_id G GU GJ GP GS Gob)
          (glue_pr_m_preserves_id Q term_id_str J (snd (fst hQ))),
        preserves_pi_compose _ _ (term_cwf_mor_pi G GU GJ GP GS Gob)
          (glue_pr_m_preserves_pi Q term_pi_str P (snd hQ) hs),
        preserves_sigma_compose _ _ (term_cwf_mor_sigma G GU GJ GP GS Gob)
          (glue_pr_m_preserves_sigma Q S term_sigma_str)).

  Example term_glue_pr_n_preserves_unit (X : TCtx)
    : snd (fst (fst (fst term_glue_pr_n_preserves))) X
      = ap (cm_ty (cwf_glue_pr_n Q)) (term_cwf_mor_unit G GU GJ GP GS Gob X) @ idpath
    := idpath.

  (** [pr_N · R] is the identity: both preserve the structures of the term model. *)
  Theorem term_glue_pr_n : cwfmor_compose term_glue_mor (cwf_glue_pr_n Q) = cwfmor_id term_cwf.
  Proof.
    exact (term_cwf_mor_path term_unit_str term_id_str term_pi_str term_sigma_str term_cwf_base
             _ term_glue_pr_n_preserves
           @ (term_cwf_mor_path term_unit_str term_id_str term_pi_str term_sigma_str
                term_cwf_base _ (term_cwf_id_preserves))^).
  Qed.

  (** [pr_M · R] is the interpretation of the term model in [M]. *)
  Theorem term_glue_pr_m `{IsHSet (cat_ob C)}
    : cwfmor_compose term_glue_mor (cwf_glue_pr_m Q) = term_cwf_mor M U J P S ob.
  Proof. exact (term_cwf_mor_path U J P S ob _ term_glue_pr_m_preserves). Qed.

End TermGlue.
