(** The glued abstraction. For a pseudo cwf-morphism [Q : N -> M]
    preserving Π-types by isomorphisms ([PseudoPreservesPi]), a glued
    type [z] over [x] and a glued type [z₂] over [x.z], a glued term [t]
    of [z₂], with parts [a] in [M] and [b] in [N], goes to the glued term
    of the glued Π-type [Π(z, z₂)] with parts [λa] and [λb]
    ([glue_pi_lam]): its condition is that of [t], read through
    [CwFGluePiCond.glue_pi_cond_lam]. The inverse sends a glued term [c]
    of [Π(z, z₂)], with parts [c₁] and [c₂], to the glued term of [z₂]
    with parts [λ⁻¹c₁] and [λ⁻¹c₂] ([glue_pi_unlam]), whose condition is
    that of [c], read through [CwFGluePiCond.glue_pi_cond] and
    [CwFGluePiCond.glue_sect_cond]. Glued terms are equal when their
    parts are, so the two are inverse ([isequiv_glue_pi_lam]).

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules.

    Contents:
    1. The glued abstraction
    2. Its inverse

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso Comma.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTypeCat CwFPseudoMor
  CwFPi CwFPseudoPreserves CwFGlueTy CwFGlueTm CwFGlueLift CwFGlueExt CwFGlue CwFGlueId
  CwFGluePiTy CwFGluePiCond.

Section GluePiLam.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M)
    (QN : PiStr N) (QM : PiStr M) (h : PseudoPreservesPi P QN QM).

  Local Notation TyM := (cwf_ty M).
  Local Notation TmM := (cwf_tm M).
  Local Notation G := (cwf_glue P).
  Local Notation GTm x z := (cwf_tm (cwf_glue P) (x; z)).

  Context {x : glue_ctx P} (z : GlueTy P x) (z₂ : GlueTy P (cwf_glue_ext P x z)).

  Local Notation pz := (glue_pi_ty P QN QM h z z₂).
  Local Notation φp := (glue_plus P x.2.2 z.1 z.2.1 z.2.2).

  (** * 1. The glued abstraction *)

  (** [ψ_Π(λa) = Q(λb)[φ]], from the condition [ψ₂(a) = Q(b)[φ⁺]] of [t]. *)
  Lemma glue_pi_lam_cond (t : GTm (cwf_glue_ext P x z) z₂)
    : ty_iso_tm M x.1 pz.2.2 (pi_lam QM (glue_tm_m P t))
      = tm_subst TyM TmM x.2.2 (pm_tm P (pi_lam QN (glue_tm_n P t))).
  Proof. exact (snd (glue_pi_cond_lam P QN QM h z z₂ _ _) (glue_tm_cond P t)). Qed.

  Definition glue_pi_lam (t : GTm (cwf_glue_ext P x z) z₂) : GTm x pz
    := ((pz; (pi_lam QM (glue_tm_m P t); (pi_lam QN (glue_tm_n P t); glue_pi_lam_cond t)));
        idpath).

  Example glue_pi_lam_m (t : GTm (cwf_glue_ext P x z) z₂)
    : glue_tm_m P (glue_pi_lam t) = pi_lam QM (glue_tm_m P t) := idpath.

  Example glue_pi_lam_n (t : GTm (cwf_glue_ext P x z) z₂)
    : glue_tm_n P (glue_pi_lam t) = pi_lam QN (glue_tm_n P t) := idpath.

  (** * 2. Its inverse *)

  (** [ψ₂(λ⁻¹c₁) = Q(λ⁻¹c₂)[φ⁺]], from the condition of [c]. *)
  Lemma glue_pi_unlam_cond (c : GTm x pz)
    : ty_iso_tm M (cwf_ext M x.1 z.1) z₂.2.2 (pi_unlam M QM (glue_tm_m P c))
      = tm_subst TyM TmM φp (pm_tm P (pi_unlam N QN (glue_tm_n P c))).
  Proof.
    apply (snd (glue_sect_cond P z₂ _ _)).
    exact (fst (glue_pi_cond P QN QM h z z₂ _ _) (glue_tm_cond P c)).
  Qed.

  Definition glue_pi_unlam (c : GTm x pz) : GTm (cwf_glue_ext P x z) z₂
    := ((z₂; (pi_unlam M QM (glue_tm_m P c);
              (pi_unlam N QN (glue_tm_n P c); glue_pi_unlam_cond c))); idpath).

  Example glue_pi_unlam_m (c : GTm x pz)
    : glue_tm_m P (glue_pi_unlam c) = pi_unlam M QM (glue_tm_m P c) := idpath.

  Theorem isequiv_glue_pi_lam : IsEquiv glue_pi_lam.
  Proof.
    srapply (isequiv_adjointify glue_pi_lam glue_pi_unlam).
    - intro c. apply path_glue_tm_mn.
      + exact (eisretr (pi_lam QM) (glue_tm_m P c)).
      + exact (eisretr (pi_lam QN) (glue_tm_n P c)).
    - intro t. apply path_glue_tm_mn.
      + exact (eissect (pi_lam QM) (glue_tm_m P t)).
      + exact (eissect (pi_lam QN) (glue_tm_n P t)).
  Qed.

End GluePiLam.
