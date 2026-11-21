(** The glued cwf of a pseudo cwf-morphism. For a pseudo cwf-morphism
    [Q : N -> M] with functor of contexts [F], the glued types and terms
    over the comma [1 ↓ F], with the comprehension [(Γ.A, X.B, φ⁺)] that
    represents them, form a natural model ([glue_natural_model]); with the
    terminal glued context [(1, 1, !)] it is a category with families
    [Gl(Q)] ([cwf_glue]), whose terms of a glued type are the glued terms
    of that type. Forgetting [N], or forgetting [M], gives strict
    cwf-morphisms [Gl(Q) -> M] ([cwf_glue_pr_m]) and [Gl(Q) -> N]
    ([cwf_glue_pr_n]) over the projections of the comma: a glued type
    [(A, B, ψ)] goes to [A] or [B], a glued term [(a, b)] to [a] or [b],
    and substitution, the empty context and comprehension are preserved
    on the nose, since the glued ones are defined from those of [M] and
    [N] componentwise.

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical Methods
    in Computer Science 13(4), 2017, arXiv 1504.03995v3, section 3.4.1
    (pages 11-12), in place of that paper's induction on the rules; the
    strict morphisms are those of Definition 4 of arXiv 1904.00827v2, in
    the form of [TypeTheory/CwFMorphism].

    Contents:
    1. The glued cwf
    2. The projection to M
    3. The projection to N

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Comma.
From Quince.TypeTheory Require Import CwF CwFPseudoMor CwFGlueTy CwFGlueTm CwFGlueExt
  NaturalModel NaturalModelCwF CwFMorphism.

Section Glue.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M).

  Local Notation TyM := (cwf_ty M).
  Local Notation TyN := (cwf_ty N).
  Local Notation TmM := (cwf_tm M).
  Local Notation TmN := (cwf_tm N).

  (** * 1. The glued cwf *)

  Definition glue_natural_model : NaturalModel (glue_ctx P)
    := Build_NaturalModel _ (glue_ctx P) (cwf_glue_ty P) (cwf_glue_tm P) (cwf_glue_typing P)
         (glue_repn P).

  Definition cwf_glue : CwF (glue_ctx P)
    := nm_cwf glue_natural_model (glue_empty P) (glue_empty_terminal P).

  Example cwf_glue_ty_def : cwf_ty cwf_glue = cwf_glue_ty P := idpath.

  Example cwf_glue_ext_def (x : glue_ctx P) (z : GlueTy P x)
    : cwf_ext cwf_glue x z = cwf_glue_ext P x z := idpath.

  Example cwf_glue_p_def (x : glue_ctx P) (z : GlueTy P x)
    : cwf_p cwf_glue x z = glue_proj P x z := idpath.

  Example cwf_glue_q_def (x : glue_ctx P) (z : GlueTy P x)
    : (cwf_q cwf_glue x z).1 = glue_q P x z := idpath.

  Example cwf_glue_empty_def : cwf_empty cwf_glue = glue_empty P := idpath.

  (** A term of [z] in [Gl(Q)] is a glued term typed [z]. *)
  Example cwf_glue_tm_def (x : glue_ctx P) (z : GlueTy P x)
    : cwf_tm cwf_glue (x; z) = {t : GlueTm P x & t.1 = z} :> Type := idpath.

  (** The term of a term of [Gl(Q)] in [M] and in [N]. *)
  Definition glue_tm_m {x : glue_ctx P} {z : GlueTy P x} (t : cwf_tm cwf_glue (x; z))
    : TmM (x.1; z.1)
    := transport (fun z' : GlueTy P x => TmM (x.1; z'.1)) t.2 t.1.2.1.

  Definition glue_tm_n {x : glue_ctx P} {z : GlueTy P x} (t : cwf_tm cwf_glue (x; z))
    : TmN (x.2.1; z.2.1)
    := transport (fun z' : GlueTy P x => TmN (x.2.1; z'.2.1)) t.2 t.1.2.2.1.

  Example glue_tm_m_idpath {x : glue_ctx P} (t : GlueTm P x)
    : glue_tm_m ((t; idpath) : cwf_tm cwf_glue (x; t.1)) = t.2.1 := idpath.

  Example glue_tm_n_idpath {x : glue_ctx P} (t : GlueTm P x)
    : glue_tm_n ((t; idpath) : cwf_tm cwf_glue (x; t.1)) = t.2.2.1 := idpath.

  (** * 2. The projection to M *)

  Lemma glue_tm_m_subst_gen {x y : glue_ctx P} (m : hom y x) (t : GlueTm P x) (z : GlueTy P x)
    (e : t.1 = z) (e' : (glue_tm_subst P m t).1 = cwf_glue_subst P m z)
    : transport (fun z' : GlueTy P y => TmM (y.1; z'.1)) e' (glue_tm_subst P m t).2.1
      = tm_subst TyM TmM (fst m.1) (transport (fun z' : GlueTy P x => TmM (x.1; z'.1)) e t.2.1).
  Proof.
    destruct e. exact (ap (fun e'' => transport _ e'' _) (path_ishprop e' idpath)).
  Qed.

  Lemma glue_tm_m_subst {x y : glue_ctx P} (m : hom y x) (z : GlueTy P x)
    (t : cwf_tm cwf_glue (x; z))
    : glue_tm_m (tm_subst (cwf_ty cwf_glue) (cwf_tm cwf_glue) m t)
      = tm_subst TyM TmM (fst m.1) (glue_tm_m t).
  Proof.
    exact (glue_tm_m_subst_gen m t.1 z t.2 _).
  Qed.

  Definition cwf_glue_pr_m : CwFMor cwf_glue M.
  Proof.
    srefine (@Build_CwFMor _ _ _ cwf_glue M (comma_pr1 (functor_identity C) (pm_fun P))
               (fun x z => z.1) (fun x y m z => idpath) (fun x z t => glue_tm_m t)
               (fun x y m z t => glue_tm_m_subst m z t) idpath (fun x z => idpath) _).
    intros x z. reflexivity.
  Defined. (* data: a glued type and term go to their parts in M *)

  Example cwf_glue_pr_m_ty (x : glue_ctx P) (z : GlueTy P x) : cm_ty cwf_glue_pr_m z = z.1
    := idpath.

  Example cwf_glue_pr_m_fun {x y : glue_ctx P} (m : hom y x)
    : fmor (cm_fun cwf_glue_pr_m) m = fst m.1 := idpath.

  (** * 3. The projection to N *)

  Lemma glue_tm_n_subst_gen {x y : glue_ctx P} (m : hom y x) (t : GlueTm P x) (z : GlueTy P x)
    (e : t.1 = z) (e' : (glue_tm_subst P m t).1 = cwf_glue_subst P m z)
    : transport (fun z' : GlueTy P y => TmN (y.2.1; z'.2.1)) e' (glue_tm_subst P m t).2.2.1
      = tm_subst TyN TmN (snd m.1) (transport (fun z' : GlueTy P x => TmN (x.2.1; z'.2.1)) e t.2.2.1).
  Proof.
    destruct e. exact (ap (fun e'' => transport _ e'' _) (path_ishprop e' idpath)).
  Qed.

  Lemma glue_tm_n_subst {x y : glue_ctx P} (m : hom y x) (z : GlueTy P x)
    (t : cwf_tm cwf_glue (x; z))
    : glue_tm_n (tm_subst (cwf_ty cwf_glue) (cwf_tm cwf_glue) m t)
      = tm_subst TyN TmN (snd m.1) (glue_tm_n t).
  Proof.
    exact (glue_tm_n_subst_gen m t.1 z t.2 _).
  Qed.

  Definition cwf_glue_pr_n : CwFMor cwf_glue N.
  Proof.
    srefine (@Build_CwFMor _ _ _ cwf_glue N (comma_pr2 (functor_identity C) (pm_fun P))
               (fun x z => z.2.1) (fun x y m z => idpath) (fun x z t => glue_tm_n t)
               (fun x y m z t => glue_tm_n_subst m z t) idpath (fun x z => idpath) _).
    intros x z. reflexivity.
  Defined. (* data: a glued type and term go to their parts in N *)

  Example cwf_glue_pr_n_ty (x : glue_ctx P) (z : GlueTy P x) : cm_ty cwf_glue_pr_n z = z.2.1
    := idpath.

  Example cwf_glue_pr_n_fun {x y : glue_ctx P} (m : hom y x)
    : fmor (cm_fun cwf_glue_pr_n) m = snd m.1 := idpath.

End Glue.
