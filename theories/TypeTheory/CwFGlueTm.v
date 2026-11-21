(** Glued terms of a pseudo cwf-morphism. For a pseudo cwf-morphism
    [Q : N -> M] whose functor of contexts is [F : D -> C], a term of a
    glued type [(A, B, ψ)] over the glued context [(Γ, X, φ)] of
    [CwFGlueTy] ([GlueEl]) is a pair [(a, b)] of a term [a] of [A] in [M]
    and a term [b] of [B] in [N] with [ψ(a) = Q(b)[φ]]. Along a comma
    morphism [(u, v)] it is substituted to [(a[u], b[v])]
    ([glue_el_subst]); the condition is carried by [ψ]'s substitution,
    the square of [(u, v)] and [Q]'s law [θ(Q(b)[Fv]) = Q(b[v])]
    ([glue_el_subst_cond]). The glued terms, each with its glued type
    ([GlueTm]), are equal when their types and both their terms are
    ([path_glue_tm]), so they form a presheaf on [1 ↓ F]
    ([cwf_glue_tm]) typed over the glued types ([cwf_glue_typing]): the
    terms and typing of a natural model on [1 ↓ F], whose
    representability is comprehension in [Gl(Q)].

    Original. It is the presheaf of terms of the glued cwf [Gl(Q)], the
    route this library takes to the 2-cell of Castellan, Clairambault and
    Dybjer, "Undecidability of equality in the free locally cartesian
    closed category (extended version)", Logical Methods in Computer
    Science 13(4), 2017, arXiv 1504.03995v3, section 3.4.1 (pages 11-12),
    in place of that paper's induction on the rules.

    Contents:
    1. Terms along morphisms of types, substituted
    2. Glued terms and their substitution
    3. The presheaf of glued terms and its typing

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Iso.
From Quince.TypeTheory Require Import CwF CwFTypeCat CwFTySubst CwFPseudoMor CwFGlueTy
  NaturalModelCwF CwFWeaken CwFPseudoSigmaTm CwFMorPseudo.

(** * 1. Terms along morphisms of types, substituted *)

Section AlongSubst.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  (** [f(a)[u] = f[u](a[u])], the terms alone. *)
  Lemma tm_along_subst {Γ Δ : C} (u : hom Δ Γ) {A B : Ty Γ} (f : ty_hom M Γ A B) (a : Tm (Γ; A))
    : tm_subst Ty Tm u (tm_along M Γ f a) = tm_along M Δ (ty_subst_hom M u f) (tm_subst Ty Tm u a).
  Proof. exact (total_path_transport M idpath _ _ (tm_along_subst_total M u f a)). Qed.

End AlongSubst.

Section GlueTm.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation TyN := (cwf_ty N).
  Local Notation TmM := (cwf_tm M).
  Local Notation TmN := (cwf_tm N).

  (** * 2. Glued terms and their substitution *)

  Definition GlueEl (x : glue_ctx P) (z : GlueTy P x) : Type
    := {a : TmM (x.1; z.1) & {b : TmN (x.2.1; z.2.1)
         & ty_iso_tm M x.1 z.2.2 a = tm_subst TyM TmM x.2.2 (pm_tm P b)}}.

  Global Instance ishset_glue_el (x : glue_ctx P) (z : GlueTy P x) : IsHSet (GlueEl x z) := _.

  Example glue_el_unfold (x : glue_ctx P) (z : GlueTy P x)
    : GlueEl x z = {a : TmM (x.1; z.1) & {b : TmN (x.2.1; z.2.1)
                     & tm_along M x.1 (iso_mor z.2.2) a = tm_subst TyM TmM x.2.2 (pm_tm P b)}}
    := idpath.

  (** [ψ'(a[u]) = Q(b[v])[φ']]: [ψ[u]] moves [a[u]] to [ψ(a)[u] = Q(b)[φ][u]], the square to
      [Q(b)[Fv][φ']], and [θ[φ']] to [θ(Q(b)[Fv])[φ'] = Q(b[v])[φ']]. *)
  Lemma glue_el_subst_cond {x y : glue_ctx P} (m : hom y x) (z : GlueTy P x) (e : GlueEl x z)
    : ty_iso_tm M y.1 (glue_subst_iso P m z) (tm_subst TyM TmM (fst m.1) e.1)
      = tm_subst TyM TmM y.2.2 (pm_tm P (tm_subst TyN TmN (snd m.1) e.2.1)).
  Proof.
    destruct e as [a [b c]].
    change (tm_along M y.1 (ty_comp M y.1 (ty_subst_hom M (fst m.1) (iso_mor z.2.2))
              (ty_comp M y.1 (iso_mor (idtoiso (C := ty_precategory M y.1) (glue_subst_path P m z.2.1)))
                 (ty_subst_hom M y.2.2 (iso_mor (pm_theta P (snd m.1) z.2.1)))))
              (tm_subst TyM TmM (fst m.1) a)
            = tm_subst TyM TmM y.2.2 (pm_tm P (tm_subst TyN TmN (snd m.1) b))).
    rewrite !(tm_along_comp M), <- (tm_along_subst M).
    change (tm_along M x.1 (iso_mor z.2.2) a) with (ty_iso_tm M x.1 z.2.2 a). rewrite c.
    rewrite (ty_iso_tm_idtoiso M (glue_subst_path P m z.2.1) _ : tm_along M y.1 _ _ = _).
    rewrite (total_path_transport M (glue_subst_path P m z.2.1) _
               (tm_subst TyM TmM y.2.2 (tm_subst TyM TmM (fmor F (snd m.1)) (pm_tm P b)))).
    2: { pose (t := (pm_ty P z.2.1; pm_tm P b) : total_tm_ob M (F x.2.1)).
         exact ((total_tm_fmor_comp M x.2.2 (fst m.1) t)^ @ ap (fun w => total_tm_fmor M w t) m.2
                @ total_tm_fmor_comp M (fmor F (snd m.1)) y.2.2 t). }
    rewrite <- (tm_along_subst M). apply ap. exact (pm_tm_subst P (snd m.1) z.2.1 b).
  Qed.

  Definition glue_el_subst {x y : glue_ctx P} (m : hom y x) (z : GlueTy P x) (e : GlueEl x z)
    : GlueEl y (cwf_glue_subst P m z)
    := (tm_subst TyM TmM (fst m.1) e.1; (tm_subst TyN TmN (snd m.1) e.2.1; glue_el_subst_cond m z e)).

  Example glue_el_subst_base {x y : glue_ctx P} (m : hom y x) (z : GlueTy P x) (e : GlueEl x z)
    : (glue_el_subst m z e).2.1 = tm_subst TyN TmN (snd m.1) e.2.1 := idpath.

  Definition GlueTm (x : glue_ctx P) : Type := {z : GlueTy P x & GlueEl x z}.

  Global Instance ishset_glue_tm (x : glue_ctx P) : IsHSet (GlueTm x) := _.

  (** The glued term of a term [b] of [N]: [(Q(b)[φ], b)], of type [glue_ty_of B]. *)
  Definition glue_tm_of {x : glue_ctx P} {B : TyN x.2.1} (b : TmN (x.2.1; B)) : GlueTm x
    := (glue_ty_of P B; (tm_subst TyM TmM x.2.2 (pm_tm P b); (b; tm_along_id M x.1 _ _))).

  Example glue_tm_of_base {x : glue_ctx P} {B : TyN x.2.1} (b : TmN (x.2.1; B))
    : (glue_tm_of b).2.2.1 = b := idpath.

  Definition glue_tm_subst {x y : glue_ctx P} (m : hom y x) (t : GlueTm x) : GlueTm y
    := (cwf_glue_subst P m t.1; glue_el_subst m t.1 t.2).

  Example glue_tm_subst_tm {x y : glue_ctx P} (m : hom y x) (t : GlueTm x)
    : (glue_tm_subst m t).2.1 = tm_subst TyM TmM (fst m.1) t.2.1 := idpath.

  (** Two glued terms are equal when their glued types are and both their terms are, with
      their types. *)
  Lemma path_glue_tm {x : glue_ctx P} (t t' : GlueTm x) (e : t.1 = t'.1)
    (fa : ((t.1.1; t.2.1) : total_tm_ob M x.1) = (t'.1.1; t'.2.1))
    (fb : ((t.1.2.1; t.2.2.1) : total_tm_ob N x.2.1) = (t'.1.2.1; t'.2.2.1))
    : t = t'.
  Proof.
    destruct t as [z [a [b c]]], t' as [z' [a' [b' c']]]; cbn in *. destruct e.
    pose proof (total_path_transport M idpath _ _ fa) as ea.
    pose proof (total_path_transport N idpath _ _ fb) as eb.
    cbn in ea, eb. destruct ea, eb. apply (ap (fun w => (z; (a; (b; w))))). apply path_ishprop.
  Qed.

  Lemma glue_tm_subst_id (x : glue_ctx P) (t : GlueTm x) : glue_tm_subst (cat_id x) t = t.
  Proof.
    snapply path_glue_tm.
    - exact (cwf_glue_subst_id P x t.1).
    - exact (total_tm_fmor_id M x.1 (t.1.1; t.2.1)).
    - exact (total_tm_fmor_id N x.2.1 (t.1.2.1; t.2.2.1)).
  Qed.

  Lemma glue_tm_subst_comp {x y w : glue_ctx P} (m : hom y x) (n : hom w y) (t : GlueTm x)
    : glue_tm_subst (cat_comp n m) t = glue_tm_subst n (glue_tm_subst m t).
  Proof.
    snapply path_glue_tm.
    - exact (cwf_glue_subst_comp P m n t.1).
    - exact (total_tm_fmor_comp M (fst m.1) (fst n.1) (t.1.1; t.2.1)).
    - exact (total_tm_fmor_comp N (snd m.1) (snd n.1) (t.1.2.1; t.2.2.1)).
  Qed.

  (** * 3. The presheaf of glued terms and its typing *)

  Definition cwf_glue_tm_ob (x : opposite (glue_ctx P)) : HSet := Build_HSet (GlueTm x).

  Example cwf_glue_tm_ob_carrier (x : glue_ctx P) : cwf_glue_tm_ob x = GlueTm x :> Type := idpath.

  Definition cwf_glue_tm : Functor (opposite (glue_ctx P)) hset_precategory.
  Proof.
    srefine (Build_Functor (opposite (glue_ctx P)) hset_precategory cwf_glue_tm_ob
               (fun x y m => glue_tm_subst m) _ _).
    - intro x. apply path_forall; intro t. exact (glue_tm_subst_id x t).
    - intros x y w m n. apply path_forall; intro t. exact (glue_tm_subst_comp m n t).
  Defined. (* data: glued terms are substituted by glue_tm_subst *)

  Example cwf_glue_tm_subst {x y : glue_ctx P} (m : hom y x) (t : cwf_glue_tm x)
    : (ty_subst cwf_glue_tm m t).2.2.1 = tm_subst TyN TmN (snd m.1) t.2.2.1 := idpath.

  (** The typing of a glued term is its glued type. *)
  Definition cwf_glue_typing : NatTrans cwf_glue_tm (cwf_glue_ty P).
  Proof.
    snapply (Build_NatTrans _ _ cwf_glue_tm (cwf_glue_ty P) (fun x (t : GlueTm x) => t.1)).
    intros x y m. reflexivity.
  Defined. (* data: the first projection *)

  Example cwf_glue_typing_app (x : glue_ctx P) (t : cwf_glue_tm x) : cwf_glue_typing x t = t.1
    := idpath.

End GlueTm.
