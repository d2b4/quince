(** Comprehension of glued types. For a pseudo cwf-morphism [Q : N -> M]
    with functor of contexts [F], the comprehension of a glued type
    [(A, B, ψ)] over a glued context [(Γ, X, φ)] is [(Γ.A, X.B, φ⁺)]
    ([cwf_glue_ext]), with [φ⁺] the map of [CwFGlueLift]. Its projection is
    [(p, p)] ([glue_proj]), a comma morphism by [p · φ = φ⁺ · F(p)], and
    its generic glued term is [(q, q)] ([glue_q]), of type
    [(A, B, ψ)[(p, p)]]: the condition [ψ'(q) = Q(q)[φ⁺]] holds because
    [φ⁺ · ρ = ⟨p · φ, ψ[p](q)⟩] and the term of [ρ] is [θ⁻¹(Q(q))]
    ([glue_q_cond]). Every glued term [t] of [(A, B, ψ)[m]] over
    [(Δ, Y, φ')] comes from one comma morphism into the comprehension
    ([isequiv_glue_map]): its second component is [⟨m₂, b⟩] for the
    term [b] of [t] in [N], and its first the lift through [φ⁺] of
    [φ' · F⟨m₂, b⟩] ([glue_inv]); the term of [t] in [M] needs no
    choice, since [ψ] being an isomorphism, a glued term is determined
    by its type and its term in [N] ([path_glue_tm_base]). So
    comprehension represents the glued terms ([glue_repn]), and with
    the terminal glued context [(1, 1, !)] ([glue_empty_terminal]) the
    glued types and terms form a natural model on [1 ↓ F] with an
    empty context.

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical Methods
    in Computer Science 13(4), 2017, arXiv 1504.03995v3, section 3.4.1
    (pages 11-12), in place of that paper's induction on the rules.

    Contents:
    1. Glued terms determined by their terms in N
    2. The comprehension and its generic term
    3. Comprehension represents the glued terms
    4. The terminal glued context

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Iso Comma Terminal.
From Quince.TypeTheory Require Import CwF CwFTypeCat CwFTySubst CwFPseudoMor CwFGlueTy CwFGlueTm CwFGlueLift
  NaturalModel NaturalModelCwF CwFWeaken CwFTransport CwFMorPseudo.

Section GlueExt.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation TyN := (cwf_ty N).
  Local Notation TmM := (cwf_tm M).
  Local Notation TmN := (cwf_tm N).

  (** * 1. Glued terms determined by their terms in N *)

  Lemma path_glue_tm_base {x : glue_ctx P} (t t' : GlueTm P x) (e : t.1 = t'.1)
    (fb : ((t.1.2.1; t.2.2.1) : total_tm_ob N x.2.1) = (t'.1.2.1; t'.2.2.1))
    : t = t'.
  Proof.
    destruct t as [z [a [b c]]], t' as [z' [a' [b' c']]]; cbn in *. destruct e.
    pose proof (total_path_transport N idpath _ _ fb) as eb. cbn in eb. destruct eb.
    pose proof (equiv_inj (ty_iso_tm M x.1 z.2.2) (c @ c'^)) as ea. destruct ea.
    apply (ap (fun w => (z; (a; (b; w))))). apply path_ishprop.
  Qed.

  Section Ext.

    Context (x : glue_ctx P) (z : GlueTy P x).

    (** * 2. The comprehension and its generic term *)

    Definition cwf_glue_ext : glue_ctx P
      := (cwf_ext M x.1 z.1; (cwf_ext N x.2.1 z.2.1; glue_plus P x.2.2 z.1 z.2.1 z.2.2)).

    Example cwf_glue_ext_ctx : cwf_glue_ext.1 = cwf_ext M x.1 z.1 := idpath.

    Definition glue_proj : hom cwf_glue_ext x
      := ((cwf_p M x.1 z.1, cwf_p N x.2.1 z.2.1); glue_plus_p P x.2.2 z.1 z.2.1 z.2.2).

    Example glue_proj_base : snd glue_proj.1 = cwf_p N x.2.1 z.2.1 := idpath.

    (** [ψ'(q) = θ[φ⁺](e(ψ[p](q)))] and [e(ψ[p](q)) = θ⁻¹(Q(q))[φ⁺]], the term of [φ⁺ · ρ]. *)
    Lemma glue_q_cond
      : ty_iso_tm M _ (glue_subst_iso P glue_proj z) (cwf_q M x.1 z.1)
        = tm_subst TyM TmM (glue_plus P x.2.2 z.1 z.2.1 z.2.2) (pm_tm P (cwf_q N x.2.1 z.2.1)).
    Proof.
      change (tm_along M _ (ty_comp M _ (ty_subst_hom M (cwf_p M x.1 z.1) (iso_mor z.2.2))
                (ty_comp M _ (iso_mor (idtoiso (C := ty_precategory M _)
                                         (glue_subst_path P glue_proj z.2.1)))
                   (ty_subst_hom M (glue_plus P x.2.2 z.1 z.2.1 z.2.2)
                      (iso_mor (pm_theta P (cwf_p N x.2.1 z.2.1) z.2.1)))))
                (cwf_q M x.1 z.1)
              = tm_subst TyM TmM (glue_plus P x.2.2 z.1 z.2.1 z.2.2) (pm_tm P (cwf_q N x.2.1 z.2.1))).
      rewrite !(tm_along_comp M).
      rewrite (ty_iso_tm_idtoiso M (glue_subst_path P glue_proj z.2.1) _ : tm_along M _ _ _ = _).
      rewrite (total_path_transport M (glue_subst_path P glue_proj z.2.1) _
                 (tm_subst TyM TmM (glue_plus P x.2.2 z.1 z.2.1 z.2.2)
                    ((ty_iso_tm M _ (pm_theta P (cwf_p N x.2.1 z.2.1) z.2.1))^-1
                       (pm_tm P (cwf_q N x.2.1 z.2.1))))).
      - rewrite <- (tm_along_subst M). apply ap.
        apply (eisretr (ty_iso_tm M _ (pm_theta P (cwf_p N x.2.1 z.2.1) z.2.1))).
      - refine ((total_transport M (ty_subst_comp TyM _ _ _) _)^ @ (cwf_ext_tm_pair M _ _)^ @ _).
        refine (ap (cwf_ext_tm M) (glue_plus_rho P x.2.2 z.1 z.2.1 z.2.2)^
                @ cwf_ext_tm_comp M _ _ @ _).
        exact (ap (total_tm_fmor M _) (cwf_ext_tm_pair M _ _)).
    Qed.

    Definition glue_q : cwf_glue_tm P cwf_glue_ext
      := (cwf_glue_subst P glue_proj z; (cwf_q M x.1 z.1; (cwf_q N x.2.1 z.2.1; glue_q_cond))).

    Definition glue_q_over : cwf_glue_typing P cwf_glue_ext glue_q = ty_subst (cwf_glue_ty P) glue_proj z
      := idpath.

    Example glue_q_base : glue_q.2.2.1 = cwf_q N x.2.1 z.2.1 := idpath.

    (** * 3. Comprehension represents the glued terms *)

    Section Inv.

      Context {y : glue_ctx P} (w : repn_fiber (cwf_glue_typing P) z y).

      (** The term of [w] in [N], of type [B[m₂]]. *)
      Definition glue_inv_tm : TmN (y.2.1; ty_subst TyN (snd w.1.1) z.2.1)
        := transport (fun T => TmN (y.2.1; T)) (ap (fun z' : GlueTy P y => z'.2.1) w.2.2)
             w.2.1.2.2.1.

      Definition glue_inv_n : hom y.2.1 (cwf_ext N x.2.1 z.2.1)
        := cwf_pair N (snd w.1.1) glue_inv_tm.

      Example glue_inv_n_def : glue_inv_n = cwf_pair N (snd w.1.1) glue_inv_tm := idpath.

      (** [φ' · F⟨m₂, b⟩] lies over [m₁ · φ]. *)
      Lemma glue_inv_over
        : cat_comp (cat_comp y.2.2 (fmor F glue_inv_n)) (fmor F (cwf_p N x.2.1 z.2.1))
          = cat_comp (fst w.1.1) x.2.2.
      Proof.
        refine (assoc' _ _ _ @ ap (cat_comp y.2.2) ((fmor_comp F _ _)^
                                                   @ ap (fmor F) (cwf_p_pair N _ _)) @ _).
        exact w.1.2^.
      Qed.

      Definition glue_inv_m : hom y.1 (cwf_ext M x.1 z.1)
        := glue_lift P x.2.2 z.1 z.2.1 z.2.2 (fst w.1.1) _ glue_inv_over.

      Example glue_inv_m_p : cat_comp glue_inv_m (cwf_p M x.1 z.1) = fst w.1.1
        := glue_lift_p P x.2.2 z.1 z.2.1 z.2.2 _ _ _.

      Definition glue_inv : hom y cwf_glue_ext
        := ((glue_inv_m, glue_inv_n); glue_lift_plus P x.2.2 z.1 z.2.1 z.2.2 _ _ glue_inv_over).

      Example glue_inv_base : snd (glue_inv.1) = glue_inv_n := idpath.

    End Inv.

    Local Notation glue_map y := (repn_map (cwf_glue_typing P) glue_proj glue_q glue_q_over y).

    Lemma glue_inv_proj {y : glue_ctx P} (w : repn_fiber (cwf_glue_typing P) z y)
      : cat_comp (glue_inv w) glue_proj = w.1.
    Proof.
      apply path_comma_mor.
      exact (path_prod' (glue_lift_p P x.2.2 z.1 z.2.1 z.2.2 _ _ _) (cwf_p_pair N _ _)).
    Qed.

    Lemma glue_map_inv {y : glue_ctx P} (w : repn_fiber (cwf_glue_typing P) z y)
      : glue_map y (glue_inv w) = w.
    Proof.
      apply path_repn_fiber; [exact (glue_inv_proj w) |].
      snapply path_glue_tm_base.
      - exact ((cwf_glue_subst_comp P glue_proj (glue_inv w) z)^
               @ ap (fun n => cwf_glue_subst P n z) (glue_inv_proj w) @ w.2.2^).
      - refine ((cwf_ext_tm_subst N (glue_inv_n w))^ @ cwf_ext_tm_pair N _ _ @ _).
        exact (total_transport_fwd N _ _).
    Qed.

    Lemma glue_inv_n_map {y : glue_ctx P} (u : hom y cwf_glue_ext)
      : glue_inv_n (glue_map y u) = snd u.1.
    Proof.
      snapply path_cwf_ext.
      - exact (cwf_p_pair N _ _).
      - exact (cwf_ext_tm_pair N _ _ @ total_transport_fwd N _ _ @ (cwf_ext_tm_subst N _)^).
    Qed.

    Lemma glue_inv_map {y : glue_ctx P} (u : hom y cwf_glue_ext) : glue_inv (glue_map y u) = u.
    Proof.
      apply path_comma_mor. apply path_prod'.
      - symmetry. snapply glue_lift_unique.
        + reflexivity.
        + exact (u.2 @ ap (fun v => cat_comp y.2.2 (fmor F v)) (glue_inv_n_map u)^).
      - exact (glue_inv_n_map u).
    Qed.

    Lemma isequiv_glue_map (y : glue_ctx P) : IsEquiv (glue_map y).
    Proof. exact (isequiv_adjointify (glue_map y) glue_inv glue_map_inv glue_inv_map). Qed.

  End Ext.

  Definition glue_repn : Representability (cwf_glue_typing P)
    := @Build_Representability _ _ _ _ (cwf_glue_typing P) cwf_glue_ext glue_proj glue_q glue_q_over
         isequiv_glue_map.

  Example glue_repn_ob (x : glue_ctx P) (z : GlueTy P x)
    : repn_ob glue_repn x z
      = (cwf_ext M x.1 z.1; (cwf_ext N x.2.1 z.2.1; glue_plus P x.2.2 z.1 z.2.1 z.2.2))
    := idpath.

  (** * 4. The terminal glued context *)

  Definition glue_empty : glue_ctx P
    := (cwf_empty M; (cwf_empty N; @center _ (pm_empty P (cwf_empty M)))).

  Example glue_empty_ctx : glue_empty.1 = cwf_empty M := idpath.

  Definition glue_bang (y : glue_ctx P) : hom y glue_empty
    := ((cwf_bang M y.1, cwf_bang N y.2.1); @path_contr _ (pm_empty P y.1) _ _).

  Example glue_bang_ctx (y : glue_ctx P) : fst (glue_bang y).1 = cwf_bang M y.1 := idpath.

  Lemma glue_empty_terminal : IsTerminal glue_empty.
  Proof.
    intro y. apply (Build_Contr _ (glue_bang y)). intro u.
    apply path_comma_mor. exact (path_prod' (cwf_bang_unique M _)^ (cwf_bang_unique N _)^).
  Qed.

End GlueExt.
