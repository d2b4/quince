(** The reducibility model of a category with families is a category
    with families, and its projection to the model is a strict
    morphism. The comprehension of a context [(X, Γ, ξ)] by a type
    [(A, P)] is the set of triples [(x, t, w)] of a point [x : X], a
    closed term [t] of [A[ξ x]] and a witness [w] of [P x t], over the
    context [Γ.A] of [M], each triple sent to the closed substitution
    [⟨ξ x, t⟩]. Its projection is [(x, t, w) ↦ x] over [p], and its
    variable is [q] with the witness [w]. A substitution into it is a
    substitution into [(X, Γ, ξ)] with a term, in both parts, so the
    comprehension is universal. Forgetting the sets and the predicates
    is a strict morphism to [M]: it sends each part of the structure to
    the same part of [M].

    Original, following Coquand, "Canonicity and normalization for
    dependent type theory", arXiv 1810.09367v1, section 3, p. 4: the
    context extension [(Γ, Γ').(A, A') = Γ.A, (Γ.A)'], where
    [(Γ.A)'(ρ, u)] is the set of pairs [ρ', u'] with [ρ' ∈ Γ'(ρ)] and
    [u' ∈ A'ρρ'(u)], with [p'(ρ, u)(ρ', u') = ρ'] and
    [q'(ρ, u)(ρ', u') = u']; Theorem 3.1, p. 5, that [M*] is a model,
    whose comprehension is the part proved here; and section 4, p. 5,
    that the first projection [M* -> M] is a map of models. The family
    over the closed substitutions is given by its total set and its map
    to them, as in [Reducibility], which p. 5 remarks is essentially the
    same.

    Contents:
    1. The comprehension
    2. Substitutions into the comprehension
    3. The reducibility cwf and its projection

    Layer: TypeTheory.
    Dependencies: Reducibility, CwF, CwFMorphism, NaturalModelCwF,
    CwFWeaken, CwFTransport; Categories Category, Functor, Elements,
    Comma, Glue; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements Comma Glue.
From Quince.TypeTheory Require Import CwF CwFMorphism NaturalModelCwF CwFWeaken CwFTransport
  Reducibility.

Section ReducibilityCwF.

  Context `{Funext} {C : PreCategory} (M : CwF C) (U : HSet) (El : U -> HSet).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TT := (total_tm_ob M).
  Local Notation one := (cwf_empty M).
  Local Notation RTy := (RedTy M U).
  Local Notation RTm := (RedTm M U El).

  (** * 1. The comprehension *)

  Definition red_ext_set (G : red_ctx M) (T : RTy G) : HSet
    := Build_HSet {x : G.1 & {t : Tm (one; ty_subst Ty (G.2.2 x) T.1) & El (T.2 x t)}}.

  Definition red_ext (G : red_ctx M) (T : RTy G) : red_ctx M
    := (red_ext_set G T; (cwf_ext M G.2.1 T.1; fun z => cwf_pair M (G.2.2 z.1) z.2.1)).

  Example red_ext_point (G : red_ctx M) (T : RTy G) (z : red_ext_set G T)
    : (red_ext G T).2.2 z = cwf_pair M (G.2.2 z.1) z.2.1
    := idpath.

  Definition red_p (G : red_ctx M) (T : RTy G) : hom (red_ext G T) G.
  Proof.
    refine ((pr1, cwf_p M G.2.1 T.1); _).
    funext z. exact (cwf_p_pair M _ _)^.
  Defined. (* data: its components are computed with *)

  Example red_p_fst (G : red_ctx M) (T : RTy G) (z : red_ext_set G T)
    : fst (red_p G T).1 z = z.1
    := idpath.

  (** [q[⟨ξ x, t⟩] = t], with the closed types read along [p]. *)
  Lemma red_q_tm (G : red_ctx M) (T : RTy G) (z : red_ext_set G T)
    : transport (fun B => Tm (one; B)) (red_ty_sq M (red_p G T) T.1 z)
        (tm_subst Ty Tm (cwf_pair M (G.2.2 z.1) z.2.1) (cwf_q M G.2.1 T.1))
      = z.2.1.
  Proof.
    apply path_tm_total. refine (total_transport_fwd M _ _ @ _).
    exact ((cwf_ext_tm_subst M _)^ @ cwf_ext_tm_pair M _ _).
  Qed.

  Definition red_q (G : red_ctx M) (T : RTy G) : RTm (red_ext G T) (red_ty_fmor M U (red_p G T) T)
    := (cwf_q M G.2.1 T.1; fun z => transport El (ap (T.2 z.1) (red_q_tm G T z)^) z.2.2).

  Example red_q_fst (G : red_ctx M) (T : RTy G) : (red_q G T).1 = cwf_q M G.2.1 T.1 := idpath.

  (** * 2. Substitutions into the comprehension *)

  (** Pairs are equal when their substitutions are and their terms are,
      with their types. *)
  Lemma path_cwf_pair {Γ Δ : C} {A : Ty Γ} {s s' : hom Δ Γ} (a : Tm (Δ; ty_subst Ty s A))
    (a' : Tm (Δ; ty_subst Ty s' A)) (e : s = s')
    (f : ((ty_subst Ty s A; a) : TT Δ) = (ty_subst Ty s' A; a'))
    : cwf_pair M s a = cwf_pair M s' a'.
  Proof. destruct e. apply ap. exact (path_tm_total M a a' f). Qed.

  (** [⟨m, N⟩ : (Y, Δ, η) -> (X, Γ, ξ).(A, P)] sends [y] to [f y], the
      closed term [N[η y]] and its witness, over [⟨s, N⟩]. *)
  Definition red_pair {G D : red_ctx M} {T : RTy G} (m : hom D G) (N : RTm D (red_ty_fmor M U m T))
    : hom D (red_ext G T).
  Proof.
    refine ((fun y => (fst m.1 y; (transport (fun B => Tm (one; B)) (red_ty_sq M m T.1 y)
                                     (tm_subst Ty Tm (D.2.2 y) N.1); N.2 y)),
             cwf_pair M (snd m.1) N.1); _).
    funext y. cbn.
    refine (path_cwf_pair _ _ (red_sq M m y) _ @ (cwf_pair_comp M _ _ _)^).
    exact (total_transport_fwd M _ _ @ (total_transport_fwd M _ _)^).
  Defined. (* data: its components are computed with *)

  Example red_pair_snd {G D : red_ctx M} {T : RTy G} (m : hom D G) (N : RTm D (red_ty_fmor M U m T))
    : snd (red_pair m N).1 = cwf_pair M (snd m.1) N.1
    := idpath.

  (** Transport of terms along a family of types keeps the term of [M],
      with its type, and the witnesses, up to the codes. *)
  Lemma red_tm_transport_fam_fst {G : red_ctx M} {I : Type} (F : I -> RTy G) {i j : I} (e : i = j)
    (N : RTm G (F i))
    : (((F j).1; (transport (fun k => RTm G (F k)) e N).1) : TT G.2.1) = ((F i).1; N.1).
  Proof. destruct e. reflexivity. Qed.

  Lemma red_tm_transport_fam {G : red_ctx M} {I : Type} (F : I -> RTy G) {i j : I} (e : i = j)
    (N : RTm G (F i)) (x : G.1)
    : {l : (F i).2 x (tm_subst Ty Tm (G.2.2 x) N.1)
           = (F j).2 x (tm_subst Ty Tm (G.2.2 x) (transport (fun k => RTm G (F k)) e N).1)
       & (transport (fun k => RTm G (F k)) e N).2 x = transport El l (N.2 x)}.
  Proof. destruct e. exact (idpath; idpath). Qed.

  Local Notation red_ext_map G T D := (cwf_ext_map (red_ty M U) (red_tm M U El) (red_p G T) (red_q G T) D).

  Lemma red_ext_map_pair {G D : red_ctx M} {T : RTy G} (m : hom D G) (N : RTm D (red_ty_fmor M U m T))
    : red_ext_map G T D (red_pair m N) = (m; N).
  Proof.
    srefine (path_sigma' _ _ _).
    - apply path_comma_mor. exact (path_prod' idpath (cwf_p_pair M _ _)).
    - srefine (path_redtm M U El _ _ _ _).
      + apply path_tm_total.
        refine (red_tm_transport_fam_fst (fun s => ty_subst (red_ty M U) s T) _ _ @ _).
        refine (red_tm_transport_fam_fst (fun B => B) _ _ @ _).
        exact ((cwf_ext_tm_subst M _)^ @ cwf_ext_tm_pair M _ _).
      + intros y l.
        refine (ap (transport El l)
                  (red_tm_transport_fam (fun s => ty_subst (red_ty M U) s T) _ _ y).2 @ _).
        refine (ap (transport El l)
                  (ap (transport El _) (red_tm_transport_fam (fun B => B) _ _ y).2) @ _).
        cbn. rewrite <- !transport_pp. apply transport_el_loop.
  Qed.

  Lemma red_pair_ext_map {G D : red_ctx M} {T : RTy G} (u : hom D (red_ext G T))
    : red_pair (red_ext_map G T D u).1 (red_ext_map G T D u).2 = u.
  Proof.
    apply path_comma_mor. apply path_prod'.
    - funext y. cbn. apply (path_sigma' _ idpath). cbn. srefine (path_sigma' _ _ _).
      + apply path_tm_total. refine (total_transport_fwd M _ _ @ _).
        refine (ap (total_tm_fmor M ((D.2).2 y))
                  (red_tm_transport_fam_fst (fun B : RTy D => B)
                     (ty_subst_comp (red_ty M U) u (red_p G T) T)^ (red_tm_sub M U El u (red_q G T)))
                  @ _).
        refine ((total_tm_fmor_comp M (snd u.1) ((D.2).2 y) (cwf_total_el M _ T.1))^ @ _).
        refine (ap (fun g => total_tm_fmor M g (cwf_total_el M _ _)) (red_sq M u y)^ @ _).
        exact ((cwf_ext_tm_subst M _)^ @ cwf_ext_tm_pair M _ _).
      + refine (transport_compose El (T.2 (fst u.1 y).1) _ _ @ _).
        refine (ap (transport El _)
                  (red_tm_transport_fam (fun B : RTy D => B)
                     (ty_subst_comp (red_ty M U) u (red_p G T) T)^
                     (red_tm_sub M U El u (red_q G T)) y).2 @ _).
        cbn. rewrite <- !transport_pp. apply transport_el_loop.
    - apply path_cwf_ext.
      + exact (cwf_p_pair M _ _).
      + refine (cwf_ext_tm_pair M _ _ @ _).
        refine (red_tm_transport_fam_fst (fun B : RTy D => B)
                  (ty_subst_comp (red_ty M U) u (red_p G T) T)^ (red_tm_sub M U El u (red_q G T))
                  @ _).
        exact (cwf_ext_tm_subst M _)^.
  Qed.

  Lemma isequiv_red_ext_map (G : red_ctx M) (T : RTy G) (D : red_ctx M)
    : IsEquiv (red_ext_map G T D).
  Proof.
    snapply (isequiv_adjointify _ (fun mN => red_pair mN.1 mN.2)).
    - intros [m N]. exact (red_ext_map_pair m N).
    - exact red_pair_ext_map.
  Defined. (* computes: substitution extension is its inverse, red_pair *)

  (** * 3. The reducibility cwf and its projection *)

  Definition red_cwf : CwF (red_ctx M)
    := Build_CwF _ (red_ctx M) (red_ty M U) (red_tm M U El) (glue_terminal (cwf_global M) one)
         (isterminal_glue (cwf_global M) one (cwf_empty_terminal M)) red_ext red_p red_q
         isequiv_red_ext_map.

  (** Substitution extension in the reducibility cwf is [⟨s, a⟩] over [M]. *)
  Example red_cwf_pair_snd {G D : red_ctx M} {T : RTy G} (m : hom D G)
    (N : RTm D (red_ty_fmor M U m T))
    : snd (cwf_pair red_cwf m N).1 = cwf_pair M (snd m.1) N.1
    := idpath.

  Example red_cwf_empty : (cwf_empty red_cwf).2.1 = one := idpath.

  (** Forgetting the sets and the predicates. *)
  Definition red_proj : CwFMor red_cwf M
    := @Build_CwFMor _ _ _ red_cwf M (glue_forget (cwf_global M)) (fun G T => T.1)
         (fun G D s T => idpath) (fun G T N => N.1) (fun G D s T N => idpath) idpath
         (fun G T => idpath) (fun G T => idpath).

  Example red_proj_ext (G : red_ctx M) (T : RTy G)
    : cm_fun red_proj (cwf_ext red_cwf G T) = cwf_ext M G.2.1 T.1
    := idpath.

  Example red_proj_tm (G : red_ctx M) (T : RTy G) (N : RTm G T) : cm_tm red_proj N = N.1
    := idpath.

End ReducibilityCwF.
