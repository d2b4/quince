(** Glued types of a pseudo cwf-morphism. For a pseudo cwf-morphism
    [Q : N -> M] whose functor of contexts is [F : D -> C], the glued
    contexts are the comma category [1 ↓ F] ([glue_ctx]): triples
    [(Γ, X, φ : Γ -> FX)], with pairs [(u, v)] making the square commute
    as morphisms. A glued type over [(Γ, X, φ)] ([GlueTy]) is a triple
    [(A, B, ψ)] of a type [A] of [M] over [Γ], a type [B] of [N] over [X]
    and an isomorphism [ψ : A ≅ Q(B)[φ]] in the category of types over
    [Γ]. Along [(u, v) : (Δ, Y, φ') -> (Γ, X, φ)] it is substituted to
    [(A[u], B[v], ψ')] ([cwf_glue_subst]), where [ψ'] is [ψ[u]] followed
    by the path [Q(B)[φ][u] = Q(B)[Fv][φ']] of the square and by
    [θ_{B,v}[φ'] : Q(B)[Fv][φ'] ≅ Q(B[v])[φ']] ([glue_subst_iso]). Two
    glued types are equal when their components are, with the
    isomorphisms agreeing along the paths ([path_glue_ty]); with it,
    substitution along the identity is the identity ([cwf_glue_subst_id],
    from [θ]'s unit law) and along a composite is the composite
    ([cwf_glue_subst_comp], from [θ]'s composition law and the square of
    the second morphism), so the glued types form a presheaf of sets
    on [1 ↓ F] ([cwf_glue_ty]).

    Original. It is the presheaf of types of the glued cwf [Gl(Q)], the
    route this library takes to the 2-cell of Castellan, Clairambault and
    Dybjer, "Undecidability of equality in the free locally cartesian
    closed category (extended version)", Logical Methods in Computer
    Science 13(4), 2017, arXiv 1504.03995v3, section 3.4.1 (pages 11-12),
    in place of that paper's induction on the rules: the term model's
    strict morphism into [Gl(Q)] projects to a 2-cell. The types carry
    isomorphisms [ψ], not morphisms, because that 2-cell's components on
    types are isomorphisms.

    Contents:
    1. Glued contexts and glued types
    2. Substitution and its laws
    3. The presheaf of glued types

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso Comma FullyFaithful.
From Quince.TypeTheory Require Import CwF CwFTypeCat CwFTySubst CwFPseudoMor CwFTySubstLaws CwFTyPaths.

Section Glue.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation TyN := (cwf_ty N).
  Local Notation tymor Γ e := (iso_mor (idtoiso (C := ty_precategory M Γ) e)).

  (** * 1. Glued contexts and glued types *)

  Definition glue_ctx : PreCategory := comma (functor_identity C) F.

  Example glue_ctx_ob : cat_ob glue_ctx = {Γ : C & {X : D & hom Γ (F X)}} := idpath.

  Definition GlueTy (x : glue_ctx) : Type
    := {A : TyM x.1 & {B : TyN x.2.1
         & Iso (C := ty_precategory M x.1) A (ty_subst TyM x.2.2 (pm_ty P B))}}.

  Global Instance ishset_glue_ty (x : glue_ctx) : IsHSet (GlueTy x) := _.

  (** The glued type of a type [B] of [N]: [(Q(B)[φ], B, id)]. *)
  Definition glue_ty_of {x : glue_ctx} (B : TyN x.2.1) : GlueTy x
    := (ty_subst TyM x.2.2 (pm_ty P B); (B; iso_id _)).

  Example glue_ty_of_ty {x : glue_ctx} (B : TyN x.2.1)
    : (glue_ty_of B).1 = ty_subst TyM x.2.2 (pm_ty P B) := idpath.

  Lemma path_glue_ty {x : glue_ctx} (z w : GlueTy x) (a : z.1 = w.1) (b : z.2.1 = w.2.1)
    (c : ty_comp M x.1 (iso_mor z.2.2)
           (tymor x.1 (ap (fun B => ty_subst TyM x.2.2 (pm_ty P B)) b))
         = ty_comp M x.1 (tymor x.1 a) (iso_mor w.2.2))
    : z = w.
  Proof.
    destruct z as [A [B ψ]], w as [A' [B' ψ']]; cbn in *. destruct a, b.
    apply (ap (fun t => (A; (B; t)))). apply path_iso.
    exact ((ty_id_r M _)^ @ c @ ty_id_l M _).
  Qed.

  (** * 2. Substitution and its laws *)

  (** [Q(B)[φ][u] = Q(B)[u · φ] = Q(B)[φ' · Fv] = Q(B)[Fv][φ']], along the square of [(u, v)]. *)
  Definition glue_subst_path {x y : glue_ctx} (m : hom y x) (B : TyN x.2.1)
    : ty_subst TyM (fst m.1) (ty_subst TyM x.2.2 (pm_ty P B))
      = ty_subst TyM y.2.2 (ty_subst TyM (fmor F (snd m.1)) (pm_ty P B))
    := (ty_subst_comp TyM (fst m.1) x.2.2 _)^
       @ ap (fun w => ty_subst TyM w (pm_ty P B)) m.2
       @ ty_subst_comp TyM y.2.2 (fmor F (snd m.1)) _.

  Definition glue_subst_iso {x y : glue_ctx} (m : hom y x) (z : GlueTy x)
    : Iso (C := ty_precategory M y.1) (ty_subst TyM (fst m.1) z.1)
        (ty_subst TyM y.2.2 (pm_ty P (ty_subst TyN (snd m.1) z.2.1)))
    := iso_comp (functor_on_iso (ty_subst_functor M (fst m.1)) z.2.2)
         (iso_comp (idtoiso (C := ty_precategory M y.1) (glue_subst_path m z.2.1))
            (functor_on_iso (ty_subst_functor M y.2.2) (pm_theta P (snd m.1) z.2.1))).

  Definition cwf_glue_subst {x y : glue_ctx} (m : hom y x) (z : GlueTy x) : GlueTy y
    := (ty_subst TyM (fst m.1) z.1; (ty_subst TyN (snd m.1) z.2.1; glue_subst_iso m z)).

  (** Substituting [glue_ty_of B] substitutes [B]. *)
  Example cwf_glue_subst_of {x y : glue_ctx} (m : hom y x) (B : TyN x.2.1)
    : (cwf_glue_subst m (glue_ty_of B)).2.1 = ty_subst TyN (snd m.1) B := idpath.

  Example glue_subst_iso_mor {x y : glue_ctx} (m : hom y x) (z : GlueTy x)
    : iso_mor (glue_subst_iso m z)
      = ty_comp M y.1 (ty_subst_hom M (fst m.1) (iso_mor z.2.2))
          (ty_comp M y.1 (tymor y.1 (glue_subst_path m z.2.1))
             (ty_subst_hom M y.2.2 (iso_mor (pm_theta P (snd m.1) z.2.1))))
    := idpath.

  (** [θ_{B, v' · v}] from [θ_{B, v}[Fv']] and [θ_{B[v], v'}], [pm_theta_comp] solved for it. *)
  Lemma pm_theta_comp_split {Z Y X : D} (v' : hom Z Y) (v : hom Y X) (B : TyN X)
    : iso_mor (pm_theta P (cat_comp v' v) B)
      = ty_comp M (F Z) (tymor (F Z) (pm_theta_comp_src P v' v B)^)
          (ty_comp M (F Z) (ty_subst_hom M (fmor F v') (iso_mor (pm_theta P v B)))
             (ty_comp M (F Z) (tymor (F Z) idpath)
                (ty_comp M (F Z) (iso_mor (pm_theta P v' (ty_subst TyN v B)))
                   (tymor (F Z) (pm_theta_comp_tgt P v' v B))))).
  Proof.
    rewrite (tymor_1_l M), <- (@pm_theta_comp _ _ _ _ _ P (pcm_coh _ _ P)).
    rewrite (tymor_pp_l M), concat_Vp. exact (tymor_1_l M _)^.
  Qed.

  Lemma cwf_glue_subst_id (x : glue_ctx) (z : GlueTy x) : cwf_glue_subst (cat_id x) z = z.
  Proof.
    destruct x as [Γ [X φ]], z as [A [B ψ]].
    snapply path_glue_ty; [exact (ty_subst_id TyM A) | exact (ty_subst_id TyN B) |].
    change (ty_comp M Γ (ty_comp M Γ (ty_subst_hom M (cat_id Γ) (iso_mor ψ))
              (ty_comp M Γ (tymor Γ (glue_subst_path (cat_id (A := glue_ctx) (Γ; (X; φ))) B))
                 (ty_subst_hom M φ (iso_mor (pm_theta P (cat_id X) B)))))
              (tymor Γ (ap (fun B0 => ty_subst TyM φ (pm_ty P B0)) (ty_subst_id TyN B)))
            = ty_comp M Γ (tymor Γ (ty_subst_id TyM A)) (iso_mor ψ)).
    rewrite (ty_subst_hom_cat_id M (iso_mor ψ)), (@pm_theta_unit _ _ _ _ _ P (pcm_coh _ _ P) X B),
      (ty_subst_hom_tymor M).
    rewrite !(ty_assoc M), !(tymor_pp_l M), (tymor_pp M).
    refine (_ @ ap (ty_comp M Γ _) (ty_id_r M (iso_mor ψ))).
    exact (tymor_sandwich M (iso_mor ψ) _ _ _ idpath).
  Qed.

  Lemma cwf_glue_subst_comp {x y w : glue_ctx} (m : hom y x) (n : hom w y) (z : GlueTy x)
    : cwf_glue_subst (cat_comp n m) z = cwf_glue_subst n (cwf_glue_subst m z).
  Proof.
    snapply path_glue_ty;
      [exact (ty_subst_comp TyM (fst n.1) (fst m.1) z.1)
      | exact (ty_subst_comp TyN (snd n.1) (snd m.1) z.2.1) |].
    unfold cwf_glue_subst; cbn [proj1 proj2]. rewrite !glue_subst_iso_mor. cbn [proj1 proj2].
    (* [ψ[u' · u] = e · ψ[u][u'] · e'] on the left, and an identity at the end of the right. *)
    rewrite (ty_subst_hom_cat_comp M (fst n.1) (fst m.1)).
    refine (_ @ ap (ty_comp M w.1 _) (tymor_1_r M _)).
    (* [θ_{B, v' · v}] split by [pm_theta_comp], and substitution pushed inside. *)
    rewrite (pm_theta_comp_split (snd n.1) (snd m.1)).
    rewrite !(ty_subst_hom_comp M), !(ty_subst_hom_tymor M).
    (* [θ_{B, v}[φ'][u'] = e · θ_{B, v}[Fv'][φ''] · e'], along the square of [n]. *)
    rewrite (ty_subst_hom_cat_comp_inv M (fst n.1) y.2.2).
    rewrite (ty_subst_hom_along M n.2 (iso_mor (pm_theta P (snd m.1) z.2.1))).
    rewrite (ty_subst_hom_cat_comp M w.2.2 (fmor F (snd n.1))
               (iso_mor (pm_theta P (snd m.1) z.2.1))).
    (* Both sides are [ψ[u][u']], [θ_{B, v}[Fv'][φ'']] and [θ_{B[v], v'}[φ'']] between paths. *)
    rewrite !(ty_assoc M), !(tymor_pp_l M), (tymor_pp M).
    apply (tymor_sandwich3 M).
  Qed.

  (** * 3. The presheaf of glued types *)

  Definition cwf_glue_ty_ob (x : opposite glue_ctx) : HSet := Build_HSet (GlueTy x).

  Example cwf_glue_ty_ob_carrier (x : glue_ctx) : cwf_glue_ty_ob x = GlueTy x :> Type := idpath.

  Definition cwf_glue_ty : Functor (opposite glue_ctx) hset_precategory.
  Proof.
    srefine (Build_Functor (opposite glue_ctx) hset_precategory cwf_glue_ty_ob
               (fun x y m => cwf_glue_subst m) _ _).
    - intro x. apply path_forall; intro z. exact (cwf_glue_subst_id x z).
    - intros x y w m n. apply path_forall; intro z. exact (cwf_glue_subst_comp m n z).
  Defined. (* data: glued types are substituted by cwf_glue_subst *)

  Example cwf_glue_subst_ty {x y : glue_ctx} (m : hom y x) (z : cwf_glue_ty x)
    : (ty_subst cwf_glue_ty m z).1 = ty_subst TyM (fst m.1) z.1 := idpath.

  Example cwf_glue_subst_base {x y : glue_ctx} (m : hom y x) (z : cwf_glue_ty x)
    : (ty_subst cwf_glue_ty m z).2.1 = ty_subst TyN (snd m.1) z.2.1 := idpath.

End Glue.
