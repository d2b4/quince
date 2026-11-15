(** Substitution of type morphisms along identities, composites and
    paths. In a category with families, substitution [f ↦ f[s]] of
    [CwFTySubst] is a functor between the categories of types of
    [CwFTypeCat] for each [s], but [A[id]] is only equal to [A], and
    [A[u · s]] to [A[s][u]], along paths of types. Here [f[id]] is [f]
    and [f[u · s]] is [f[s][u]] between the morphisms of those paths
    ([ty_subst_hom_cat_id], [ty_subst_hom_cat_comp]), and [f[w]] is
    [f[w']] between those of a path [w = w'] ([ty_subst_hom_along]).
    Each follows from the characterization of [f[s]] by its composite
    with the weakening [s⁺] ([ty_subst_hom_unique]).

    Original. They are the laws the types of the glued cwf of a pseudo
    cwf-morphism need to form a presheaf; that cwf gives the 2-cell of
    Castellan, Clairambault and Dybjer, "Categories with families:
    unityped, simply typed, dependently typed", arXiv 1504.03995v3,
    section 3.4.1 (pages 11-12), whose construction substitutes the
    isomorphisms [ψ] along composites.

    Contents:
    1. Paths of types
    2. Along a path of substitutions
    3. Along the identity and a composite

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFTypeCat CwFTySubst CwFMorPiEval.

Section Laws.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation tymor Γ e := (iso_mor (idtoiso (C := ty_precategory M Γ) e)).

  (** * 1. Paths of types *)

  (** [e · e'] as one path. *)
  Lemma tymor_pp {Γ : C} {A B D : Ty Γ} (e : A = B) (e' : B = D)
    : ty_comp M Γ (tymor Γ e) (tymor Γ e') = tymor Γ (e @ e').
  Proof. destruct e, e'. exact (id_left _). Qed.

  (** Types form a set, so two paths of types have one morphism. *)
  Lemma tymor_hset {Γ : C} {A B : Ty Γ} (e e' : A = B) : tymor Γ e = tymor Γ e'.
  Proof. exact (ap (fun x => tymor Γ x) (path_ishprop e e')). Qed.

  Example tymor_idpath {Γ : C} (A : Ty Γ) : tymor Γ (idpath A) = ty_id M Γ A := idpath.

  (** * 2. Along a path of substitutions *)

  (** [f[w] = e · f[w'] · e'] for [w = w']. *)
  Lemma ty_subst_hom_along {Γ Δ : C} {w w' : hom Δ Γ} (r : w = w') {A B : Ty Γ}
    (f : ty_hom M Γ A B)
    : ty_subst_hom M w f
      = ty_comp M Δ (tymor Δ (ap (fun x => ty_subst Ty x A) r))
          (ty_comp M Δ (ty_subst_hom M w' f) (tymor Δ (ap (fun x => ty_subst Ty x B) r)^)).
  Proof.
    destruct r. apply path_ext_over. cbn. exact ((id_right _)^ @ (id_left _)^).
  Qed.

  (** * 3. Along the identity and a composite *)

  (** [id⁺] is the morphism of [A[id] = A]. *)
  Lemma cwf_weaken_cat_id {Γ : C} (A : Ty Γ)
    : cwf_weaken M (cat_id Γ) A = (tymor Γ (ty_subst_id Ty A)).1.
  Proof.
    refine ((id_left _)^ @ _).
    refine (ap (fun g => cat_comp g.1 (cwf_weaken M (cat_id Γ) A))
              (tymor_pp (ty_subst_id Ty A) (ty_subst_id Ty A)^
               @ ap (fun e => tymor Γ e) (concat_pV _))^ @ _).
    refine (assoc' _ _ _ @ _).
    refine (ap (cat_comp _) (weaken_id_tymor M A (ty_subst_id Ty A)^) @ _).
    exact (id_right _).
  Qed.

  (** [f[id] = e · f · e'], for [e : A[id] = A] and [e' : B = B[id]]. *)
  Lemma ty_subst_hom_cat_id {Γ : C} {A B : Ty Γ} (f : ty_hom M Γ A B)
    : ty_subst_hom M (cat_id Γ) f
      = ty_comp M Γ (tymor Γ (ty_subst_id Ty A))
          (ty_comp M Γ f (tymor Γ (ty_subst_id Ty B)^)).
  Proof.
    symmetry. apply ty_subst_hom_unique. cbn.
    refine (assoc' _ _ _ @ _). refine (ap (cat_comp _) (assoc' _ _ _) @ _).
    refine (ap (fun g => cat_comp _ (cat_comp f.1 g)) (weaken_id_tymor M B _) @ _).
    refine (ap (cat_comp _) (id_right _) @ _).
    exact (ap (fun g => cat_comp g f.1) (cwf_weaken_cat_id A)^).
  Qed.

  (** [f[u · s] = e · f[s][u] · e'], for [e : A[u · s] = A[s][u]] and
      [e' : B[s][u] = B[u · s]]. *)
  Lemma ty_subst_hom_cat_comp {Γ Δ Θ : C} (u : hom Θ Δ) (s : hom Δ Γ) {A B : Ty Γ}
    (f : ty_hom M Γ A B)
    : ty_subst_hom M (cat_comp u s) f
      = ty_comp M Θ (tymor Θ (ty_subst_comp Ty u s A))
          (ty_comp M Θ (ty_subst_hom M u (ty_subst_hom M s f))
             (tymor Θ (ty_subst_comp Ty u s B)^)).
  Proof.
    symmetry. apply ty_subst_hom_unique.
    set (g := ty_subst_hom M u (ty_subst_hom M s f)).
    change (cat_comp (cat_comp (tymor Θ (ty_subst_comp Ty u s A)).1
                        (cat_comp g.1 (tymor Θ (ty_subst_comp Ty u s B)^).1))
              (cwf_weaken M (cat_comp u s) B)
            = cat_comp (cwf_weaken M (cat_comp u s) A) f.1).
    (* [(u · s)⁺ = e · u⁺ · s⁺] on both sides. *)
    rewrite <- (weaken_comp_tymor M u s (cat_comp u s) B idpath (ty_subst_comp Ty u s B)).
    rewrite <- (weaken_comp_tymor M u s (cat_comp u s) A idpath (ty_subst_comp Ty u s A)).
    rewrite !(assoc' (A := C)). apply ap.
    rewrite (assoc (A := C) (tymor Θ _).1 (tymor Θ _).1).
    change (cat_comp (tymor Θ (ty_subst_comp Ty u s B)^).1 (tymor Θ (ty_subst_comp Ty u s B)).1)
      with (ty_comp M Θ (tymor Θ (ty_subst_comp Ty u s B)^) (tymor Θ (ty_subst_comp Ty u s B))).1.
    rewrite (tymor_pp _ _), concat_Vp.
    refine (ap (cat_comp g.1) (id_left _) @ _).
    (* [f[s][u] · u⁺ · s⁺ = u⁺ · f[s] · s⁺ = u⁺ · s⁺ · f]. *)
    refine (assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w _) (ty_subst_hom_weaken M u (ty_subst_hom M s f)) @ _).
    refine (assoc' _ _ _ @ _). apply ap.
    exact (ty_subst_hom_weaken M s f).
  Qed.

End Laws.
