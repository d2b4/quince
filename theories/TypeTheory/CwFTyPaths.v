(** Paths of types and weakenings in a category with families. A path
    [e : Y = Y'] of types over [Γ] gives an isomorphism of the category of
    types of [CwFTypeCat], whose morphism [Γ.Y -> Γ.Y'] is written
    [tymor Γ e] here. Concatenation of paths is composition
    ([tymor_pp]), two paths with the same ends give the same morphism
    ([tymor_hset]), and a weakening [u⁺] commutes with these morphisms
    ([weaken_tymor]). Weakenings compose up to the morphism of the path
    [X[w] = X[v][u]] ([weaken_comp_tymor]), [id⁺] is the identity up to
    that of [X = X[id]] ([weaken_id_tymor]), and weakenings along equal
    morphisms agree up to that of the path of their types
    ([weaken_along]). Hence a weakening along a split epimorphism is a
    split epimorphism ([weaken_sect]), and substitution of type
    morphisms ([CwFTySubst]) along a split epimorphism is injective
    ([ty_subst_hom_inj]). Composites are in diagrammatic order.

    Original. These are the lemmas on paths of types that the
    development of Castellan, Clairambault and Dybjer, "Undecidability
    of equality in the free locally cartesian closed category (extended
    version)", Logical Methods in Computer Science 13(4), 2017, arXiv
    1504.03995v3, sections 3.4 and 4.4, uses in [CwFMorPiEval],
    [CwFTySubstLaws] and the files on pseudo cwf-transformations; the
    paper works up to equality of types and states none of them.

    Contents:
    1. Composites of paths
    2. Terms along paths
    3. Weakenings
    4. Split epimorphisms

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTypeCat CwFTySubst.

Section Paths.

  Context `{Funext} {D : PreCategory} (N : CwF D).

  Local Notation Ty := (cwf_ty N).
  Local Notation Tm := (cwf_tm N).
  Local Notation tymor Δ e := (iso_mor (idtoiso (C := ty_precategory N Δ) e)).

  (** * 1. Composites of paths *)

  (** [e · e'] as one path. *)
  Lemma tymor_pp {Γ : D} {A B E : Ty Γ} (e : A = B) (e' : B = E)
    : ty_comp N Γ (tymor Γ e) (tymor Γ e') = tymor Γ (e @ e').
  Proof. destruct e, e'. exact (id_left _). Qed.

  (** Types form a set, so two paths of types have one morphism. *)
  Lemma tymor_hset {Γ : D} {A B : Ty Γ} (e e' : A = B) : tymor Γ e = tymor Γ e'.
  Proof. exact (ap (fun x => tymor Γ x) (path_ishprop e e')). Qed.

  Example tymor_idpath {Γ : D} (A : Ty Γ) : tymor Γ (idpath A) = ty_id N Γ A := idpath.

  Lemma tymor_inv_r {Γ : D} {Y Y' : Ty Γ} (e : Y = Y')
    : cat_comp (tymor Γ e).1 (tymor Γ e^).1 = cat_id (cwf_ext N Γ Y).
  Proof. destruct e. exact (id_left _). Qed.

  Lemma tymor_ext {Γ : D} {Y Y' : Ty Γ} (e : Y = Y')
    : (tymor Γ e).1 = idtomor (ap (cwf_ext N Γ) e).
  Proof. destruct e. reflexivity. Qed.

  (** * 2. Terms along paths *)

  (** A term moved along a path of contexts, pulled back along its morphism. *)
  Lemma total_transportD_idtomor {Y Z : D} (e : Y = Z) (T : Ty Y) (t : Tm (Y; T))
    : ((T; t) : total_tm_ob N Y)
      = total_tm_fmor N (idtomor e)
          (transport (fun W : D => Ty W) e T;
           transportD (fun W : D => Ty W) (fun W T' => Tm (W; T')) e T t).
  Proof. destruct e. exact (total_tm_fmor_id N _ _)^. Qed.

  (** The morphism of a path of types leaves the term of a substitution unchanged. *)
  Lemma cwf_ext_tm_tymor {Γ Δ : D} {Y Y' : Ty Γ} (f : hom Δ (cwf_ext N Γ Y)) (e : Y = Y')
    : cwf_ext_tm N (cat_comp f (tymor Γ e).1) = cwf_ext_tm N f.
  Proof. destruct e. exact (ap (cwf_ext_tm N) (id_right f)). Qed.

  Lemma tymor_total_el {Γ : D} {Y Y' : Ty Γ} (e : Y = Y')
    : total_tm_fmor N (tymor Γ e).1 (cwf_total_el N Γ Y') = cwf_total_el N Γ Y.
  Proof. destruct e. exact (total_tm_fmor_id N _ _). Qed.

  (** * 3. Weakenings *)

  (** [e · u⁺ · v⁺ = w⁺] for [u · v = w], [e] the morphism of [X[w] = X[v][u]]. *)
  Lemma weaken_comp_tymor {Θ Ξ Ω : D} (u : hom Θ Ξ) (v : hom Ξ Ω) (w : hom Θ Ω) (Y : Ty Ω)
    (r : cat_comp u v = w) (e : ty_subst Ty w Y = ty_subst Ty u (ty_subst Ty v Y))
    : cat_comp (tymor Θ e).1 (cat_comp (cwf_weaken N u (ty_subst Ty v Y)) (cwf_weaken N v Y))
      = cwf_weaken N w Y.
  Proof.
    destruct r. apply (path_cwf_ext N).
    - rewrite !(assoc' (A := D)), (cwf_p_weaken N v Y), (assoc (A := D) (cwf_weaken N u _)).
      rewrite (cwf_p_weaken N u), (cwf_p_weaken N), !(assoc (A := D)).
      do 2 apply (ap (fun x => cat_comp x _)). exact (tymor Θ e).2.
    - rewrite (assoc (A := D)), (cwf_ext_tm_weaken_comp N), (cwf_ext_tm_comp N).
      rewrite !(cwf_ext_tm_weaken N). exact (tymor_total_el e).
  Qed.

  (** A weakening commutes with the morphism of a path of types. *)
  Lemma weaken_tymor {Γ Δ : D} (u : hom Δ Γ) {Y Y' : Ty Γ} (k : Y = Y')
    : cat_comp (cwf_weaken N u Y) (tymor Γ k).1
      = cat_comp (tymor Δ (ap (ty_subst Ty u) k)).1 (cwf_weaken N u Y').
  Proof. destruct k. exact (id_right _ @ (id_left _)^). Qed.

  (** Weakenings along equal morphisms: [e · w'⁺ = w⁺] for [w = w']. *)
  Lemma weaken_along {Γ Δ : D} {w w' : hom Δ Γ} (r : w = w') (Y : Ty Γ)
    : cat_comp (tymor Δ (ap (fun x => ty_subst Ty x Y) r)).1 (cwf_weaken N w' Y)
      = cwf_weaken N w Y.
  Proof. destruct r. exact (id_left _). Qed.

  (** [e · id⁺ = id]. *)
  Lemma weaken_id_tymor {Γ : D} (Y : Ty Γ) (e : Y = ty_subst Ty (cat_id Γ) Y)
    : cat_comp (tymor Γ e).1 (cwf_weaken N (cat_id Γ) Y) = cat_id (cwf_ext N Γ Y).
  Proof.
    apply (path_cwf_ext N).
    - rewrite (assoc' (A := D)), (cwf_p_weaken N), (assoc (A := D)), (tymor Γ e).2.
      exact (id_right _ @ (id_left _)^).
    - rewrite (cwf_ext_tm_weaken_comp N), (cwf_ext_tm_subst N), (tymor_total_el e).
      rewrite (cwf_ext_tm_subst N). exact (total_tm_fmor_id N _ _)^.
  Qed.

  (** * 4. Split epimorphisms *)

  (** A weakening along a split epimorphism is a split epimorphism. *)
  Lemma weaken_sect {X Z : D} (r : hom X Z) (r' : hom Z X) (hr : cat_comp r' r = cat_id Z)
    (Y : Ty Z) (e : Y = ty_subst Ty r' (ty_subst Ty r Y))
    : cat_comp (cat_comp (tymor Z e).1 (cwf_weaken N r' (ty_subst Ty r Y))) (cwf_weaken N r Y)
      = cat_id (cwf_ext N Z Y).
  Proof.
    pose (e0 := (ty_subst_comp Ty r' r Y)).
    pose (a := (ty_subst_id Ty Y)^ @ ap (fun x => ty_subst Ty x Y) hr^).
    rewrite (assoc' (A := D)).
    rewrite (tymor_hset e (a @ e0)), <- (tymor_pp a e0), (assoc' (A := D)).
    rewrite (weaken_comp_tymor r' r _ Y idpath e0).
    rewrite <- (weaken_along hr Y), (assoc (A := D)).
    exact (ap (fun g => cat_comp g.1 _) (tymor_pp a _) @ weaken_id_tymor Y _).
  Qed.

  (** Substitution along a split epimorphism is injective on morphisms of types. *)
  Lemma ty_subst_hom_inj {X Z : D} (r : hom X Z) (r' : hom Z X) (hr : cat_comp r' r = cat_id Z)
    {Y Y' : Ty Z} (f1 f2 : ty_hom N Z Y Y') (k : ty_subst_hom N r f1 = ty_subst_hom N r f2)
    : f1 = f2.
  Proof.
    apply path_ext_over.
    pose (e := (ty_subst_id Ty Y)^ @ ap (fun x => ty_subst Ty x Y) hr^ @ ty_subst_comp Ty r' r Y).
    refine ((id_left _)^ @ _ @ id_left _).
    rewrite <- (weaken_sect r r' hr Y e), !(assoc' (A := D)).
    rewrite <- !(ty_subst_hom_weaken N r), k. reflexivity.
  Qed.

End Paths.
