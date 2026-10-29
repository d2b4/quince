(** Strict morphisms of categories with families preserving Σ-types.
    A strict morphism [F] from [M] to [N] sends a substitution
    [u : Δ -> Γ.A] to one into [F Γ . F A] ([cm_ext_hom]), along [F]'s
    path [F (Γ.A) = F Γ . F A]; its projection is [F (u · p)] and its
    term is [F] of [q[u]]. So [F ⟨id, a⟩] is [⟨id, F a⟩] ([cm_inst]),
    and [F (B[⟨id, a⟩])] is [F B] at [⟨id, F a⟩] ([cm_inst_ty]). A pair
    [(a, b)] for [A] and [B] then goes to the pair [(F a, F b)] for
    [F A] and [F B] ([cm_pairs]). [F] preserves Σ-structures when it
    sends [Σ(A, B)] to [Σ(F A, F B)] and [⟨a, b⟩] to [⟨F a, F b⟩]
    ([PreservesSigma]); then it sends [fst c] to [fst (F c)].

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, section 5 (page 36), after Definition 26, where a
    strict cwf-morphism preserves a Σ-structure when it maps the
    components of the source to those of the target on the nose, and
    Theorem 10 (page 43).

    Contents:
    1. Substitutions into a comprehension
    2. Instantiation
    3. Σ-types

    Layer: TypeTheory.
    Dependencies: CwF, CwFWeaken, CwFSigma, NaturalModelCwF,
    CwFMorphism, CwFTransport, CwFMorPi; Categories Category, Functor,
    Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFSigma CwFMorphism
  CwFTransport CwFMorPi.

(** A substitution into a comprehension, read by a comprehension's
    data along a path of objects. *)
Lemma cwf_ext_map_transport `{Funext} {D : PreCategory} (N : CwF D) {Γ : D} {A : cwf_ty N Γ}
  {E E' Δ : D} (e : E = E') (x : cwf_ext_data N Γ A E) (u : hom Δ E)
  : cwf_ext_map (cwf_ty N) (cwf_tm N) (transport (cwf_ext_data N Γ A) e x).1
      (transport (cwf_ext_data N Γ A) e x).2 Δ (transport (fun X : D => hom Δ X) e u)
    = cwf_ext_map (cwf_ty N) (cwf_tm N) x.1 x.2 Δ u.
Proof. destruct e. reflexivity. Qed.

Section Preserves.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (F : CwFMor M N).

  (** * 1. Substitutions into a comprehension *)

  (** [F u] as a substitution into [F Γ . F A]. *)
  Definition cm_ext_hom {Γ Δ : C} {A : cwf_ty M Γ} (u : hom Δ (cwf_ext M Γ A))
    : hom (cm_fun F Δ) (cwf_ext N (cm_fun F Γ) (cm_ty F A))
    := transport (fun X : D => hom (cm_fun F Δ) X) (cm_ext F Γ A) (fmor (cm_fun F) u).

  (** [F] on a term with its type. *)
  Definition cm_total {Δ : C} (z : total_tm_ob M Δ) : total_tm_ob N (cm_fun F Δ)
    := (cm_ty F z.1; cm_tm F z.2).

  Lemma cm_total_fmor {Δ Θ : C} (s : hom Θ Δ) (z : total_tm_ob M Δ)
    : cm_total (total_tm_fmor M s z) = total_tm_fmor N (fmor (cm_fun F) s) (cm_total z).
  Proof. exact (path_sigma' _ (cm_ty_subst F s z.1) (cm_tm_subst F s z.1 z.2)). Qed.

  (** [F u] read by [N]'s comprehension is [F u] read by [F p] and [F q]. *)
  Lemma cm_ext_mor {Γ Δ : C} {A : cwf_ty M Γ} (u : hom Δ (cwf_ext M Γ A))
    : cwf_ext_mor N (cm_ext_hom u)
      = cwf_ext_map (cwf_ty N) (cwf_tm N) (fmor (cm_fun F) (cwf_p M Γ A))
          (transport (fun B => cwf_tm N (cm_fun F (cwf_ext M Γ A); B))
             (cm_ty_subst F (cwf_p M Γ A) A) (cm_tm F (cwf_q M Γ A)))
          (cm_fun F Δ) (fmor (cm_fun F) u).
  Proof.
    refine (ap (fun y : cwf_ext_data N _ _ _ =>
                  cwf_ext_map (cwf_ty N) (cwf_tm N) y.1 y.2 _ (cm_ext_hom u))
              (cm_ext_pq F Γ A)^ @ _).
    exact (cwf_ext_map_transport N (cm_ext F Γ A) _ _).
  Qed.

  (** [F u · p = F (u · p)]. *)
  Lemma cm_ext_hom_p {Γ Δ : C} {A : cwf_ty M Γ} (u : hom Δ (cwf_ext M Γ A))
    : cat_comp (cm_ext_hom u) (cwf_p N (cm_fun F Γ) (cm_ty F A))
      = fmor (cm_fun F) (cat_comp u (cwf_p M Γ A)).
  Proof. exact ((cm_ext_mor u)..1 @ (fmor_comp (cm_fun F) u (cwf_p M Γ A))^). Qed.

  (** [q[F u] = F (q[u])], with their types. *)
  Lemma cm_ext_tm {Γ Δ : C} {A : cwf_ty M Γ} (u : hom Δ (cwf_ext M Γ A))
    : cwf_ext_tm N (cm_ext_hom u) = cm_total (cwf_ext_tm M u).
  Proof.
    refine (ap (fun y : {s : hom (cm_fun F Δ) (cm_fun F Γ) &
                          cwf_tm N (cm_fun F Δ; ty_subst (cwf_ty N) s (cm_ty F A))} =>
                  ((ty_subst (cwf_ty N) y.1 (cm_ty F A); y.2) : total_tm_ob N _))
              (cm_ext_mor u) @ _).
    refine (total_transport N (ty_subst_comp (cwf_ty N) _ _ _) _ @ _).
    refine (ap (total_tm_fmor N (fmor (cm_fun F) u))
              (path_sigma' _ (cm_ty_subst F (cwf_p M Γ A) A) idpath)^ @ _).
    refine ((cm_total_fmor u (cwf_total_el M Γ A))^ @ _).
    exact (ap cm_total (cwf_ext_tm_subst M u)^).
  Qed.

  (** * 2. Instantiation *)

  (** [F ⟨id, a⟩ = ⟨id, F a⟩]. *)
  Theorem cm_inst {Γ : C} {A : cwf_ty M Γ} (a : cwf_tm M (Γ; A))
    : cm_ext_hom (cwf_inst M a) = cwf_inst N (cm_tm F a).
  Proof.
    apply path_cwf_ext.
    - refine (cm_ext_hom_p _ @ ap (fmor (cm_fun F)) (cwf_p_inst M a) @ fmor_id (cm_fun F) Γ @ _).
      exact (cwf_p_inst N (cm_tm F a))^.
    - refine (cm_ext_tm _ @ ap cm_total (cwf_ext_tm_inst M a) @ _).
      exact (cwf_ext_tm_inst N (cm_tm F a))^.
  Qed.

  (** [F (B[⟨id, a⟩]) = F B[⟨id, F a⟩]]. *)
  Definition cm_inst_ty {Γ : C} {A : cwf_ty M Γ} (a : cwf_tm M (Γ; A))
    (B : cwf_ty M (cwf_ext M Γ A))
    : cm_ty F (ty_subst (cwf_ty M) (cwf_inst M a) B)
      = ty_subst (cwf_ty N) (cwf_inst N (cm_tm F a)) (cm_ty_ext F B)
    := cm_ty_subst F (cwf_inst M a) B @ ty_subst_transport N idpath (cm_ext F Γ A) _ (cm_ty F B)
         @ ap (fun u => ty_subst (cwf_ty N) u (cm_ty_ext F B)) (cm_inst a).

  (** * 3. Σ-types *)

  (** [(a, b) ↦ (F a, F b)]. *)
  Definition cm_pairs {Γ : C} {A : cwf_ty M Γ} {B : cwf_ty M (cwf_ext M Γ A)}
    (x : sig_tm_pairs M A B) : sig_tm_pairs N (cm_ty F A) (cm_ty_ext F B)
    := (cm_tm F x.1;
        transport (fun B' => cwf_tm N (cm_fun F Γ; B')) (cm_inst_ty x.1 B) (cm_tm F x.2)).

  Record PreservesSigma (S : SigmaStr M) (S' : SigmaStr N) := {
    pres_sig_ty : forall (Γ : C) (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A)),
      cm_ty F (sig_ty S A B) = sig_ty S' (cm_ty F A) (cm_ty_ext F B) ;
    pres_sig_pair : forall (Γ : C) (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A))
      (x : sig_tm_pairs M A B),
      transport (fun B' => cwf_tm N (cm_fun F Γ; B')) (pres_sig_ty Γ A B) (cm_tm F (sig_pair S x))
      = sig_pair S' (cm_pairs x) }.

  (** [F (fst c) = fst (F c)]. *)
  Lemma preserves_sig_fst {S : SigmaStr M} {S' : SigmaStr N} (h : PreservesSigma S S') {Γ : C}
    {A : cwf_ty M Γ} {B : cwf_ty M (cwf_ext M Γ A)} (c : cwf_tm M (Γ; sig_ty S A B))
    : cm_tm F (sig_fst S c)
      = sig_fst S'
          (transport (fun B' => cwf_tm N (cm_fun F Γ; B')) (pres_sig_ty _ _ h Γ A B) (cm_tm F c)).
  Proof.
    refine (_ @ ap (fun c' => sig_fst S'
                      (transport (fun B' => cwf_tm N (cm_fun F Γ; B')) _ (cm_tm F c')))
              (@eisretr _ _ _ (sig_pair_equiv _ S Γ A B) c)).
    refine (_ @ ap (sig_fst S') (pres_sig_pair _ _ h Γ A B _)^).
    exact (sig_fst_pair N S' (cm_pairs (sig_unpair M S c)))^.
  Qed.

End Preserves.

Arguments pres_sig_ty {_ C D M N F S S'} h Γ A B : rename.
Arguments pres_sig_pair {_ C D M N F S S'} h Γ A B x : rename.

(** The identity morphism preserves each Σ-structure. *)
Example cwfmor_id_preserves_sigma `{Funext} {C : PreCategory} (M : CwF C) (S : SigmaStr M)
  : PreservesSigma (cwfmor_id M) S S.
Proof.
  snapply (@Build_PreservesSigma _ _ _ M M (cwfmor_id M) S S (fun Γ A B => idpath)).
  intros Γ A B x. apply (ap (sig_pair S)). snapply path_sigma'; [reflexivity |].
  exact (ap (fun e => transport (fun B' => cwf_tm M (Γ; B')) e x.2) (path_ishprop idpath _)).
Qed.
