(** Strict morphisms of categories with families. A morphism from a
    category with families [M] on [C] to one [N] on [D] is a functor
    [F : C -> D] with a map of types [A ↦ F A] from [Γ] to [F Γ] and a
    map of terms [a ↦ F a] from [A] to [F A], both preserving
    substitution, [F (A[s]) = (F A)[F s]] and [F (a[s]) = (F a)[F s]],
    sending the empty context to the empty context, and preserving
    context comprehension on the nose: a path [F (Γ.A) = F Γ.F A] along
    which [(F p, F q)] is [(p, q)]. Every category with families has the
    identity morphism, and morphisms compose.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 4 (pages 9-10): the [Fam]-valued natural
    transformation there is here the maps of types and terms with their
    naturality, and the equalities of objects [F 1 = 1] and
    [F (Γ.A) = F Γ.F A] are paths, along which [p] and [q] are
    transported.

    Contents:
    1. Strict morphisms
    2. The identity
    3. Composition
    4. Terms with their types

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF NaturalModelCwF.

(** * 1. Strict morphisms *)

(** A substitution into [Γ] with a term of [A] substituted along it, as
    the pair [(p, q)] of a comprehension is. *)
Definition cwf_ext_data `{Funext} {C : PreCategory} (M : CwF C) (Γ : C) (A : cwf_ty M Γ) (X : C)
  : Type
  := {s : hom X Γ & cwf_tm M (X; ty_subst (cwf_ty M) s A)}.

Example cwf_ext_data_pq `{Funext} {C : PreCategory} (M : CwF C) (Γ : C) (A : cwf_ty M Γ)
  : cwf_ext_data M Γ A (cwf_ext M Γ A) := (cwf_p M Γ A; cwf_q M Γ A).

Section Morphism.

  Context `{Funext} {C D : PreCategory} (M : CwF C) (N : CwF D).

  Record CwFMor := {
    cm_fun : Functor C D ;
    cm_ty : forall Γ : C, cwf_ty M Γ -> cwf_ty N (cm_fun Γ) ;
    cm_ty_subst : forall (Γ Δ : C) (s : hom Δ Γ) (A : cwf_ty M Γ),
      cm_ty Δ (ty_subst (cwf_ty M) s A) = ty_subst (cwf_ty N) (fmor cm_fun s) (cm_ty Γ A) ;
    cm_tm : forall (Γ : C) (A : cwf_ty M Γ), cwf_tm M (Γ; A) -> cwf_tm N (cm_fun Γ; cm_ty Γ A) ;
    cm_tm_subst : forall (Γ Δ : C) (s : hom Δ Γ) (A : cwf_ty M Γ) (a : cwf_tm M (Γ; A)),
      transport (fun B => cwf_tm N (cm_fun Δ; B)) (cm_ty_subst Γ Δ s A)
        (cm_tm Δ _ (tm_subst (cwf_ty M) (cwf_tm M) s a))
      = tm_subst (cwf_ty N) (cwf_tm N) (fmor cm_fun s) (cm_tm Γ A a) ;
    cm_empty : cm_fun (cwf_empty M) = cwf_empty N ;
    cm_ext : forall (Γ : C) (A : cwf_ty M Γ),
      cm_fun (cwf_ext M Γ A) = cwf_ext N (cm_fun Γ) (cm_ty Γ A) ;
    cm_ext_pq : forall (Γ : C) (A : cwf_ty M Γ),
      transport (cwf_ext_data N (cm_fun Γ) (cm_ty Γ A)) (cm_ext Γ A)
        (fmor cm_fun (cwf_p M Γ A);
         transport (fun B => cwf_tm N (cm_fun (cwf_ext M Γ A); B))
           (cm_ty_subst _ _ (cwf_p M Γ A) A) (cm_tm _ _ (cwf_q M Γ A)))
      = (cwf_p N (cm_fun Γ) (cm_ty Γ A); cwf_q N (cm_fun Γ) (cm_ty Γ A)) }.

End Morphism.

Arguments cm_fun {_ C D M N} F : rename.
Arguments cm_ty {_ C D M N} F {Γ} A : rename.
Arguments cm_ty_subst {_ C D M N} F {Γ Δ} s A : rename.
Arguments cm_tm {_ C D M N} F {Γ A} a : rename.
Arguments cm_tm_subst {_ C D M N} F {Γ Δ} s A a : rename.
Arguments cm_empty {_ C D M N} F : rename.
Arguments cm_ext {_ C D M N} F Γ A : rename.
Arguments cm_ext_pq {_ C D M N} F Γ A : rename.

(** * 2. The identity *)

Definition cwfmor_id `{Funext} {C : PreCategory} (M : CwF C) : CwFMor M M
  := @Build_CwFMor _ _ _ M M (functor_identity C) (fun Γ A => A) (fun Γ Δ s A => idpath)
       (fun Γ A a => a) (fun Γ Δ s A a => idpath) idpath (fun Γ A => idpath)
       (fun Γ A => idpath).

Example cwfmor_id_ty `{Funext} {C : PreCategory} (M : CwF C) (Γ : C) (A : cwf_ty M Γ)
  : cm_ty (cwfmor_id M) A = A := idpath.

(** * 3. Composition *)

Section Compose.

  Context `{Funext} {C D E : PreCategory} {M : CwF C} {N : CwF D} {O : CwF E}
    (F : CwFMor M N) (G : CwFMor N O).

  (** A fibrewise map commutes with transport along [ap]. *)
  Lemma transport_ap_fibre {X Y : Type} {P : X -> Type} {Q : Y -> Type} (f : X -> Y)
    (g : forall x, P x -> Q (f x)) {x x' : X} (e : x = x') (z : P x)
    : transport Q (ap f e) (g x z) = g x' (transport P e z).
  Proof. destruct e. reflexivity. Qed.

  Definition cm_comp_ty_subst (Γ Δ : C) (s : hom Δ Γ) (A : cwf_ty M Γ)
    : cm_ty G (cm_ty F (ty_subst (cwf_ty M) s A))
      = ty_subst (cwf_ty O) (fmor (cm_fun G) (fmor (cm_fun F) s)) (cm_ty G (cm_ty F A))
    := ap (cm_ty G) (cm_ty_subst F s A) @ cm_ty_subst G (fmor (cm_fun F) s) (cm_ty F A).

  (** Transporting [G (F a)] along the composite path is [G] of [F a] transported. *)
  Lemma cm_comp_tm_transport (Γ Δ : C) (s : hom Δ Γ) (A : cwf_ty M Γ)
    (a : cwf_tm M (Δ; ty_subst (cwf_ty M) s A))
    : transport (fun B => cwf_tm O (cm_fun G (cm_fun F Δ); B)) (cm_comp_ty_subst Γ Δ s A)
        (cm_tm G (cm_tm F a))
      = transport (fun B => cwf_tm O (cm_fun G (cm_fun F Δ); B))
          (cm_ty_subst G (fmor (cm_fun F) s) (cm_ty F A))
          (cm_tm G (transport (fun B => cwf_tm N (cm_fun F Δ; B)) (cm_ty_subst F s A)
                      (cm_tm F a))).
  Proof.
    unfold cm_comp_ty_subst.
    refine (transport_pp (fun B => cwf_tm O (cm_fun G (cm_fun F Δ); B)) _ _ _ @ _). apply ap.
    exact (transport_ap_fibre (cm_ty G) (fun B b => cm_tm G (A := B) b) _ _).
  Qed.

  (** [G] on the substitutions and terms of a comprehension's shape. *)
  Definition cm_ext_data {Γ' : D} {A' : cwf_ty N Γ'} {X : D} (x : cwf_ext_data N Γ' A' X)
    : cwf_ext_data O (cm_fun G Γ') (cm_ty G A') (cm_fun G X)
    := (fmor (cm_fun G) x.1;
        transport (fun B => cwf_tm O (cm_fun G X; B)) (cm_ty_subst G x.1 A') (cm_tm G x.2)).

  Lemma transport_cm_ext_data {Γ' : D} {A' : cwf_ty N Γ'} {X X' : D} (e : X = X')
    (x : cwf_ext_data N Γ' A' X)
    : transport (cwf_ext_data O (cm_fun G Γ') (cm_ty G A')) (ap (cm_fun G) e) (cm_ext_data x)
      = cm_ext_data (transport (cwf_ext_data N Γ' A') e x).
  Proof. destruct e. reflexivity. Qed.

  Definition cwfmor_compose : CwFMor M O.
  Proof.
    snapply (@Build_CwFMor _ _ _ M O (functor_compose (cm_fun F) (cm_fun G))
               (fun Γ A => cm_ty G (cm_ty F A)) cm_comp_ty_subst
               (fun Γ A a => cm_tm G (cm_tm F a))).
    - intros Γ Δ s A a. refine (cm_comp_tm_transport Γ Δ s A _ @ _).
      refine (ap _ (ap (cm_tm G) (cm_tm_subst F s A a)) @ _).
      exact (cm_tm_subst G (fmor (cm_fun F) s) (cm_ty F A) (cm_tm F a)).
    - exact (ap (cm_fun G) (cm_empty F) @ cm_empty G).
    - intros Γ A. exact (ap (cm_fun G) (cm_ext F Γ A) @ cm_ext G (cm_fun F Γ) (cm_ty F A)).
    - intros Γ A. cbn.
      refine (transport_pp (cwf_ext_data O _ (cm_ty G (cm_ty F A))) _ _ _ @ _).
      refine (_ @ cm_ext_pq G (cm_fun F Γ) (cm_ty F A)). apply ap.
      refine (_ @ transport_cm_ext_data (cm_ext F Γ A) _ @ ap cm_ext_data (cm_ext_pq F Γ A)).
      apply ap. snapply path_sigma; [reflexivity |].
      exact (cm_comp_tm_transport _ _ (cwf_p M Γ A) A (cwf_q M Γ A)).
  Defined. (* data: the composite's maps are computed with *)

  Example cwfmor_compose_ty (Γ : C) (A : cwf_ty M Γ)
    : cm_ty cwfmor_compose A = cm_ty G (cm_ty F A) := idpath.

End Compose.

(** * 4. Terms with their types *)

Section Total.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (F : CwFMor M N).

  (** [F] on a term with its type: [(A, a) ↦ (FA, Fa)]. *)
  Definition cm_total {Δ : C} (z : total_tm_ob M Δ) : total_tm_ob N (cm_fun F Δ)
    := (cm_ty F z.1; cm_tm F z.2).

  Example cm_total_ty {Δ : C} (z : total_tm_ob M Δ) : (cm_total z).1 = cm_ty F z.1 := idpath.

  Lemma cm_total_fmor {Δ Θ : C} (s : hom Θ Δ) (z : total_tm_ob M Δ)
    : cm_total (total_tm_fmor M s z) = total_tm_fmor N (fmor (cm_fun F) s) (cm_total z).
  Proof. exact (path_sigma' _ (cm_ty_subst F s z.1) (cm_tm_subst F s z.1 z.2)). Qed.

End Total.
