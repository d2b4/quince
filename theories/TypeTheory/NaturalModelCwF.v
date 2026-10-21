(** Natural models and categories with families, each from the other.
    A natural model [p : Tm -> Ty] with a terminal object gives the cwf
    whose terms of [A] in [Γ] are the terms in [Γ] typed [A], the fibre
    of [p_Γ] over [A]; a cwf gives the natural model whose presheaf of
    terms is the total one, pairs of a type and a term of it, typed by
    the first projection. Both keep the types and the comprehension;
    [NaturalModelRoundTrip] compares the terms.

    Original, following Awodey, "Natural models of homotopy type
    theory", arXiv 1406.3219v4, Proposition 2 (page 5) and the
    discussion of pages 3-4: a natural model is a cwf (Castellan,
    Clairambault and Dybjer, arXiv 1904.00827v2, Definition 1, in the
    form of [TypeTheory/CwF]). A substitution [(s, e)] in the category
    of elements of [Ty] acts on terms as [tm_subst s] followed by
    transport along [e] ([tm_fmor_transport]).

    Contents:
    1. Substitution along a morphism of elements
    2. From a natural model to a cwf
    3. From a cwf to a natural model

    Layer: TypeTheory.
    Dependencies: Categories Category, Functor, NaturalTransformation,
    Terminal, Elements; TypeTheory CwF, NaturalModel; Hierarchy
    Operations, Notations; HoTT Basics, Types, HFiber.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types HFiber.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Terminal Elements.
From Quince.TypeTheory Require Import CwF NaturalModel.

(** * 1. Substitution along a morphism of elements *)

Section ElementSubst.

  Context `{Funext} {C : PreCategory} (Ty : Functor (opposite C) hset_precategory)
    (Tm : Functor (elements Ty) hset_precategory).

  Lemma tm_fmor_transport {Γ Δ : C} (s : hom Δ Γ) {A : Ty Γ} {B : Ty Δ}
    (e : ty_subst Ty s A = B) (a : Tm (Γ; A))
    : @fmor _ _ Tm (Γ; A) (Δ; B) (s; e) a = transport (fun B' => Tm (Δ; B')) e (tm_subst Ty Tm s a).
  Proof. destruct e. reflexivity. Qed.

End ElementSubst.

(** * 2. From a natural model to a cwf *)

Section ToCwF.

  Context `{Funext} {C : PreCategory} (M : NaturalModel C).

  Local Notation Ty := (nm_ty M).
  Local Notation Tm := (nm_tm M).
  Local Notation p := (nm_typing M).

  (** The terms of [A] in [Γ]: terms in [Γ] typed [A]. *)
  Definition fib_tm_ob (a : elements Ty) : HSet := Build_HSet {t : Tm a.1 & p a.1 t = a.2}.

  Definition fib_tm_fmor {a b : elements Ty} (g : hom a b) (z : fib_tm_ob a) : fib_tm_ob b
    := (ty_subst Tm g.1 z.1; ap10 (nt_natural p g.1) z.1 @ ap (ty_subst Ty g.1) z.2 @ g.2).

  Definition fib_tm : Functor (elements Ty) hset_precategory.
  Proof.
    srefine (Build_Functor (elements Ty) hset_precategory fib_tm_ob (@fib_tm_fmor) _ _).
    - intro a. apply path_forall. intro z. apply path_sigma_hprop. exact (ty_subst_id Tm z.1).
    - intros a b c g k. apply path_forall. intro z. apply path_sigma_hprop.
      exact (ty_subst_comp Tm k.1 g.1 z.1).
  Defined. (* data: terms are substituted in the presheaf of terms *)

  Example fib_tm_subst {Γ Δ : C} (s : hom Δ Γ) {A : Ty Γ} (z : fib_tm (Γ; A))
    : (tm_subst Ty fib_tm s z).1 = ty_subst Tm s z.1 := idpath.

  Lemma fib_transport_pr1 {Δ : C} {B B' : Ty Δ} (e : B = B') (z : fib_tm (Δ; B))
    : (transport (fun B'' => fib_tm (Δ; B'')) e z).1 = z.1.
  Proof. destruct e. reflexivity. Qed.

  Definition nm_cwf_q (Γ : C) (A : Ty Γ) : fib_tm (nm_ext M Γ A; ty_subst Ty (nm_p M Γ A) A)
    := (nm_q M Γ A; nm_q_type M Γ A).

  Lemma nm_cwf_ext_map (Γ : C) (A : Ty Γ) (Δ : C) (u : hom Δ (nm_ext M Γ A))
    : cwf_ext_map Ty fib_tm (nm_p M Γ A) (nm_cwf_q Γ A) Δ u = nm_ext_map M u.
  Proof.
    apply (path_repn_fiber p (cwf_ext_map Ty fib_tm _ (nm_cwf_q Γ A) Δ u)); cbn.
    - reflexivity.
    - exact (fib_transport_pr1 _ _).
  Qed.

  Lemma isequiv_nm_cwf_ext_map (Γ : C) (A : Ty Γ) (Δ : C)
    : IsEquiv (cwf_ext_map Ty fib_tm (nm_p M Γ A) (nm_cwf_q Γ A) Δ).
  Proof.
    exact (isequiv_homotopic _ (H := repn_equiv (nm_repn M) Γ A Δ) (fun u => (nm_cwf_ext_map Γ A Δ u)^)).
  Qed.

  (** The cwf of a natural model, given an empty context. *)
  Definition nm_cwf (one : C) (hone : IsTerminal one) : CwF C
    := Build_CwF _ C Ty fib_tm one hone (nm_ext M) (nm_p M) nm_cwf_q isequiv_nm_cwf_ext_map.

  Example nm_cwf_ty (one : C) (hone : IsTerminal one) : cwf_ty (nm_cwf one hone) = Ty := idpath.

  Example nm_cwf_ext (one : C) (hone : IsTerminal one) (Γ : C) (A : Ty Γ)
    : cwf_ext (nm_cwf one hone) Γ A = nm_ext M Γ A := idpath.

End ToCwF.

(** * 3. From a cwf to a natural model *)

Section ToNaturalModel.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  (** Terms in [Γ]: pairs of a type in [Γ] and a term of it. *)
  Definition total_tm_ob (Γ : C) : HSet := Build_HSet {A : Ty Γ & Tm (Γ; A)}.

  Definition total_tm_fmor {Γ Δ : C} (s : hom Δ Γ) (z : total_tm_ob Γ) : total_tm_ob Δ
    := (ty_subst Ty s z.1; tm_subst Ty Tm s z.2).

  Lemma total_tm_fmor_id (Γ : C) (z : total_tm_ob Γ) : total_tm_fmor (cat_id Γ) z = z.
  Proof.
    srapply path_sigma'.
    - exact (ap10 (fmor_id Ty Γ) z.1).
    - exact ((tm_fmor_transport Ty Tm (cat_id Γ) _ z.2)^ @ ap10 (fmor_id Tm (Γ; z.1)) z.2).
  Qed.

  Lemma total_tm_fmor_comp {Γ Δ Θ : C} (s : hom Δ Γ) (u : hom Θ Δ) (z : total_tm_ob Γ)
    : total_tm_fmor (cat_comp u s) z = total_tm_fmor u (total_tm_fmor s z).
  Proof.
    srapply path_sigma'.
    - exact (ty_subst_comp Ty u s z.1).
    - refine ((tm_fmor_transport Ty Tm _ _ z.2)^ @ _).
      refine (_ @ ap10 (@fmor_comp _ _ Tm (Γ; z.1) (Δ; ty_subst Ty s z.1)
                          (Θ; ty_subst Ty u (ty_subst Ty s z.1)) (s; idpath) (u; idpath)) z.2).
      apply (ap (fun g => @fmor _ _ Tm (Γ; z.1) _ g z.2)). apply path_elem_mor. reflexivity.
  Qed.

  Definition total_tm : Functor (opposite C) hset_precategory.
  Proof.
    srefine (Build_Functor (opposite C) hset_precategory total_tm_ob (@total_tm_fmor) _ _).
    - intro Γ. apply path_forall. exact (total_tm_fmor_id Γ).
    - intros Γ Δ Θ s u. apply path_forall. exact (total_tm_fmor_comp s u).
  Defined. (* data: terms are substituted with their types *)

  (** The typing of a term is its type. *)
  Definition total_typing : NatTrans total_tm Ty.
  Proof.
    snapply (Build_NatTrans _ _ total_tm Ty (fun Γ (z : total_tm_ob Γ) => z.1)).
    intros Γ Δ s. reflexivity.
  Defined. (* data: the first projection *)

  Definition cwf_total_el (Γ : C) (A : Ty Γ) : total_tm (cwf_ext M Γ A)
    := (ty_subst Ty (cwf_p M Γ A) A; cwf_q M Γ A).

  (** The fibre of [pr1] over [A[s]] is the terms of [A[s]]. *)
  Definition total_fiber_equiv {Γ Δ : C} (A : Ty Γ)
    : {s : hom Δ Γ & Tm (Δ; ty_subst Ty s A)} <~> repn_fiber total_typing A Δ
    := equiv_functor_sigma_id (fun s => hfiber_fibration (ty_subst Ty s A) (fun B => Tm (Δ; B))).

  Lemma cwf_total_ext_map (Γ : C) (A : Ty Γ) (Δ : C) (u : hom Δ (cwf_ext M Γ A))
    : total_fiber_equiv A (cwf_ext_mor M u)
      = repn_map total_typing (cwf_p M Γ A) (cwf_total_el Γ A) idpath Δ u.
  Proof.
    apply path_repn_fiber; cbn.
    - reflexivity.
    - exact (path_sigma' _ (ty_subst_comp Ty u (cwf_p M Γ A) A)^ idpath)^.
  Qed.

  Lemma isequiv_cwf_total_ext_map (Γ : C) (A : Ty Γ) (Δ : C)
    : IsEquiv (repn_map total_typing (cwf_p M Γ A) (cwf_total_el Γ A) idpath Δ).
  Proof.
    refine (isequiv_homotopic (total_fiber_equiv A o cwf_ext_mor M) (cwf_total_ext_map Γ A Δ)).
    pose proof (cwf_ext_equiv M Γ A Δ). unfold cwf_ext_mor. exact _.
  Qed.

  Definition cwf_representability : Representability total_typing
    := @Build_Representability _ C total_tm Ty total_typing (cwf_ext M) (cwf_p M) cwf_total_el
         (fun Γ A => idpath) isequiv_cwf_total_ext_map.

  (** The natural model of a cwf. *)
  Definition cwf_nm : NaturalModel C := Build_NaturalModel _ C Ty total_tm total_typing cwf_representability.

  Example cwf_nm_typing (Γ : C) (A : Ty Γ) (a : Tm (Γ; A)) : nm_typing cwf_nm Γ (A; a) = A := idpath.

  Example cwf_nm_subst {Γ Δ : C} (s : hom Δ Γ) (A : Ty Γ) (a : Tm (Γ; A))
    : ty_subst (nm_tm cwf_nm) s (A; a) = (ty_subst Ty s A; tm_subst Ty Tm s a) := idpath.

  Example cwf_nm_q (Γ : C) (A : Ty Γ)
    : nm_q cwf_nm Γ A = (ty_subst Ty (cwf_p M Γ A) A; cwf_q M Γ A) := idpath.

End ToNaturalModel.
