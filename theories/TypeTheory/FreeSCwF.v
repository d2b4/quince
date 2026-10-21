(** The free simply typed category with families over a set [B] of base
    types. Contexts are lists of base types, the comprehension of [Γ]
    by [A] being [A :: Γ]. The terms of [A] in [Γ] are its variables of
    type [A]: none in the empty context, and in [A' :: Γ] a variable of
    [Γ] or the last one, when [A' = A]. A substitution from [Δ] to [Γ]
    is a tuple of variables of [Δ], one of each type of [Γ], so a
    substitution into [A :: Γ] is by definition a pair of a substitution
    into [Γ] and a variable of type [A]. Substitution in a variable is
    projection; identities and composites are tabulated from
    projections. The types are [B] in every context, so the category
    with families is simply typed.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, the second construction in the proof of Proposition 4
    (page 18): [C₀ = List(Ty)], [C(Γ, [A₁, ..., Aₙ]) = Tm(Γ, A₁) × ⋯ ×
    Tm(Γ, Aₙ)], [Tm(Γ, A)] the variables of [Γ] of type [A], and
    [var(i)[(a₁, ..., aₙ)] = aᵢ]; lists here grow at the head.

    Contents:
    1. Variables and substitutions
    2. The precategory of contexts
    3. The category with families

    Layer: TypeTheory.
    Dependencies: CwF, SimplyTyped; Categories Category, Functor,
    Terminal, Elements, Presheaf; HoTT Basics, Types, Spaces.List.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Terminal Elements Presheaf.
From Quince.TypeTheory Require Import CwF SimplyTyped.

Section Free.

  Context `{Funext} (B : HSet).

  (** * 1. Variables and substitutions *)

  (** The variables of type [A] in [Γ]. *)
  Fixpoint fvar (Γ : list B) (A : B) : Type
    := match Γ with
       | nil => Empty
       | cons A' Γ => fvar Γ A + (A' = A)
       end.

  Global Instance ishset_fvar (Γ : list B) (A : B) : IsHSet (fvar Γ A).
  Proof. induction Γ as [|A' Γ IH]; cbn; exact _. Qed.

  (** The substitutions from [Δ] to [Γ]: a variable of [Δ] of each type of [Γ]. *)
  Fixpoint fsub (Δ Γ : list B) : Type
    := match Γ with
       | nil => Unit
       | cons A Γ => fsub Δ Γ * fvar Δ A
       end.

  Global Instance ishset_fsub (Δ Γ : list B) : IsHSet (fsub Δ Γ).
  Proof. induction Γ as [|A Γ IH]; cbn; exact _. Qed.

  (** [var(i)[(a₁, ..., aₙ)] = aᵢ]. *)
  Fixpoint fproj {Δ Γ : list B} : fsub Δ Γ -> forall A, fvar Γ A -> fvar Δ A
    := match Γ return fsub Δ Γ -> forall A, fvar Γ A -> fvar Δ A with
       | nil => fun _ _ v => Empty_rec v
       | cons A' Γ => fun σ A v =>
           match v with
           | inl v => fproj (fst σ) A v
           | inr e => transport (fvar Δ) e (snd σ)
           end
       end.

  (** The tuple of the images of the variables of [Γ]. *)
  Fixpoint ftab {Δ Γ : list B} : (forall A, fvar Γ A -> fvar Δ A) -> fsub Δ Γ
    := match Γ return (forall A, fvar Γ A -> fvar Δ A) -> fsub Δ Γ with
       | nil => fun _ => tt
       | cons A' Γ => fun f => (ftab (fun A v => f A (inl v)), f A' (inr idpath))
       end.

  Lemma fproj_ftab {Δ Γ : list B} (f : forall A, fvar Γ A -> fvar Δ A) (A : B) (v : fvar Γ A)
    : fproj (ftab f) A v = f A v.
  Proof.
    induction Γ as [|A' Γ IH].
    - destruct v.
    - destruct v as [v | e].
      + exact (IH (fun A v => f A (inl v)) v).
      + destruct e. reflexivity.
  Qed.

  Lemma ftab_fproj {Δ Γ : list B} (σ : fsub Δ Γ) : ftab (fproj σ) = σ.
  Proof.
    induction Γ as [|A Γ IH].
    - destruct σ. reflexivity.
    - destruct σ as [σ x]. exact (path_prod' (IH σ) idpath).
  Qed.

  Lemma ftab_ext {Δ Γ : list B} (f g : forall A, fvar Γ A -> fvar Δ A)
    (h : forall A v, f A v = g A v)
    : ftab f = ftab g.
  Proof.
    induction Γ as [|A Γ IH].
    - reflexivity.
    - exact (path_prod' (IH _ _ (fun A v => h A (inl v))) (h A (inr idpath))).
  Qed.

  (** * 2. The precategory of contexts *)

  #[local] Instance hom_fctx : Hom (list B) := fun Δ Γ => fsub Δ Γ.
  #[local] Instance catid_fctx : CatId (list B) := fun Γ => ftab (fun A v => v).
  #[local] Instance catcomp_fctx : CatComp (list B)
    := fun Θ Δ Γ u s => ftab (fun A v => fproj u A (fproj s A v)).

  #[local] Instance isprecategory_fctx : IsPreCategory (list B).
  Proof.
    snapply Build_IsPreCategory.
    - intros Δ Γ. exact (ishset_fsub Δ Γ).
    - intros Δ Γ s. refine (_ @ ftab_fproj s). apply ftab_ext. intros A v.
      exact (fproj_ftab _ A _).
    - intros Δ Γ s. refine (_ @ ftab_fproj s). apply ftab_ext. intros A v.
      exact (ap (fproj s A) (fproj_ftab _ A v)).
    - intros Ξ Θ Δ Γ u s t. apply ftab_ext. intros A v. cbn.
      rewrite !fproj_ftab. reflexivity.
  Qed.

  Definition fctx_precategory : PreCategory := Build_PreCategory (list B) _ _ _ _.

  Example fctx_comp {Θ Δ Γ : fctx_precategory} (u : hom Θ Δ) (s : hom Δ Γ) (A : B) (v : fvar Γ A)
    : fproj (cat_comp u s) A v = fproj u A (fproj s A v)
    := fproj_ftab _ A v.

  (** * 3. The category with families *)

  Local Notation Ty := (constant_presheaf fctx_precategory B).

  Definition ftm_fmor {a b : elements Ty} (f : hom a b) : fvar a.1 a.2 -> fvar b.1 b.2
    := fun v => transport (fvar b.1) f.2 (fproj f.1 a.2 v).

  Definition ftm : Functor (elements Ty) hset_precategory.
  Proof.
    srefine (Build_Functor (elements Ty) hset_precategory
               (fun a => Build_HSet (fvar a.1 a.2)) (@ftm_fmor) _ _).
    - intros [Γ A]. apply path_forall. intro v. exact (fproj_ftab _ A v).
    - intros [Γ A] [Δ A'] [Θ A''] [s e] [u e']. cbn in s, u, e, e'.
      destruct e, e'. apply path_forall. intro v. exact (fproj_ftab _ A v).
  Defined. (* data: substitution in a variable is projection *)

  Example ftm_subst {Γ Δ : fctx_precategory} (s : hom Δ Γ) (A : B) (v : fvar Γ A)
    : tm_subst Ty ftm s (A := A) v = fproj s A v := idpath.

  Lemma isterminal_fctx_nil : IsTerminal (C := fctx_precategory) nil.
  Proof. intro Δ. exact contr_unit. Qed.

  (** [p : A :: Γ -> Γ], the tuple of the variables of [Γ] weakened. *)
  Definition fp (Γ : list B) (A : B) : fsub (cons A Γ) Γ
    := ftab (fun A' (v : fvar Γ A') => inl v : fvar (cons A Γ) A').

  Lemma fsub_pair_p {Δ Γ : list B} {A : B} (σ : fsub Δ Γ) (x : fvar Δ A)
    : cat_comp (A := fctx_precategory) ((σ, x) : fsub Δ (cons A Γ)) (fp Γ A) = σ.
  Proof.
    refine (_ @ ftab_fproj σ). apply ftab_ext. intros A' v.
    exact (ap (fproj (Γ := cons A Γ) (σ, x) A') (fproj_ftab _ A' v)).
  Qed.

  Lemma isequiv_free_ext_map (Γ : fctx_precategory) (A : B) (Δ : fctx_precategory)
    : IsEquiv (cwf_ext_map Ty ftm (E := cons A Γ) (A := A) (fp Γ A) (inr idpath) Δ).
  Proof.
    snapply (isequiv_adjointify _ (fun sa => (sa.1, sa.2) : fsub Δ (cons A Γ))).
    - intros [s a]. snapply path_sigma; cbn.
      + exact (fsub_pair_p s a).
      + exact (transport_const _ _).
    - intros [σ x]. exact (path_prod' (fsub_pair_p σ x) idpath).
  Qed.

  Definition free_scwf : CwF fctx_precategory
    := Build_CwF _ fctx_precategory Ty ftm nil isterminal_fctx_nil (fun Γ A => cons A Γ) fp
         (fun Γ A => inr idpath) isequiv_free_ext_map.

  Example free_scwf_pair {Γ Δ : fctx_precategory} (A : B) (σ : hom Δ Γ) (x : fvar Δ A)
    : cwf_ext_mor free_scwf (A := A) ((σ, x) : fsub Δ (cons A Γ)) = (cat_comp _ (fp Γ A); x)
    := idpath.

  (** Its types are [B] in every context. *)
  Example free_closed_ty (Γ : fctx_precategory) (A : B) : closed_ty free_scwf Γ A = A := idpath.

  Lemma issimplytyped_free : IsSimplyTyped free_scwf.
  Proof. intro Γ. exact (isequiv_idmap B). Qed.

End Free.

Arguments fvar {B} Γ A.
Arguments fsub {B} Δ Γ.
Arguments fproj {B Δ Γ} σ A v.
Arguments ftab {B Δ Γ} f.
Arguments fp {B} Γ A.

(** Over [Bool], the variables of [true] in [[true, false, true]]. *)
Example free_fvar_count
  : fvar (B := Build_HSet Bool) (cons true (cons false (cons true nil))) true
    = ((Empty + (true = true)) + (false = true)) + (true = true)
  := idpath.
