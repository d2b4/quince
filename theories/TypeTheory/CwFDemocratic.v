(** Democratic categories with families. A context [Γ] is represented
    by a closed type [Γ̄] when [Γ ≅ 1.Γ̄]; a cwf is democratic when
    every context is represented. A substitution [f] that has a section
    and cancels on the right is an isomorphism; so comprehension along
    an isomorphism [f : Δ ≅ Γ] is one, [Δ.A[f] ≅ Γ.A] by [f⁺], and a
    context isomorphic to a represented one is represented. A democratic
    cwf has an [N₁]-structure, [N₁] in [Γ] the representing type of the
    empty context substituted along [⟨⟩ : Γ -> 1]: its terms are the
    substitutions [Γ -> 1.N₁ ≅ 1], of which there is one. Conversely,
    given an [N₁]-structure, the empty context is represented by [N₁],
    [1 ≅ 1.N₁] by [⟨id, tt⟩] and [p].

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 3 (page 9), and the remark after
    Definition 25 (page 36) that a democratic cwf has an
    [N₁]-structure, with [N₁] the representing type of [1]. Democracy
    is here a structure, a choice of the representing type and the
    isomorphism for each context; the remark's [N₁] is substituted
    along [⟨⟩] to give a type in every context.

    Contents:
    1. Isomorphisms by a section and right cancellation
    2. Represented contexts and democracy
    3. Comprehension along an isomorphism
    4. The [N₁]-structure of a democratic cwf
    5. The empty context represented by [N₁]

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFUnit.

(** * 1. Isomorphisms by a section and right cancellation *)

(** [g] is an isomorphism when [h · g = id] and [g] cancels on the right. *)
Definition iso_of_section {C : PreCategory} {a b : C} (g : hom a b) (h : hom b a)
  (sec : cat_comp h g = cat_id b)
  (canc : forall (x y : hom a a), cat_comp x g = cat_comp y g -> x = y)
  : Iso a b.
Proof.
  refine (Build_Iso C a b g (Build_IsIso C a b g h _ sec)).
  apply canc. exact (assoc' _ _ _ @ ap (cat_comp g) sec @ id_right g @ (id_left g)^).
Defined. (* data: its morphism is [g] *)

Example iso_of_section_mor {C : PreCategory} {a b : C} (g : hom a b) (h : hom b a) sec canc
  : iso_mor (iso_of_section g h sec canc) = g := idpath.

(** Postcomposition with an isomorphism is an equivalence of hom-sets. *)
Definition iso_postcomp_equiv {C : PreCategory} {a b : C} (i : Iso a b) (z : C)
  : hom z a <~> hom z b.
Proof.
  srapply (equiv_adjointify (fun x => cat_comp x (iso_mor i))
             (fun y => cat_comp y (iso_inv (iso_is_iso i)))).
  - intro y. exact (assoc' _ _ _ @ ap (cat_comp y) (iso_retr (iso_is_iso i)) @ id_right y).
  - intro x. exact (assoc' _ _ _ @ ap (cat_comp x) (iso_sect (iso_is_iso i)) @ id_right x).
Defined. (* data: composition with [i] *)

Example iso_postcomp_equiv_id {C : PreCategory} {a b : C} (i : Iso a b)
  : iso_postcomp_equiv i a (cat_id a) = cat_comp (cat_id a) (iso_mor i) := idpath.

Section Democratic.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation one := (cwf_empty M).

  (** * 2. Represented contexts and democracy *)

  (** A closed type [Γ̄] with [Γ ≅ 1.Γ̄]. *)
  Definition CtxRep (Γ : C) : Type := {A : Ty one & Iso Γ (cwf_ext M one A)}.

  (** Definition 3: every context represented. *)
  Definition Democratic : Type := forall Γ : C, CtxRep Γ.

  (** A comprehension of the empty context represents itself. *)
  Definition ctx_rep_ext_one (A : Ty one) : CtxRep (cwf_ext M one A) := (A; iso_id _).

  Example ctx_rep_ext_one_ty (A : Ty one) : (ctx_rep_ext_one A).1 = A := idpath.

  (** A context isomorphic to a represented one is represented. *)
  Definition ctx_rep_iso {Γ Δ : C} (i : Iso Δ Γ) (r : CtxRep Γ) : CtxRep Δ
    := (r.1; iso_comp i r.2).

  Example ctx_rep_iso_ty {Γ Δ : C} (i : Iso Δ Γ) (r : CtxRep Γ) : (ctx_rep_iso i r).1 = r.1
    := idpath.

  (** * 3. Comprehension along an isomorphism *)

  Lemma cwf_ext_tm_id {Γ : C} (A : Ty Γ)
    : cwf_ext_tm M (cat_id (cwf_ext M Γ A)) = cwf_total_el M Γ A.
  Proof. exact (cwf_ext_tm_subst M _ @ total_tm_fmor_id M _ _). Qed.

  (** [s⁺] cancels on the right when [s] does. *)
  Lemma cwf_weaken_cancel {Γ Δ : C} (s : hom Δ Γ) (A : Ty Γ)
    (cs : forall (Z : C) (x y : hom Z Δ), cat_comp x s = cat_comp y s -> x = y)
    (Z : C) (x y : hom Z (cwf_ext M Δ (ty_subst Ty s A)))
    (e : cat_comp x (cwf_weaken M s A) = cat_comp y (cwf_weaken M s A))
    : x = y.
  Proof.
    apply path_cwf_ext.
    - apply cs. refine (assoc' _ _ _ @ _ @ assoc _ _ _).
      refine ((ap (cat_comp x) (cwf_p_weaken M s A))^ @ _ @ ap (cat_comp y) (cwf_p_weaken M s A)).
      exact (assoc _ _ _ @ ap (fun k => cat_comp k (cwf_p M Γ A)) e @ assoc' _ _ _).
    - refine (cwf_ext_tm_subst M x @ _ @ (cwf_ext_tm_subst M y)^).
      refine ((ap (total_tm_fmor M x) (cwf_ext_tm_weaken M s A))^ @ _
                @ ap (total_tm_fmor M y) (cwf_ext_tm_weaken M s A)).
      exact ((cwf_ext_tm_comp M x _)^ @ ap (cwf_ext_tm M) e @ cwf_ext_tm_comp M y _).
  Qed.

  (** An isomorphism cancels on the right. *)
  Lemma iso_cancel {Γ Δ : C} (f : Iso Δ Γ) (Z : C) (x y : hom Z Δ)
    (e : cat_comp x (iso_mor f) = cat_comp y (iso_mor f)) : x = y.
  Proof. exact (@equiv_inj _ _ _ (equiv_isequiv (iso_postcomp_equiv f Z)) x y e). Qed.

  (** [A[p] = A[f][p · f⁻¹]], for [f : Δ ≅ Γ]. *)
  Definition ext_iso_ty {Γ Δ : C} (f : Iso Δ Γ) (A : Ty Γ)
    : ty_subst Ty (cwf_p M Γ A) A
      = ty_subst Ty (cat_comp (cwf_p M Γ A) (iso_inv (iso_is_iso f))) (ty_subst Ty (iso_mor f) A)
    := ap (fun k => ty_subst Ty k A)
         ((assoc' _ _ _ @ ap (cat_comp _) (iso_retr (iso_is_iso f)) @ id_right _)^)
       @ ty_subst_comp Ty _ _ A.

  (** The inverse of [f⁺]: [⟨p · f⁻¹, q⟩ : Γ.A -> Δ.A[f]]. *)
  Definition ext_iso_inv {Γ Δ : C} (f : Iso Δ Γ) (A : Ty Γ)
    : hom (cwf_ext M Γ A) (cwf_ext M Δ (ty_subst Ty (iso_mor f) A))
    := cwf_pair M (cat_comp (cwf_p M Γ A) (iso_inv (iso_is_iso f)))
         (transport (fun B => Tm (cwf_ext M Γ A; B)) (ext_iso_ty f A) (cwf_q M Γ A)).

  Lemma ext_iso_section {Γ Δ : C} (f : Iso Δ Γ) (A : Ty Γ)
    : cat_comp (ext_iso_inv f A) (cwf_weaken M (iso_mor f) A) = cat_id (cwf_ext M Γ A).
  Proof.
    apply path_cwf_ext.
    - refine (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_weaken M _ A) @ assoc _ _ _ @ _).
      refine (ap (fun k => cat_comp k _) (cwf_p_pair M _ _) @ _).
      exact (assoc' _ _ _ @ ap (cat_comp _) (iso_retr (iso_is_iso f)) @ id_right _
               @ (id_left _)^).
    - refine (cwf_ext_tm_comp M _ _ @ ap (total_tm_fmor M _) (cwf_ext_tm_weaken M _ A) @ _).
      refine ((cwf_ext_tm_subst M _)^ @ cwf_ext_tm_pair M _ _ @ _ @ (cwf_ext_tm_id A)^).
      exact (path_sigma' _ (ext_iso_ty f A) idpath)^.
  Qed.

  (** [Δ.A[f] ≅ Γ.A] by [f⁺], for [f : Δ ≅ Γ]. *)
  Definition cwf_ext_iso {Γ Δ : C} (f : Iso Δ Γ) (A : Ty Γ)
    : Iso (cwf_ext M Δ (ty_subst Ty (iso_mor f) A)) (cwf_ext M Γ A)
    := iso_of_section (cwf_weaken M (iso_mor f) A) (ext_iso_inv f A) (ext_iso_section f A)
         (cwf_weaken_cancel (iso_mor f) A (iso_cancel f) _).

  Example cwf_ext_iso_mor {Γ Δ : C} (f : Iso Δ Γ) (A : Ty Γ)
    : iso_mor (cwf_ext_iso f A) = cwf_weaken M (iso_mor f) A := idpath.

  (** * 4. The [N₁]-structure of a democratic cwf *)

  Context (D : Democratic).

  (** [N₁] in [Γ]: the representing type of [1], along [⟨⟩ : Γ -> 1]. *)
  Definition dem_unit_ty (Γ : C) : Ty Γ := ty_subst Ty (cwf_bang M Γ) (D one).1.

  Example dem_unit_ty_one : dem_unit_ty one = ty_subst Ty (cwf_bang M one) (D one).1 := idpath.

  Lemma dem_unit_ty_subst (Γ Δ : C) (s : hom Δ Γ)
    : ty_subst Ty s (dem_unit_ty Γ) = dem_unit_ty Δ.
  Proof.
    refine ((ty_subst_comp Ty s _ _)^ @ _).
    exact (ap (fun k => ty_subst Ty k (D one).1) (cwf_bang_unique M _)).
  Qed.

  (** Its terms in [Γ] are the substitutions [Γ -> 1.1̄ ≅ 1]. *)
  Lemma dem_unit_tm_contr (Γ : C) : Contr (Tm (Γ; dem_unit_ty Γ)).
  Proof.
    pose (E := @equiv_contr_sigma _ (fun s : hom Γ one => Tm (Γ; ty_subst Ty s (D one).1))
                (cwf_empty_terminal M Γ)).
    refine (contr_equiv' _ (E oE Build_Equiv _ _ _ (cwf_ext_equiv M one (D one).1 Γ))).
    refine (contr_equiv' _ (iso_postcomp_equiv (D one).2 Γ)).
    exact (cwf_empty_terminal M Γ).
  Qed.

  (** The remark after Definition 25: a democratic cwf has an [N₁]-structure. *)
  Definition dem_unit_str : UnitStr M
    := {| unit_ty := dem_unit_ty ; unit_ty_subst := dem_unit_ty_subst ;
          unit_tm_contr := dem_unit_tm_contr |}.

  Example dem_unit_str_ty (Γ : C) : unit_ty dem_unit_str Γ = dem_unit_ty Γ := idpath.

End Democratic.

Section UnitRep.

  Context `{Funext} {C : PreCategory} (M : CwF C) (N : UnitStr M).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation one := (cwf_empty M).

  (** * 5. The empty context represented by [N₁] *)

  (** Two terms of [N₁] with their types are equal. *)
  Lemma unit_total_unique {Γ : C} (z w : total_tm_ob M Γ) (ez : z.1 = unit_ty N Γ)
    (ew : w.1 = unit_ty N Γ) : z = w.
  Proof.
    destruct z as [B b], w as [B' b']; cbn in ez, ew.
    refine (path_sigma' _ ez idpath @ _ @ (path_sigma' _ ew idpath)^).
    apply ap. exact (@path_contr _ (unit_tm_contr N Γ) _ _).
  Qed.

  Lemma unit_rep_retr
    : cat_comp (cwf_p M one (unit_ty N one)) (cwf_inst M (unit_tt N one))
      = cat_id (cwf_ext M one (unit_ty N one)).
  Proof.
    apply path_cwf_ext.
    - exact (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_inst M _) @ id_right _ @ (id_left _)^).
    - apply unit_total_unique; exact (unit_ty_subst N _).
  Qed.

  (** [1 ≅ 1.N₁] by [⟨id, tt⟩], with inverse [p]. *)
  Definition unit_rep_iso : Iso one (cwf_ext M one (unit_ty N one))
    := Build_Iso C _ _ (cwf_inst M (unit_tt N one))
         (Build_IsIso C _ _ _ (cwf_p M one (unit_ty N one)) (cwf_p_inst M _) unit_rep_retr).

  Definition unit_ctx_rep : CtxRep M one := (unit_ty N one; unit_rep_iso).

  Example unit_ctx_rep_ty : unit_ctx_rep.1 = unit_ty N one := idpath.

End UnitRep.
