(** The laws of a ⇒-structure that involve weakening by a closed type.
    The weakening [s⁺] of [s : Δ -> Γ] by a closed type [A] has
    [s⁺ · p = p · s] and [q[s⁺] = q]; instantiation commutes with
    substitution, [s · ⟨id, a⟩ = ⟨id, a[s]⟩ · s⁺], and
    [⟨id, q⟩ · p⁺ = id]. Hence application is stable under substitution,
    [ap(c, a)[s] = ap(c[s], a[s])], the inverse of abstraction is
    [λ⁻¹(c) = ap(c[p], q)], and η holds: [λ(ap(c[p], q)) = c]. Last,
    terms of closed types carried along paths of contexts and of closed
    types commute with application.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 22 (pages 26-27): the equations
    [ap(c, a)[γ] = ap(c[γ], a[γ])] and [λ(ap(c[p], q)) = c], derived
    from the structure of [CwFArrow] as Remark 8 says they can be; the
    statements on weakening are those of [CwFWeaken] at closed types.

    Contents:
    1. Closed weakening and instantiation
    2. Application stable under substitution
    3. The inverse of abstraction and η
    4. Terms of closed types along paths

    Layer: TypeTheory.
    Dependencies: CwF, SimplyTyped, CwFWeaken, CwFTransport,
    NaturalModelCwF, CwFArrow; Categories Category, Functor, Elements;
    Hierarchy Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF SimplyTyped NaturalModelCwF CwFWeaken CwFTransport
  CwFArrow.

Section Laws.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TT := (total_tm_ob M).
  Local Notation sub := (total_tm_fmor M).
  Local Notation Ty1 := (Ty (cwf_empty M)).
  Local Notation cty := (closed_ty M).

  (** * 1. Closed weakening and instantiation *)

  (** A term of a closed type, with its type. *)
  Definition ctot {Γ : C} {A : Ty1} (a : Tm (Γ; cty Γ A)) : TT Γ := (cty Γ A; a).

  Example ctot_pr1 {Γ : C} {A : Ty1} (a : Tm (Γ; cty Γ A)) : (ctot a).1 = cty Γ A := idpath.

  Lemma ctot_subst {Γ Δ : C} (s : hom Δ Γ) {A : Ty1} (a : Tm (Γ; cty Γ A))
    : ctot (closed_tm_subst M s a) = sub s (ctot a).
  Proof. exact (total_transport_fwd M _ _). Qed.

  Lemma ctot_inj {Γ : C} {A : Ty1} (a b : Tm (Γ; cty Γ A)) (e : ctot a = ctot b) : a = b.
  Proof. exact (total_path_transport M idpath a b e). Qed.

  (** [q] at the closed type [A], a term of [A] in [Γ.A]. *)
  Definition cq (Γ : C) (A : Ty1) : Tm (cext M Γ A; cty (cext M Γ A) A)
    := transport (fun T => Tm (_; T)) (closed_ty_subst M (cwf_p M Γ (cty Γ A)) A)
         (cwf_q M Γ (cty Γ A)).

  Lemma ctot_cq (Γ : C) (A : Ty1) : ctot (cq Γ A) = cwf_total_el M Γ (cty Γ A).
  Proof. exact (total_transport_fwd M _ _). Qed.

  Lemma cweaken_p {Γ Δ : C} (s : hom Δ Γ) (A : Ty1)
    : cat_comp (cweaken M s A) (cwf_p M Γ (cty Γ A)) = cat_comp (cwf_p M Δ (cty Δ A)) s.
  Proof.
    unfold cweaken, cext. destruct (closed_ty_subst M s A). exact (cwf_p_weaken M s _).
  Qed.

  Lemma cweaken_q {Γ Δ : C} (s : hom Δ Γ) (A : Ty1)
    : sub (cweaken M s A) (ctot (cq Γ A)) = ctot (cq Δ A).
  Proof.
    refine (ap (sub _) (ctot_cq Γ A) @ _ @ (ctot_cq Δ A)^).
    unfold cweaken, cext. destruct (closed_ty_subst M s A).
    exact ((cwf_ext_tm_subst M _)^ @ cwf_ext_tm_weaken M s _).
  Qed.

  Lemma transport_cinst {Δ Z : C} {X Y : Ty Δ} (e : X = Y) (x : Tm (Δ; X))
    (w : hom (cwf_ext M Δ X) Z)
    : cat_comp (cwf_inst M (transport (fun T => Tm (Δ; T)) e x))
        (transport (fun T => hom (cwf_ext M Δ T) Z) e w)
      = cat_comp (cwf_inst M x) w.
  Proof. destruct e. reflexivity. Qed.

  (** [s · ⟨id, a⟩ = ⟨id, a[s]⟩ · s⁺]. *)
  Theorem cinst_subst {Γ Δ : C} (s : hom Δ Γ) {A : Ty1} (a : Tm (Γ; cty Γ A))
    : cat_comp s (cinst M a) = cat_comp (cinst M (closed_tm_subst M s a)) (cweaken M s A).
  Proof. exact (cwf_inst_subst M s a @ (transport_cinst (closed_ty_subst M s A) _ _)^). Qed.

  (** [⟨id, q⟩ · p⁺ = id]. *)
  Theorem cinst_cq_cweaken (Γ : C) (A : Ty1)
    : cat_comp (cinst M (cq Γ A)) (cweaken M (cwf_p M Γ (cty Γ A)) A) = cat_id (cext M Γ A).
  Proof. exact (transport_cinst _ _ _ @ cwf_inst_q_weaken M _). Qed.

  Context (P : ArrowStr M).

  (** * 2. Application stable under substitution *)

  Theorem arr_app_subst {Γ Δ : C} (s : hom Δ Γ) {A A' : Ty1}
    (c : Tm (Γ; cty Γ (arr_ty P A A'))) (a : Tm (Γ; cty Γ A))
    : closed_tm_subst M s (arr_app P c a)
      = arr_app P (closed_tm_subst M s c) (closed_tm_subst M s a).
  Proof.
    apply ctot_inj. unfold arr_app.
    refine (ctot_subst _ _ @ ap (sub s) (ctot_subst _ _) @ (total_tm_fmor_comp M _ _ _)^ @ _).
    refine (ap (fun u => sub u _) (cinst_subst s a) @ total_tm_fmor_comp M _ _ _ @ _).
    refine (ap (sub _) (ctot_subst _ _)^ @ _ @ (ctot_subst _ _)^).
    exact (ap (fun x => sub _ (ctot x)) (arr_unlam_subst M P s c)^).
  Qed.

  (** * 3. The inverse of abstraction and η *)

  (** [λ⁻¹(c) = ap(c[p], q)]. *)
  Theorem arr_unlam_app {Γ : C} {A A' : Ty1} (c : Tm (Γ; cty Γ (arr_ty P A A')))
    : arr_unlam M P c = arr_app P (closed_tm_subst M (cwf_p M Γ (cty Γ A)) c) (cq Γ A).
  Proof.
    apply ctot_inj. unfold arr_app.
    refine (_ @ (ctot_subst _ _)^).
    refine (_ @ ap (fun x => sub _ (ctot x)) (arr_unlam_subst M P _ c)^).
    refine (_ @ ap (sub _) (ctot_subst _ _)^).
    refine (_ @ total_tm_fmor_comp M _ _ _).
    exact ((total_tm_fmor_id M _ _)^ @ ap (fun u => sub u _) (cinst_cq_cweaken Γ A)^).
  Qed.

  (** η: [λ(ap(c[p], q)) = c]. *)
  Corollary arr_eta {Γ : C} {A A' : Ty1} (c : Tm (Γ; cty Γ (arr_ty P A A')))
    : arr_lam P (arr_app P (closed_tm_subst M (cwf_p M Γ (cty Γ A)) c) (cq Γ A)) = c.
  Proof.
    exact (ap (arr_lam P) (arr_unlam_app c)^ @ @eisretr _ _ _ (arr_lam_equiv M P Γ A A') c).
  Qed.

  (** * 4. Terms of closed types along paths *)

  (** A term of a closed type carried along a path of contexts and one
      of closed types. *)
  Definition ctm_move {Z Z' : C} (e : Z = Z') {X Y : Ty1} (h : X = Y) (x : Tm (Z; cty Z X))
    : Tm (Z'; cty Z' Y)
    := transport (fun W => Tm (Z'; cty Z' W)) h (transport (fun V => Tm (V; cty V X)) e x).

  Example ctm_move_idpath {Z : C} {X : Ty1} (x : Tm (Z; cty Z X)) : ctm_move idpath idpath x = x
    := idpath.

  Lemma ctm_move_ctot {Z Z' : C} (e : Z = Z') {X Y : Ty1} (h : X = Y) (x : Tm (Z; cty Z X))
    : ctot (ctm_move e h x) = transport TT e (ctot x).
  Proof. destruct e, h. reflexivity. Qed.

  Lemma ctm_move_pp {Z Z' : C} (e : Z = Z') {X Y W : Ty1} (h : X = Y) (h' : Y = W)
    (x : Tm (Z; cty Z X))
    : ctm_move e h' (transport (fun V => Tm (Z; cty Z V)) h x) = ctm_move e (h @ h') x.
  Proof. destruct e, h, h'. reflexivity. Qed.

  Lemma ctm_move_app {Z Z' : C} (e : Z = Z') {X X' Y Y' : Ty1} (h : X = Y) (h' : X' = Y')
    (c : Tm (Z; cty Z (arr_ty P X X'))) (a : Tm (Z; cty Z X))
    : ctm_move e h' (arr_app P c a)
      = arr_app P (ctm_move e (ap011 (arr_ty P) h h') c) (ctm_move e h a).
  Proof. destruct e, h, h'. reflexivity. Qed.

End Laws.

Arguments ctot {_ C} M {Γ A} a.
Arguments cq {_ C} M Γ A.
