(** Lifts through the q-morphism squares of a split type-category, and
    the algebra of the maps [Δ] between extensions by equal types. For
    [f : Γ' -> Γ], a pair [h : d -> Γ.A], [k : d -> Γ'] with
    [h · π_A = k · f] has a unique lift [d -> Γ'.f*A]; two maps into
    [Γ'.f*A] are equal when their composites with [q(f, A)] and
    [π_{f*A}] are. The maps [Δ] compose by concatenation, a transport
    of a map into an extension is a composite with [Δ], and [q(f, A)]
    moves along a path [f = g] by a [Δ].

    Original, following Ahrens, Lumsdaine and Voevodsky, "Categorical
    structures for type theory in univalent foundations", arXiv
    1705.04310v2, Definitions 3.2 and 3.8 (pages 6-8): the lemmas their
    Construction 3.15 (page 9) leaves to the formalization.

    Contents:
    1. The algebra of [Δ]
    2. Lifts through the q-morphism squares

    Layer: TypeTheory.
    Dependencies: Categories Category, Functor, Equalizer; TypeTheory
    CwF, TypeCategory; Hierarchy Operations, Notations; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Equalizer.
From Quince.TypeTheory Require Import CwF TypeCategory.

(** * 1. The algebra of [Δ] *)

Section DeltaAlgebra.

  Context `{Funext} {C : PreCategory} (X : ObjExt C).

  (** [Δ_e · Δ_e' = Δ_{e @ e'}]. *)
  Lemma ext_delta_concat {Γ : C} {A B B' : ox_ty X Γ} (e : B' = B) (e' : B = A)
    : cat_comp (ext_delta X e) (ext_delta X e') = ext_delta X (e @ e').
  Proof. destruct e, e'. exact (id_left _). Qed.

  (** A [Δ] along a loop is the identity. *)
  Lemma ext_delta_loop {Γ : C} {A : ox_ty X Γ} (e : A = A) : ext_delta X e = cat_id _.
  Proof. exact (ext_delta_irrel X e idpath). Qed.

  (** [u · Δ_e · Δ_e' = u] when [e @ e'] is a loop. *)
  Lemma ext_delta_cancel {Γ d : C} {A B : ox_ty X Γ} (e : A = B) (e' : B = A)
    (u : hom d (ox_ext X Γ A))
    : cat_comp u (cat_comp (ext_delta X e) (ext_delta X e')) = u.
  Proof. rewrite ext_delta_concat, ext_delta_loop. exact (id_right _). Qed.

  (** Transporting a map into [Γ.A] along [e : A = B] composes it with
      [Δ_e]. *)
  Lemma transport_ext_hom {Γ d : C} {A B : ox_ty X Γ} (e : A = B) (u : hom d (ox_ext X Γ A))
    : transport (fun B => hom d (ox_ext X Γ B)) e u = cat_comp u (ext_delta X e).
  Proof. destruct e. exact (id_right _)^. Qed.

  Example ext_delta_concat_idpath {Γ : C} (A : ox_ty X Γ)
    : ext_delta X (idpath A @ idpath A) = cat_id _ := idpath.

End DeltaAlgebra.

(** * 2. Lifts through the q-morphism squares *)

Section Lifts.

  Context `{Funext} {C : PreCategory} {X : ObjExt C} (Z : QMor X).

  Local Notation Ty := (ox_ty X).

  (** [q(f, A) = Δ · q(g, A)] along [r : f = g]. *)
  Lemma qm_q_path {Γ Γ' : C} {f g : hom Γ' Γ} (r : f = g) (A : Ty Γ)
    : qm_q Z f A = cat_comp (ext_delta X (ap (fun t => ty_subst Ty t A) r)) (qm_q Z g A).
  Proof. destruct r. exact (id_left _)^. Qed.

  Section Lift.

    Context {Γ Γ' d : C} (f : hom Γ' Γ) (A : Ty Γ).

    (** The lift of [(h, k)] into [Γ'.f*A]. *)
    Definition qm_lift (h : hom d (ox_ext X Γ A)) (k : hom d Γ')
      (hk : cat_comp h (ox_proj X Γ A) = cat_comp k f)
      : hom d (ox_ext X Γ' (ty_subst Ty f A))
      := (@center _ (snd (qm_pullback Z f A) d h k hk)).1.

    Example qm_lift_center (h : hom d (ox_ext X Γ A)) (k : hom d Γ')
      (hk : cat_comp h (ox_proj X Γ A) = cat_comp k f)
      : qm_lift h k hk = (@center _ (snd (qm_pullback Z f A) d h k hk)).1 := idpath.

    Lemma qm_lift_q (h : hom d (ox_ext X Γ A)) (k : hom d Γ')
      (hk : cat_comp h (ox_proj X Γ A) = cat_comp k f)
      : cat_comp (qm_lift h k hk) (qm_q Z f A) = h.
    Proof. exact (fst (@center _ (snd (qm_pullback Z f A) d h k hk)).2). Qed.

    Lemma qm_lift_proj (h : hom d (ox_ext X Γ A)) (k : hom d Γ')
      (hk : cat_comp h (ox_proj X Γ A) = cat_comp k f)
      : cat_comp (qm_lift h k hk) (ox_proj X Γ' (ty_subst Ty f A)) = k.
    Proof. exact (snd (@center _ (snd (qm_pullback Z f A) d h k hk)).2). Qed.

    Lemma qm_lift_unique (h : hom d (ox_ext X Γ A)) (k : hom d Γ')
      (hk : cat_comp h (ox_proj X Γ A) = cat_comp k f) (u : hom d (ox_ext X Γ' (ty_subst Ty f A)))
      (h1 : cat_comp u (qm_q Z f A) = h) (h2 : cat_comp u (ox_proj X Γ' (ty_subst Ty f A)) = k)
      : u = qm_lift h k hk.
    Proof. exact (ap pr1 (contr (u; (h1, h2))))^. Qed.

    (** Maps into [Γ'.f*A] are equal when their composites with
        [q(f, A)] and [π_{f*A}] are. *)
    Lemma qm_hom_ext (u v : hom d (ox_ext X Γ' (ty_subst Ty f A)))
      (h1 : cat_comp u (qm_q Z f A) = cat_comp v (qm_q Z f A))
      (h2 : cat_comp u (ox_proj X Γ' (ty_subst Ty f A)) = cat_comp v (ox_proj X Γ' (ty_subst Ty f A)))
      : u = v.
    Proof.
      pose (hk := assoc' v _ _ @ ap (cat_comp v) (qm_comm Z f A) @ assoc v _ _).
      exact (qm_lift_unique _ _ hk u h1 h2 @ (qm_lift_unique _ _ hk v idpath idpath)^).
    Qed.

  End Lift.

  (** The lift does not depend on the proof that the square commutes. *)
  Lemma qm_lift_irrel {Γ Γ' d : C} (f : hom Γ' Γ) (A : Ty Γ) (h : hom d (ox_ext X Γ A))
    (k : hom d Γ') (hk hk' : cat_comp h (ox_proj X Γ A) = cat_comp k f)
    : qm_lift f A h k hk = qm_lift f A h k hk'.
  Proof. exact (ap (qm_lift f A h k) (path_ishprop hk hk')). Qed.

  (** Along [r : f = g], the lifts for [f] and [g] differ by a [Δ]. *)
  Lemma qm_lift_path {Γ Γ' d : C} {f g : hom Γ' Γ} (r : f = g) (A : Ty Γ)
    (h : hom d (ox_ext X Γ A)) (k : hom d Γ') (hk : cat_comp h (ox_proj X Γ A) = cat_comp k f)
    (hk' : cat_comp h (ox_proj X Γ A) = cat_comp k g)
    : cat_comp (qm_lift f A h k hk) (ext_delta X (ap (fun t => ty_subst Ty t A) r))
      = qm_lift g A h k hk'.
  Proof. destruct r. refine (id_right _ @ _). apply qm_lift_irrel. Qed.

  (** The diagonal [δ_A : Γ.A -> Γ.A.π_A*A], the lift of [(1, 1)]. *)
  Definition qm_diag (Γ : C) (A : Ty Γ)
    : hom (ox_ext X Γ A) (ox_ext X (ox_ext X Γ A) (ty_subst Ty (ox_proj X Γ A) A))
    := qm_lift (ox_proj X Γ A) A (cat_id _) (cat_id _) idpath.

  Example qm_diag_lift (Γ : C) (A : Ty Γ)
    : qm_diag Γ A = qm_lift (ox_proj X Γ A) A (cat_id _) (cat_id _) idpath := idpath.

End Lifts.
