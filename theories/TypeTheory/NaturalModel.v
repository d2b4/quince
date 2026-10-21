(** Natural models. A natural transformation [f : Y -> X] of presheaves
    on [C] is representable when each element [x] of [X c] has a fibre:
    an object [c.x] with [p : c.x -> c] and an element [y] of [Y (c.x)]
    over [x[p]], such that sending [u : d -> c.x] to [(u · p, y[u])] is
    an equivalence onto pairs of [s : d -> c] and an element of [Y d]
    over [x[s]]; that is, the square of [y], [f], [p] and [x] is a
    pullback of presheaves at each [d]. A natural model is a
    representable [p : Tm -> Ty], with types [Ty], terms [Tm] and the
    typing [p]; the fibre of [A] is the context extension [Γ.A], and the
    inverse of the equivalence is pairing [(σ, a)], with [p_A (σ, a) =
    σ], [q_A (σ, a) = a], [(σ, a) τ = (σ τ, a τ)] and [(p_A, q_A) = 1].

    Original, following Awodey, "Natural models of homotopy type
    theory", arXiv 1406.3219v4, Definition 1 (page 2), Definition 3
    (page 5) and the equations of page 4. The representability
    structure is chosen, as Awodey assumes from page 5 on; the pullback
    is pointwise here, and [NaturalModelPullback] proves it the pullback
    square of Definition 1.

    Contents:
    1. Representability structures
    2. Pairing
    3. Natural models

    Layer: TypeTheory.
    Dependencies: Categories Category, Functor, NaturalTransformation;
    TypeTheory CwF; Hierarchy Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation.
From Quince.TypeTheory Require Import CwF.

(** * 1. Representability structures *)

Section Representable.

  Context `{Funext} {C : PreCategory} {Y X : Functor (opposite C) hset_precategory}
    (f : NatTrans Y X).

  (** Pairs of [s : d -> c] and an element of [Y d] over [x[s]]. *)
  Definition repn_fiber {c : C} (x : X c) (d : C) : Type
    := {s : hom d c & {y : Y d & f d y = ty_subst X s x}}.

  Lemma path_repn_fiber {c d : C} {x : X c} (a b : repn_fiber x d)
    : a.1 = b.1 -> a.2.1 = b.2.1 -> a = b.
  Proof.
    destruct a as [s [y e]], b as [s' [y' e']]; cbn.
    intros h1 h2. destruct h1, h2.
    exact (ap (exist _ s) (path_sigma_hprop (y; e) (y; e') idpath)).
  Qed.

  (** [y[u]] lies over [x[u · p]]. *)
  Definition repn_over {c D d : C} {x : X c} (p : hom D c) (y : Y D)
    (e : f D y = ty_subst X p x) (u : hom d D)
    : f d (ty_subst Y u y) = ty_subst X (cat_comp u p) x
    := ap10 (nt_natural f u) y @ ap (ty_subst X u) e @ (ty_subst_comp X u p x)^.

  (** [u ↦ (u · p, y[u])]. *)
  Definition repn_map {c D : C} {x : X c} (p : hom D c) (y : Y D)
    (e : f D y = ty_subst X p x) (d : C) (u : hom d D) : repn_fiber x d
    := (cat_comp u p; (ty_subst Y u y; repn_over p y e u)).

  Example repn_map_el {c D d : C} {x : X c} (p : hom D c) (y : Y D) (e : f D y = ty_subst X p x)
    (u : hom d D)
    : (repn_map p y e d u).2.1 = @fmor _ _ Y D d u y := idpath.

  Record Representability := {
    repn_ob : forall c : C, X c -> C ;
    repn_proj : forall (c : C) (x : X c), hom (repn_ob c x) c ;
    repn_el : forall (c : C) (x : X c), Y (repn_ob c x) ;
    repn_el_over : forall (c : C) (x : X c), f _ (repn_el c x) = ty_subst X (repn_proj c x) x ;
    repn_equiv : forall (c : C) (x : X c) (d : C),
      IsEquiv (repn_map (repn_proj c x) (repn_el c x) (repn_el_over c x) d) }.

End Representable.

Arguments repn_ob {_ C Y X f} r c x : rename.
Arguments repn_proj {_ C Y X f} r c x : rename.
Arguments repn_el {_ C Y X f} r c x : rename.
Arguments repn_el_over {_ C Y X f} r c x : rename.
Arguments repn_equiv {_ C Y X f} r c x d : rename.

(** * 2. Pairing *)

(** For one fibre [(D, p, y)] of [x], the inverse [(s, y')] of
    [u ↦ (u · p, y[u])] and its equations. *)
Section Pairing.

  Context `{Funext} {C : PreCategory} {Y X : Functor (opposite C) hset_precategory}
    {f : NatTrans Y X} {c D : C} {x : X c} (p : hom D c) (y : Y D) (e : f D y = ty_subst X p x)
    (E : forall d : C, IsEquiv (repn_map f p y e d)).

  (** [(s, y') : d -> D]. *)
  Definition fibre_pair {d : C} (s : hom d c) (y' : Y d) (e' : f d y' = ty_subst X s x) : hom d D
    := @equiv_inv _ _ _ (E d) (s; (y'; e')).

  Example fibre_pair_inv {d : C} (s : hom d c) (y' : Y d) (e' : f d y' = ty_subst X s x)
    : fibre_pair s y' e' = (repn_map f p y e d)^-1 (s; (y'; e')) := idpath.

  Lemma fibre_map_pair {d : C} (s : hom d c) (y' : Y d) (e' : f d y' = ty_subst X s x)
    : repn_map f p y e d (fibre_pair s y' e') = (s; (y'; e')).
  Proof. exact (eisretr _ (s; (y'; e'))). Qed.

  (** [p (s, y') = s]. *)
  Lemma fibre_proj_pair {d : C} (s : hom d c) (y' : Y d) (e' : f d y' = ty_subst X s x)
    : cat_comp (fibre_pair s y' e') p = s.
  Proof. exact (fibre_map_pair s y' e')..1. Qed.

  (** [y (s, y') = y']. *)
  Lemma fibre_el_pair {d : C} (s : hom d c) (y' : Y d) (e' : f d y' = ty_subst X s x)
    : ty_subst Y (fibre_pair s y' e') y = y'.
  Proof. exact (ap (fun z => z.2.1) (fibre_map_pair s y' e')). Qed.

  (** A map into [D] is [(s, y')] when its projections are. *)
  Lemma fibre_pair_unique {d : C} (u : hom d D) (s : hom d c) (y' : Y d)
    (e' : f d y' = ty_subst X s x) (h1 : cat_comp u p = s) (h2 : ty_subst Y u y = y')
    : u = fibre_pair s y' e'.
  Proof.
    refine ((eissect _ u)^ @ ap (@equiv_inv _ _ _ (E d)) _).
    exact (path_repn_fiber f (repn_map f p y e d u) (s; (y'; e')) h1 h2).
  Qed.

  (** [(p, y) = 1]. *)
  Lemma fibre_pair_eta : cat_id D = fibre_pair p y e.
  Proof.
    apply fibre_pair_unique.
    - exact (id_left _).
    - exact (ty_subst_id Y _).
  Qed.

  (** [(s, y') t = (s t, y' t)]. *)
  Lemma fibre_pair_comp {d d' : C} (t : hom d' d) (s : hom d c) (y' : Y d)
    (e' : f d y' = ty_subst X s x) (e'' : f d' (ty_subst Y t y') = ty_subst X (cat_comp t s) x)
    : cat_comp t (fibre_pair s y' e') = fibre_pair (cat_comp t s) (ty_subst Y t y') e''.
  Proof.
    apply fibre_pair_unique.
    - exact (assoc' t _ _ @ ap (cat_comp t) (fibre_proj_pair s y' e')).
    - exact (ty_subst_comp Y _ _ _ @ ap (ty_subst Y t) (fibre_el_pair s y' e')).
  Qed.

End Pairing.

(** * 3. Natural models *)

Record NaturalModel `{Funext} (C : PreCategory) := {
  nm_ty : Functor (opposite C) hset_precategory ;
  nm_tm : Functor (opposite C) hset_precategory ;
  nm_typing : NatTrans nm_tm nm_ty ;
  nm_repn : Representability nm_typing }.

Arguments nm_ty {_ C} M : rename.
Arguments nm_tm {_ C} M : rename.
Arguments nm_typing {_ C} M : rename.
Arguments nm_repn {_ C} M : rename.

Section Model.

  Context `{Funext} {C : PreCategory} (M : NaturalModel C).

  Local Notation Ty := (nm_ty M).
  Local Notation Tm := (nm_tm M).

  (** [Γ.A], [p_A : Γ.A -> Γ] and [q_A], a term of type [A[p_A]]. *)
  Definition nm_ext (Γ : C) (A : Ty Γ) : C := repn_ob (nm_repn M) Γ A.

  Definition nm_p (Γ : C) (A : Ty Γ) : hom (nm_ext Γ A) Γ := repn_proj (nm_repn M) Γ A.

  Definition nm_q (Γ : C) (A : Ty Γ) : Tm (nm_ext Γ A) := repn_el (nm_repn M) Γ A.

  Definition nm_q_type (Γ : C) (A : Ty Γ) : nm_typing M _ (nm_q Γ A) = ty_subst Ty (nm_p Γ A) A
    := repn_el_over (nm_repn M) Γ A.

  Definition nm_ext_map {Γ Δ : C} {A : Ty Γ} (u : hom Δ (nm_ext Γ A)) : repn_fiber (nm_typing M) A Δ
    := repn_map (nm_typing M) (nm_p Γ A) (nm_q Γ A) (nm_q_type Γ A) Δ u.

  Example nm_ext_map_proj {Γ Δ : C} {A : Ty Γ} (u : hom Δ (nm_ext Γ A))
    : (nm_ext_map u).1 = cat_comp u (nm_p Γ A) := idpath.

  (** [(σ, a) : Δ -> Γ.A], for [σ : Δ -> Γ] and [a] of type [A σ]. *)
  Definition nm_pair {Γ Δ : C} {A : Ty Γ} (σ : hom Δ Γ) (a : Tm Δ)
    (e : nm_typing M Δ a = ty_subst Ty σ A) : hom Δ (nm_ext Γ A)
    := fibre_pair (nm_p Γ A) (nm_q Γ A) (nm_q_type Γ A) (repn_equiv (nm_repn M) Γ A) σ a e.

  Lemma nm_p_pair {Γ Δ : C} {A : Ty Γ} (σ : hom Δ Γ) (a : Tm Δ) (e : nm_typing M Δ a = ty_subst Ty σ A)
    : cat_comp (nm_pair σ a e) (nm_p Γ A) = σ.
  Proof. exact (fibre_proj_pair _ _ _ _ σ a e). Qed.

  Lemma nm_q_pair {Γ Δ : C} {A : Ty Γ} (σ : hom Δ Γ) (a : Tm Δ) (e : nm_typing M Δ a = ty_subst Ty σ A)
    : ty_subst Tm (nm_pair σ a e) (nm_q Γ A) = a.
  Proof. exact (fibre_el_pair _ _ _ _ σ a e). Qed.

  Lemma nm_pair_unique {Γ Δ : C} {A : Ty Γ} (u : hom Δ (nm_ext Γ A)) (σ : hom Δ Γ) (a : Tm Δ)
    (e : nm_typing M Δ a = ty_subst Ty σ A) (h1 : cat_comp u (nm_p Γ A) = σ)
    (h2 : ty_subst Tm u (nm_q Γ A) = a)
    : u = nm_pair σ a e.
  Proof. exact (fibre_pair_unique _ _ _ _ u σ a e h1 h2). Qed.

  (** Maps into [Γ.A] are equal when their projections are. *)
  Lemma nm_hom_ext {Γ Δ : C} {A : Ty Γ} (u v : hom Δ (nm_ext Γ A))
    (h1 : cat_comp u (nm_p Γ A) = cat_comp v (nm_p Γ A))
    (h2 : ty_subst Tm u (nm_q Γ A) = ty_subst Tm v (nm_q Γ A))
    : u = v.
  Proof.
    refine (@equiv_inj _ _ _ (repn_equiv (nm_repn M) Γ A Δ) u v _).
    exact (path_repn_fiber (nm_typing M) (nm_ext_map u) (nm_ext_map v) h1 h2).
  Qed.

  Lemma nm_pair_eta (Γ : C) (A : Ty Γ) : cat_id (nm_ext Γ A) = nm_pair (nm_p Γ A) (nm_q Γ A) (nm_q_type Γ A).
  Proof. exact (fibre_pair_eta _ _ _ _). Qed.

  Lemma nm_pair_comp {Γ Δ Δ' : C} {A : Ty Γ} (τ : hom Δ' Δ) (σ : hom Δ Γ) (a : Tm Δ)
    (e : nm_typing M Δ a = ty_subst Ty σ A)
    (e' : nm_typing M Δ' (ty_subst Tm τ a) = ty_subst Ty (cat_comp τ σ) A)
    : cat_comp τ (nm_pair σ a e) = nm_pair (cat_comp τ σ) (ty_subst Tm τ a) e'.
  Proof. exact (fibre_pair_comp _ _ _ _ τ σ a e e'). Qed.

End Model.
