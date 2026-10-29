(** The reducibility model of a category with families: contexts,
    types and terms. Over a cwf [M] and a universe [(U, El)] of sets,
    the global sections [hom 1 Γ] of a context form a functor to sets,
    and the contexts of the reducibility model are its Artin gluing:
    triples [(X, Γ, ξ)] of a set [X], a context [Γ] of [M] and a map
    [ξ : X -> hom 1 Γ]. A type over [(X, Γ, ξ)] is a type [A] of [M] in
    [Γ] with a predicate, valued in codes, on the closed terms of
    [A[ξ x]] for each [x : X]; a term of it is a term [a] of [A] with a
    witness of the predicate at [a[ξ x]] for each [x]. Substitution acts
    on both parts, the predicate read along the commuting square of a
    morphism.

    Original, following Coquand, "Canonicity and normalization for
    dependent type theory", arXiv 1810.09367v1, section 3, p. 4: the
    reducibility model [M*], whose contexts are a context [Γ] with a
    family of sets [Γ'(ρ)] over the closed substitutions [ρ ∈ |Γ|], whose
    types are pairs [A, A'] with [A'ρρ' : |Aρ| -> U_n], and whose
    elements are pairs [a, a'] with [a'ρρ' ∈ A'ρρ'(aρ)]; here a family
    over [|Γ|] is given by its total set [X] and the map [ξ] to [|Γ|],
    the comma form of the section 17 hint, after Kaposi, Huber and
    Sattler, "Gluing for type theory", FSCD 2019, section 4, as that hint
    records it; and the predicates take codes in [U], so that types form
    a set.

    Contents:
    1. Global sections and contexts
    2. Types
    3. Terms

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFWeaken, CwFTransport;
    Categories Category,
    Functor, Elements, Comma, Glue; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements Comma Glue.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTransport.

Section Reducibility.

  Context `{Funext} {C : PreCategory} (M : CwF C) (U : HSet) (El : U -> HSet).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TT := (total_tm_ob M).
  Local Notation one := (cwf_empty M).

  (** * 1. Global sections and contexts *)

  (** [Γ ↦ hom 1 Γ], acting by composition. *)
  Definition cwf_global : Functor C hset_precategory.
  Proof.
    srefine (Build_Functor C hset_precategory (fun Γ => Build_HSet (hom one Γ))
               (fun Γ Δ s g => cat_comp g s) _ _).
    - intro Γ. funext g. exact (id_right g).
    - intros Γ Δ Θ s u. funext g. exact (assoc g s u).
  Defined. (* data: the functor's action is computed with *)

  Example cwf_global_fmor {Γ Δ : C} (s : hom Γ Δ) (g : hom one Γ)
    : fmor cwf_global s g = cat_comp g s
    := idpath.

  Definition red_ctx : PreCategory := glue_cat cwf_global.

  (** The commuting square of a morphism [(f, s) : (Y, Δ, η) -> (X, Γ, ξ)]
      at a point: [ξ (f y) = s ∘ η y]. *)
  Definition red_sq {G' G : red_ctx} (m : hom G' G) (y : G'.1)
    : G.2.2 (fst m.1 y) = cat_comp (G'.2.2 y) (snd m.1)
    := ap10 m.2 y.

  Example red_ctx_id_fst (G : red_ctx) (x : G.1) : fst (cat_id G).1 x = x := idpath.

  (** * 2. Types *)

  Definition RedTy (G : red_ctx) : Type
    := {A : Ty G.2.1 & forall x : G.1, Tm (one; ty_subst Ty (G.2.2 x) A) -> U}.

  Definition red_ty_ob (G : red_ctx) : HSet := Build_HSet (RedTy G).

  (** The two closed types a term of [A] substituted along [m] and a point
      [y] can have. *)
  Definition red_ty_sq {G' G : red_ctx} (m : hom G' G) (A : Ty G.2.1) (y : G'.1)
    : ty_subst Ty (G'.2.2 y) (ty_subst Ty (snd m.1) A) = ty_subst Ty (G.2.2 (fst m.1 y)) A
    := (ty_subst_comp Ty (G'.2.2 y) (snd m.1) A)^ @ ap (fun g => ty_subst Ty g A) (red_sq m y)^.

  Definition red_ty_fmor {G G' : red_ctx} (m : hom G' G) (T : RedTy G) : RedTy G'
    := (ty_subst Ty (snd m.1) T.1;
        fun y t => T.2 (fst m.1 y) (transport (fun B => Tm (one; B)) (red_ty_sq m T.1 y) t)).

  (** Two closed terms equal with their types. *)
  Lemma path_tm_total {Δ : C} {B : Ty Δ} (t t' : Tm (Δ; B)) (e : ((B; t) : TT Δ) = (B; t'))
    : t = t'.
  Proof. exact (total_path_transport M idpath t t' e). Qed.

  (** Types are equal when their types in [M] are and their predicates
      agree at terms equal with their types. *)
  Lemma path_redty {G : red_ctx} (T T' : RedTy G) (e : T.1 = T'.1)
    (h : forall x (t : Tm (one; ty_subst Ty (G.2.2 x) T.1)) (t' : Tm (one; ty_subst Ty (G.2.2 x) T'.1)),
           ((ty_subst Ty (G.2.2 x) T.1; t) : TT one) = (ty_subst Ty (G.2.2 x) T'.1; t')
           -> T.2 x t = T'.2 x t')
    : T = T'.
  Proof.
    destruct T as [A P], T' as [A' P']; cbn in e, h. destruct e.
    apply ap. funext x t. exact (h x t t idpath).
  Qed.

  Lemma red_ty_fmor_id (G : red_ctx) (T : RedTy G) : red_ty_fmor (cat_id G) T = T.
  Proof.
    srefine (path_redty (red_ty_fmor (cat_id G) T) T (ty_subst_id Ty T.1) _).
    intros x t t' e. cbn. apply ap. apply path_tm_total.
    exact (total_transport_fwd M _ t @ e).
  Qed.

  Lemma red_ty_fmor_comp {G G' G'' : red_ctx} (m : hom G' G) (m' : hom G'' G') (T : RedTy G)
    : red_ty_fmor (cat_comp m' m) T = red_ty_fmor m' (red_ty_fmor m T).
  Proof.
    srefine (path_redty (red_ty_fmor (cat_comp m' m) T) (red_ty_fmor m' (red_ty_fmor m T))
              (ty_subst_comp Ty (snd m'.1) (snd m.1) T.1) _).
    intros z t t' e. cbn. apply ap. apply path_tm_total.
    refine (total_transport_fwd M _ t @ e @ _).
    exact ((total_transport_fwd M _ _ @ total_transport_fwd M _ t')^).
  Qed.

  Definition red_ty : Functor (opposite red_ctx) hset_precategory.
  Proof.
    srefine (Build_Functor (opposite red_ctx) hset_precategory red_ty_ob
               (fun G G' m => red_ty_fmor m) _ _).
    - intro G. funext T. exact (red_ty_fmor_id G T).
    - intros G G' G'' m m'. funext T. exact (red_ty_fmor_comp m m' T).
  Defined. (* data: types are substituted in both parts *)

  Example red_ty_subst_fst {G G' : red_ctx} (m : hom G' G) (T : RedTy G)
    : (ty_subst red_ty m T).1 = ty_subst Ty (snd m.1) T.1
    := idpath.

  (** * 3. Terms *)

  Definition RedTm (G : red_ctx) (T : RedTy G) : Type
    := {a : Tm (G.2.1; T.1) & forall x : G.1, El (T.2 x (tm_subst Ty Tm (G.2.2 x) a))}.

  Definition red_tm_ob (GT : elements red_ty) : HSet := Build_HSet (RedTm GT.1 GT.2).

  (** [a[ξ (f y)]] is [a[s][η y]], along the square of [m]. *)
  Lemma red_tm_sq {G' G : red_ctx} (m : hom G' G) {A : Ty G.2.1} (a : Tm (G.2.1; A)) (y : G'.1)
    : tm_subst Ty Tm (G.2.2 (fst m.1 y)) a
      = transport (fun B => Tm (one; B)) (red_ty_sq m A y)
          (tm_subst Ty Tm (G'.2.2 y) (tm_subst Ty Tm (snd m.1) a)).
  Proof.
    apply path_tm_total. refine (_ @ (total_transport_fwd M _ _)^).
    refine (ap (fun g => total_tm_fmor M g (A; a)) (red_sq m y) @ _).
    exact (total_tm_fmor_comp M _ _ (A; a)).
  Qed.

  Definition red_tm_sub {G G' : red_ctx} (m : hom G' G) {T : RedTy G} (N : RedTm G T)
    : RedTm G' (red_ty_fmor m T)
    := (tm_subst Ty Tm (snd m.1) N.1;
        fun y => transport El (ap (T.2 (fst m.1 y)) (red_tm_sq m N.1 y)) (N.2 (fst m.1 y))).

  Definition red_tm_fmor {a b : elements red_ty} (k : hom a b) : red_tm_ob a -> red_tm_ob b
    := fun N => transport (RedTm b.1) k.2 (red_tm_sub k.1 N).

  (** Terms are equal when their terms in [M] are and their witnesses
      are, along the codes. *)
  Lemma path_redtm {G : red_ctx} {T : RedTy G} (N N' : RedTm G T) (e : N.1 = N'.1)
    (h : forall x (l : T.2 x (tm_subst Ty Tm (G.2.2 x) N.1) = T.2 x (tm_subst Ty Tm (G.2.2 x) N'.1)),
           transport El l (N.2 x) = N'.2 x)
    : N = N'.
  Proof.
    destruct N as [a w], N' as [a' w']; cbn in e, h. destruct e.
    apply ap. funext x. exact (h x idpath).
  Qed.

  (** Transporting a term along a path of types keeps its term of [M],
      with its type, and its witnesses, up to the codes. *)
  Lemma red_tm_transport_fst {G : red_ctx} {T T' : RedTy G} (e : T = T') (N : RedTm G T)
    : ((T'.1; (transport (RedTm G) e N).1) : TT G.2.1) = (T.1; N.1).
  Proof. destruct e. reflexivity. Qed.

  Lemma red_tm_transport {G : red_ctx} {T T' : RedTy G} (e : T = T') (N : RedTm G T) (x : G.1)
    : {l : T.2 x (tm_subst Ty Tm (G.2.2 x) N.1)
           = T'.2 x (tm_subst Ty Tm (G.2.2 x) (transport (RedTm G) e N).1)
       & (transport (RedTm G) e N).2 x = transport El l (N.2 x)}.
  Proof. destruct e. exact (idpath; idpath). Qed.

  Lemma transport_el_loop {u : U} (l : u = u) (w : El u) : transport El l w = w.
  Proof. exact (ap (fun r => transport El r w) (path_ishprop l idpath)). Qed.

  Lemma transport_el_three {u u' u'' : U} (l : u = u') (l' : u' = u'') (l'' : u'' = u) (w : El u)
    : transport El l'' (transport El l' (transport El l w)) = w.
  Proof.
    refine (ap (transport El l'') (transport_pp El l l' w)^ @ (transport_pp El _ l'' w)^ @ _).
    exact (transport_el_loop _ w).
  Qed.

  Lemma transport_el_path {u u' : U} (l l' : u = u') (w : El u)
    : transport El l w = transport El l' w.
  Proof. exact (ap (fun r => transport El r w) (path_ishprop l l')). Qed.

  Definition red_tm : Functor (elements red_ty) hset_precategory.
  Proof.
    srefine (Build_Functor (elements red_ty) hset_precategory red_tm_ob (@red_tm_fmor) _ _).
    - intros [G T]. funext N. unfold red_tm_fmor.
      srefine (path_redtm _ _ _ _).
      + apply path_tm_total. refine (red_tm_transport_fst _ _ @ _).
        exact (total_tm_fmor_id M _ (T.1; N.1)).
      + intros x l. cbn.
        refine (ap (transport El l) (red_tm_transport _ _ x).2 @ _).
        exact (transport_el_three _ _ _ _).
    - intros [G T] [G' T'] [G'' T''] [m e] [m' e']. cbn in m, m', e, e'. destruct e, e'.
      funext N. unfold red_tm_fmor; cbn.
      srefine (path_redtm _ _ _ _).
      + apply path_tm_total. refine (red_tm_transport_fst _ _ @ _).
        exact (total_tm_fmor_comp M _ _ (T.1; N.1)).
      + intros z l.
        refine (ap (transport El l) (red_tm_transport _ _ z).2 @ _).
        refine (ap (transport El l) (transport_pp El _ _ _)^ @ (transport_pp El _ _ _)^ @ _).
        refine (_ @ transport_pp El _ _ _).
        apply transport_el_path.
  Defined. (* data: terms are substituted in both parts *)

  (** Substituting a term substitutes its term of [M]. *)
  Example red_tm_subst_fst {G G' : red_ctx} (m : hom G' G) (T : RedTy G) (N : RedTm G T)
    : (@fmor _ _ red_tm (G; T) (G'; red_ty_fmor m T) (m; idpath) N).1
      = tm_subst Ty Tm (snd m.1) N.1
    := idpath.

End Reducibility.
