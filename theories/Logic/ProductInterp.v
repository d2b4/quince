(** λ-terms with unit, products and functions interpreted in a
    cartesian closed precategory. Given an object [I b] for each base
    type, a type is read as an object, with [⊤] the terminal object,
    [×] the product and [→] the exponential; a context [A₁, …, Aₖ] as
    the left-nested product [(⋯(1 × A₁) ⋯) × Aₖ], its last variable
    the second projection; and a term of [A] in [Γ] as a morphism from
    [Γ] to [A], pairs by pairing, projections by projections,
    abstraction by currying and application by pairing then
    evaluation. A substitution from [Γ] to [Δ] is read as a morphism
    from [Δ] to [Γ], the pairing of the readings of its terms, and the
    substitution lemma holds: [⟦t[σ]⟧ = ⟦σ⟧ · ⟦t⟧], composition
    diagrammatic.

    Original, following Abramsky and Tzevelekos, "Introduction to
    categories and categorical logic", arXiv 1102.1313v1, Definition 96
    (p. 67), the interpretation, and Definition 98 with Proposition 99
    (pp. 68-69), the substitution lemma
    "[[t[t₁/x₁, …, tₖ/xₖ]]] = [[t]] ∘ ⟨[[t₁]], …, [[tₖ]]⟩", proved by
    induction on [t] with naturality of currying (their Proposition 97,
    [exp_lam_natural]) at [λ]. Their contexts have no empty product;
    here the empty context is the terminal object, and the unit type
    is added.

    Contents:
    1. Two laws of products
    2. Types, contexts, variables and terms
    3. Renamings and substitutions
    4. The renaming lemma
    5. The substitution lemma

    Layer: Logic.
    Dependencies: ProductLambda, ProductLambdaSubst; TypeTheory FreeSCwF;
    Categories Category, Terminal, BinProduct, Exponential,
    CartesianClosed; Hierarchy List; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List.
From Quince.Categories Require Import Category Terminal BinProduct Exponential CartesianClosed.
From Quince.TypeTheory Require Import FreeSCwF.
From Quince.Logic Require Import ProductLambda ProductLambdaSubst.

(** * 1. Two laws of products *)

(** [h · ⟨f, g⟩ = ⟨h · f, h · g⟩]. *)
Lemma bp_pair_precomp {C : PreCategory} {a b : C} (P : BinProduct a b) {c d : C}
  (h : hom d c) (f : hom c a) (g : hom c b)
  : cat_comp h (bp_pair P f g) = bp_pair P (cat_comp h f) (cat_comp h g).
Proof.
  apply bp_unique.
  - exact (assoc' _ _ _ @ ap (cat_comp h) (bp_pair_pr1 P f g) @ (bp_pair_pr1 P _ _)^).
  - exact (assoc' _ _ _ @ ap (cat_comp h) (bp_pair_pr2 P f g) @ (bp_pair_pr2 P _ _)^).
Qed.

(** [⟨f, g⟩ · (h × k) = ⟨f · h, g · k⟩]. *)
Lemma bp_pair_bp_map {C : PreCategory} (P : BinProducts C) {a a' b b' c : C}
  (f : hom c a) (g : hom c b) (h : hom a a') (k : hom b b')
  : cat_comp (bp_pair (P a b) f g) (bp_map P h k) = bp_pair (P a' b') (cat_comp f h) (cat_comp g k).
Proof.
  apply bp_unique.
  - refine (assoc' _ _ _ @ ap (cat_comp _) (bp_map_pr1 P h k) @ _ @ (bp_pair_pr1 _ _ _)^).
    exact (assoc _ _ _ @ ap (fun w => cat_comp w h) (bp_pair_pr1 _ f g)).
  - refine (assoc' _ _ _ @ ap (cat_comp _) (bp_map_pr2 P h k) @ _ @ (bp_pair_pr2 _ _ _)^).
    exact (assoc _ _ _ @ ap (fun w => cat_comp w k) (bp_pair_pr2 _ f g)).
Qed.

Section Interp.

  Context {B : HSet} {C : PreCategory} (X : CartesianClosed C) (I : B -> C).

  Local Notation T := (ptype_hset B).
  Local Notation Tm := (ptm B).
  Local Notation P := (ccc_prods C X).
  Local Notation E := (ccc_exps C X).

  (** * 2. Types, contexts, variables and terms *)

  Fixpoint pty_interp (A : ptype B) : C
    := match A with
       | pbase b => I b
       | punit => ccc_terminal C X
       | pprod A A' => prod_ob P (pty_interp A) (pty_interp A')
       | parr A A' => exp_ob (E (pty_interp A) (pty_interp A'))
       end.

  Example pty_interp_parr (A A' : ptype B)
    : pty_interp (parr A A') = exp_ob (E (pty_interp A) (pty_interp A'))
    := idpath.

  Fixpoint pctx_interp (Γ : list T) : C
    := match Γ with
       | nil => ccc_terminal C X
       | cons A Γ => prod_ob P (pctx_interp Γ) (pty_interp A)
       end.

  Example pctx_interp_cons (A : T) (Γ : list T)
    : pctx_interp (cons A Γ) = prod_ob P (pctx_interp Γ) (pty_interp A)
    := idpath.

  (** The unique morphism to the terminal object. *)
  Definition pbang (c : C) : hom c (ccc_terminal C X) := @center _ (ccc_isterminal C X c).

  Lemma pbang_unique {c : C} (f g : hom c (ccc_terminal C X)) : f = g.
  Proof. exact (@path_contr _ (ccc_isterminal C X c) f g). Qed.

  (** A variable is a composite of first projections ending in a second one. *)
  Fixpoint pvar_interp {Γ : list T} {A : T} {struct Γ}
    : fvar Γ A -> hom (pctx_interp Γ) (pty_interp A)
    := match Γ with
       | nil => fun v => Empty_rec v
       | cons A' Γ => fun v =>
           match v with
           | inl v => cat_comp (bp_pr1 (P _ _)) (pvar_interp v)
           | inr e => transport (fun A => hom (pctx_interp (cons A' Γ)) (pty_interp A)) e
                        (bp_pr2 (P _ _))
           end
       end.

  Fixpoint ptm_interp {Γ : list T} {A : T} (t : Tm Γ A) : hom (pctx_interp Γ) (pty_interp A)
    := match t with
       | pvar _ _ v => pvar_interp v
       | pstar Γ => pbang (pctx_interp Γ)
       | ppair _ _ _ t u => bp_pair (P _ _) (ptm_interp t) (ptm_interp u)
       | pfst _ _ _ t => cat_comp (ptm_interp t) (bp_pr1 (P _ _))
       | psnd _ _ _ t => cat_comp (ptm_interp t) (bp_pr2 (P _ _))
       | plam _ _ _ t => exp_lam (E _ _) (ptm_interp t)
       | papp _ _ _ t u => cat_comp (bp_pair (P _ _) (ptm_interp t) (ptm_interp u)) (exp_eval (E _ _))
       end.

  Example ptm_interp_pzero {Γ : list T} {A : T}
    : ptm_interp (@pzero B Γ A) = bp_pr2 (P (pctx_interp Γ) (pty_interp A))
    := idpath.

  Example ptm_interp_swap (A A' : T)
    : ptm_interp (ptm_swap A A')
      = exp_lam (E _ _) (bp_pair (P _ _) (cat_comp (bp_pr2 (P _ _)) (bp_pr2 (P _ _)))
                                         (cat_comp (bp_pr2 (P _ _)) (bp_pr1 (P _ _))))
    := idpath.

  (** * 3. Renamings and substitutions *)

  (** A substitution from [Γ] to [Δ] read as a morphism from [Δ] to [Γ]. *)
  Fixpoint psub_interp {Γ Δ : list T} {struct Γ}
    : PSub Γ Δ -> hom (pctx_interp Δ) (pctx_interp Γ)
    := match Γ with
       | nil => fun _ => pbang _
       | cons A Γ => fun σ =>
           bp_pair (P _ _) (psub_interp (fun A' v => σ A' (inl v))) (ptm_interp (σ A (inr idpath)))
       end.

  Definition pren_interp {Γ Δ : list T} (ρ : PRen Γ Δ) : hom (pctx_interp Δ) (pctx_interp Γ)
    := psub_interp (fun A v => pvar (ρ A v)).

  Example psub_interp_cons {A : T} {Γ Δ : list T} (σ : PSub (cons A Γ) Δ)
    : psub_interp σ
      = bp_pair (P _ _) (psub_interp (fun A' v => σ A' (inl v))) (ptm_interp (σ A (inr idpath)))
    := idpath.

  (** A variable substituted is its term: [⟦σ v⟧ = ⟦σ⟧ · ⟦v⟧]. *)
  Lemma pvar_interp_sub {Γ Δ : list T} {A : T} (σ : PSub Γ Δ) (v : fvar Γ A)
    : ptm_interp (σ A v) = cat_comp (psub_interp σ) (pvar_interp v).
  Proof.
    induction Γ as [|A' Γ IH]; [destruct v|].
    destruct v as [v|e]; cbn.
    - refine (IH (fun A' v => σ A' (inl v)) v @ _).
      exact (ap (fun w => cat_comp w _) (bp_pair_pr1 _ _ _)^ @ assoc' _ _ _).
    - destruct e. exact (bp_pair_pr2 _ _ _)^.
  Qed.

  (** Substitutions agreeing up to a morphism [h] on every variable. *)
  Lemma psub_interp_post {Γ Δ Δ' : list T} (σ : PSub Γ Δ) (τ : PSub Γ Δ')
    (h : hom (pctx_interp Δ') (pctx_interp Δ))
    (e : forall A v, ptm_interp (τ A v) = cat_comp h (ptm_interp (σ A v)))
    : psub_interp τ = cat_comp h (psub_interp σ).
  Proof.
    induction Γ as [|A Γ IH]; cbn.
    - apply pbang_unique.
    - refine (_ @ (bp_pair_precomp _ _ _ _)^).
      exact (ap011 (bp_pair (P _ _)) (IH _ _ (fun A v => e A (inl v))) (e A (inr idpath))).
  Qed.

  (** The identity substitution reads as the identity. *)
  Lemma psub_interp_id (Γ : list T) : psub_interp (fun A v => @pvar B Γ A v) = cat_id _.
  Proof.
    induction Γ as [|A Γ IH]; cbn.
    - apply pbang_unique.
    - refine (ap (fun w => bp_pair (P _ _) w _)
                (psub_interp_post (fun A v => pvar v) (fun A' v => @pvar B (cons A Γ) A' (inl v))
                   (bp_pr1 (P (pctx_interp Γ) (pty_interp A))) (fun A v => idpath)
                 @ ap (cat_comp _) IH @ id_right _) @ _).
      apply bp_unique.
      + exact (bp_pair_pr1 _ _ _ @ (id_left _)^).
      + exact (bp_pair_pr2 _ _ _ @ (id_left _)^).
  Qed.

  (** Weakening reads as the first projection. *)
  Lemma pren_interp_pwk (Γ : list T) (A'' : T)
    : pren_interp (pwk_ren Γ A'') = bp_pr1 (P (pctx_interp Γ) (pty_interp A'')).
  Proof.
    refine (psub_interp_post (fun A v => pvar v) (fun A v => @pvar B (cons A'' Γ) A (inl v))
              (bp_pr1 (P (pctx_interp Γ) (pty_interp A''))) (fun A v => idpath) @ _).
    exact (ap (cat_comp _) (psub_interp_id Γ) @ id_right _).
  Qed.

  (** * 4. The renaming lemma *)

  Lemma pren_interp_lift {Γ Δ : list T} (ρ : PRen Γ Δ) (A'' : T)
    : pren_interp (plift_ren ρ A'') = bp_map P (pren_interp ρ) (cat_id (pty_interp A'')).
  Proof.
    unfold pren_interp at 1; cbn.
    refine (ap011 (bp_pair (P _ _))
              (psub_interp_post (fun A v => pvar (ρ A v))
                 (fun A v => @pvar B (cons A'' Δ) A (inl (ρ A v)))
                 (bp_pr1 (P (pctx_interp Δ) (pty_interp A''))) (fun A v => idpath))
              (id_right _)^).
  Qed.

  Theorem ptm_interp_pren {Γ : list T} {A : T} (t : Tm Γ A) {Δ : list T} (ρ : PRen Γ Δ)
    : ptm_interp (pren t ρ) = cat_comp (pren_interp ρ) (ptm_interp t).
  Proof.
    induction t as [Γ A v | Γ | Γ A A' t IHt u IHu | Γ A A' t IH | Γ A A' t IH
                   | Γ A A' t IH | Γ A A' t IHt u IHu] in Δ, ρ |- *; cbn.
    - exact (pvar_interp_sub (fun A v => pvar (ρ A v)) v).
    - apply pbang_unique.
    - exact (ap011 (bp_pair (P _ _)) (IHt _ ρ) (IHu _ ρ) @ (bp_pair_precomp _ _ _ _)^).
    - exact (ap (fun w => cat_comp w _) (IH _ ρ) @ assoc' _ _ _).
    - exact (ap (fun w => cat_comp w _) (IH _ ρ) @ assoc' _ _ _).
    - refine (ap (exp_lam (E _ _)) (IH _ _ @ ap (fun w => cat_comp w _) (pren_interp_lift ρ A))
              @ (exp_lam_natural _ _ _)^).
    - refine (ap (fun w => cat_comp w _)
                (ap011 (bp_pair (P _ _)) (IHt _ ρ) (IHu _ ρ) @ (bp_pair_precomp _ _ _ _)^)
              @ assoc' _ _ _).
  Qed.

  Corollary ptm_interp_pwk {Γ : list T} {A A'' : T} (t : Tm Γ A)
    : ptm_interp (@pwk B Γ A A'' t) = cat_comp (bp_pr1 (P _ _)) (ptm_interp t).
  Proof. exact (ptm_interp_pren t _ @ ap (fun w => cat_comp w _) (pren_interp_pwk Γ A'')). Qed.

  (** * 5. The substitution lemma *)

  Lemma psub_interp_lift {Γ Δ : list T} (σ : PSub Γ Δ) (A'' : T)
    : psub_interp (plift_sub σ A'') = bp_map P (psub_interp σ) (cat_id (pty_interp A'')).
  Proof.
    cbn.
    exact (ap011 (bp_pair (P _ _))
             (psub_interp_post σ (fun A v => pren (σ A v) (pwk_ren Δ A''))
                (bp_pr1 (P (pctx_interp Δ) (pty_interp A''))) (fun A v => ptm_interp_pwk (σ A v)))
             (id_right _)^).
  Qed.

  (** Abramsky and Tzevelekos, Proposition 99. *)
  Theorem ptm_interp_psubst {Γ : list T} {A : T} (t : Tm Γ A) {Δ : list T} (σ : PSub Γ Δ)
    : ptm_interp (psubst t σ) = cat_comp (psub_interp σ) (ptm_interp t).
  Proof.
    induction t as [Γ A v | Γ | Γ A A' t IHt u IHu | Γ A A' t IH | Γ A A' t IH
                   | Γ A A' t IH | Γ A A' t IHt u IHu] in Δ, σ |- *; cbn.
    - exact (pvar_interp_sub σ v).
    - apply pbang_unique.
    - exact (ap011 (bp_pair (P _ _)) (IHt _ σ) (IHu _ σ) @ (bp_pair_precomp _ _ _ _)^).
    - exact (ap (fun w => cat_comp w _) (IH _ σ) @ assoc' _ _ _).
    - exact (ap (fun w => cat_comp w _) (IH _ σ) @ assoc' _ _ _).
    - refine (ap (exp_lam (E _ _)) (IH _ _ @ ap (fun w => cat_comp w _) (psub_interp_lift σ A))
              @ (exp_lam_natural _ _ _)^).
    - refine (ap (fun w => cat_comp w _)
                (ap011 (bp_pair (P _ _)) (IHt _ σ) (IHu _ σ) @ (bp_pair_precomp _ _ _ _)^)
              @ assoc' _ _ _).
  Qed.

End Interp.
