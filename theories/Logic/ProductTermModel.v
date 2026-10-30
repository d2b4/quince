(** The term model of the simply typed λ-calculus with unit, products
    and functions. Its objects are the types; a morphism from [A] to
    [A'] is a term of [A'] in the one-variable context [A], up to
    βη-conversion; the identity is the variable, and [f] then [g] is
    [g[f]], substituting [f] for the variable of [g]. The type [⊤] is a
    terminal object, [A × A'] with the two projections of the variable
    is a product, and [A → A'] with [x ↦ (π₁ x) (π₂ x)] is an
    exponential, so the term model is cartesian closed.

    Original, following Abramsky and Tzevelekos, "Introduction to
    categories and categorical logic", arXiv 1102.1313v1, Definition
    102 and Propositions 103-105, pp. 71-72. There the calculus has no
    unit type and [1] is an extra object; here [⊤] is a type, so the
    objects are just the types and the terminal object is [⊤].

    Contents:
    1. Substituting for the one variable
    2. The term model
    3. Terminal object and products
    4. Exponentials

    Layer: Logic.
    Dependencies: ProductLambda, ProductLambdaSubst, ProductConversion,
    ProductLambdaQuot; Categories Category, BinProduct, Terminal,
    Exponential, CartesianClosed; TypeTheory FreeSCwF; Hierarchy List;
    HoTT Basics, Types, Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import List.
From Quince.Categories Require Import Category BinProduct Terminal Exponential CartesianClosed.
From Quince.TypeTheory Require Import FreeSCwF.
From Quince.Logic Require Import ProductLambda ProductLambdaSubst ProductConversion
  ProductLambdaQuot.

Section TermModel.

  Context {B : HSet}.

  Local Notation T := (ptype_hset B).
  Local Notation Tm := (ptm B).
  Local Notation one A := (cons A nil).

  (** * 1. Substituting for the one variable *)

  (** [x ↦ u], from the context [A] to [Γ]. *)
  Definition psub1 {Γ : list T} {A : T} (u : Tm Γ A) : PSub (one A) Γ
    := fun A' v => match v with
                   | inl v => match v with end
                   | inr e => transport (Tm Γ) e u
                   end.

  (** [t[u/x]]. *)
  Definition psubst1 {Γ : list T} {A A' : T} (t : Tm (one A) A') (u : Tm Γ A) : Tm Γ A'
    := psubst t (psub1 u).

  Example psubst1_pzero {Γ : list T} {A : T} (u : Tm Γ A) : psubst1 pzero u = u := idpath.

  Lemma psubst1_var {A A' : T} (t : Tm (one A) A') : psubst1 t pzero = t.
  Proof.
    refine (_ @ psubst_pvar t). apply psubst_ext. intros A0 [[] | e]. destruct e. reflexivity.
  Qed.

  Lemma psubst1_psubst1 {Γ : list T} {A A' A'' : T} (t : Tm (one A') A'')
    (g : Tm (one A) A') (f : Tm Γ A)
    : psubst1 (psubst1 t g) f = psubst1 t (psubst1 g f).
  Proof.
    refine (psubst_psubst _ _ _ @ _). apply psubst_ext. intros A0 [[] | e].
    destruct e. reflexivity.
  Qed.

  Lemma pconv_psubst1 {Γ : list T} {A A' : T} {t t' : Tm (one A) A'} {u u' : Tm Γ A}
    (ht : pconv t t') (hu : pconv u u')
    : pconv (psubst1 t u) (psubst1 t' u').
  Proof.
    apply (pconv_subst2 ht). intros A0 [[] | e]. destruct e. exact hu.
  Qed.

  (** [t[u/x]] on classes. *)
  Definition pqsubst1 {Γ : list T} {A A' : T} (t : pqtm B (one A) A') (u : pqtm B Γ A)
    : pqtm B Γ A'.
  Proof.
    revert t. srefine (Quotient_rec _ _ (fun t => _) _).
    - exact (Quotient_rec _ _ (fun u => pqcl (psubst1 t u))
               (fun u u' h => pqcl_conv (pconv_psubst1 (pc_refl t) h)) u).
    - intros t t' h. revert u. srapply Quotient_ind_hprop. intro u.
      exact (pqcl_conv (pconv_psubst1 h (pc_refl u))).
  Defined. (* computes: [pqsubst1_pqcl] *)

  Example pqsubst1_pqcl {Γ : list T} {A A' : T} (t : Tm (one A) A') (u : Tm Γ A)
    : pqsubst1 (pqcl t) (pqcl u) = pqcl (psubst1 t u)
    := idpath.

  (** * 2. The term model *)

  #[local] Instance pterm_hom : Hom T := fun A A' => pqtm B (one A) A'.
  #[local] Instance pterm_id : CatId T := fun A => pqcl pzero.
  #[local] Instance pterm_comp : CatComp T := fun A A' A'' f g => pqsubst1 g f.

  #[local] Instance pterm_isprecategory : IsPreCategory T.
  Proof.
    snapply Build_IsPreCategory.
    - intros A A'. unfold hom, pterm_hom. exact _.
    - intros A A' f. revert f. srapply Quotient_ind_hprop. intro f.
      exact (ap pqcl (psubst1_var f)).
    - intros A A' f. revert f. srapply Quotient_ind_hprop. intro f. reflexivity.
    - intros A A' A'' A''' f g h.
      revert f. srapply Quotient_ind_hprop. intro f.
      revert g. srapply Quotient_ind_hprop. intro g.
      revert h. srapply Quotient_ind_hprop. intro h.
      exact (ap pqcl (psubst1_psubst1 h g f)).
  Qed.

  (** The term model [C_λ] (A–T Definition 102, Proposition 103). *)
  Definition pterm_cat : PreCategory := Build_PreCategory T _ _ _ _.

  Example pterm_cat_comp {A A' A'' : T} (f : Tm (one A) A') (g : Tm (one A') A'')
    : @cat_comp pterm_cat _ _ A A' A'' (pqcl f) (pqcl g) = pqcl (psubst1 g f)
    := idpath.

  (** * 3. Terminal object and products *)

  Definition isterminal_pterm : IsTerminal (C := pterm_cat) punit
    := fun A => contr_pqtm_unit (one A).

  Example pterm_bang (A : T) : @center _ (isterminal_pterm A) = pqstar := idpath.

  Definition pterm_pr1 (A A' : T) : @hom pterm_cat _ (pprod A A') A := pqcl (pfst pzero).
  Definition pterm_pr2 (A A' : T) : @hom pterm_cat _ (pprod A A') A' := pqcl (psnd pzero).

  Lemma pterm_comp_pr1 {c A A' : T} (h : @hom pterm_cat _ c (pprod A A'))
    : cat_comp h (pterm_pr1 A A') = pqfst h.
  Proof. revert h. srapply Quotient_ind_hprop. intro h. reflexivity. Qed.

  Lemma pterm_comp_pr2 {c A A' : T} (h : @hom pterm_cat _ c (pprod A A'))
    : cat_comp h (pterm_pr2 A A') = pqsnd h.
  Proof. revert h. srapply Quotient_ind_hprop. intro h. reflexivity. Qed.

  Lemma pterm_pair_unique {c A A' : T} (f : @hom pterm_cat _ c A) (g : @hom pterm_cat _ c A')
    (h : @hom pterm_cat _ c (pprod A A'))
    (e : prod (cat_comp h (pterm_pr1 A A') = f) (cat_comp h (pterm_pr2 A A') = g))
    : pqpair f g = h.
  Proof.
    destruct e as [e1 e2]. destruct e1, e2.
    rewrite pterm_comp_pr1, pterm_comp_pr2. exact (pqpair_eta h).
  Qed.

  Definition isbinproduct_pterm (A A' : T)
    : IsBinProduct (C := pterm_cat) (p := pprod A A') (pterm_pr1 A A') (pterm_pr2 A A').
  Proof.
    intros c f g. srefine (Build_Contr _ (pqpair f g; (_, _)) _).
    - exact (pterm_comp_pr1 _ @ pqfst_beta f g).
    - exact (pterm_comp_pr2 _ @ pqsnd_beta f g).
    - intros [h e]. apply path_sigma_hprop. exact (pterm_pair_unique f g h e).
  Defined. (* data: [bp_pair] computes to [pqpair] *)

  Definition pterm_prods : BinProducts pterm_cat
    := fun A A' => Build_BinProduct pterm_cat A A' (pprod A A') _ _ (isbinproduct_pterm A A').

  Example pterm_pair {c A A' : T} (f : Tm (one c) A) (g : Tm (one c) A')
    : bp_pair (pterm_prods A A') (pqcl f) (pqcl g) = pqcl (ppair f g)
    := idpath.

  (** * 4. Exponentials *)

  Definition pterm_eval (A A' : T) : @hom pterm_cat _ (prod_ob pterm_prods (parr A A') A) A'
    := pqcl (papp (pfst pzero) (psnd pzero)).

  Example pterm_eval_pqcl {c A A' : T} (h : Tm (one c) (pprod (parr A A') A))
    : cat_comp (b := pprod (parr A A') A) (pqcl h) (pterm_eval A A')
      = pqcl (papp (pfst h) (psnd h))
    := idpath.

  (** [Λ(f) = λy. f[⟨x, y⟩/z]]. *)
  Definition pterm_curry {c A A' : T} (f : @hom pterm_cat _ (prod_ob pterm_prods c A) A')
    : @hom pterm_cat _ c (parr A A')
    := pqlam (pqsubst1 f (pqcl (ppair (pwk pzero) pzero))).

  Lemma pterm_curry_beta {c A A' : T} (f : @hom pterm_cat _ (prod_ob pterm_prods c A) A')
    : cat_comp (bp_map pterm_prods (pterm_curry f) (cat_id A)) (pterm_eval A A') = f.
  Proof.
    revert f. srapply Quotient_ind_hprop. intro f. apply pqcl_conv. cbn.
    (* [(π₁⟨Λf[π₁z], π₂z⟩) (π₂⟨…⟩) ∼ (λy. f[⟨π₁z, y⟩]) (π₂z) ∼ f[⟨π₁z, π₂z⟩] ∼ f] *)
    refine (pc_trans (pc_app (pc_fst_beta _ _) (pc_snd_beta _ _)) _).
    refine (pc_trans (pc_beta _ _) _).
    unfold pinst, psubst1. rewrite !psubst_psubst.
    refine (pc_trans (pconv_subst_pointwise f _ (psub1 pzero) _) (pconv_path (psubst1_var f))).
    intros A0 [[] | e]. destruct e. cbn. exact (pc_pair_eta _).
  Qed.

  Lemma pterm_curry_eta {c A A' : T} (h : @hom pterm_cat _ c (parr A A'))
    : pterm_curry (cat_comp (bp_map pterm_prods h (cat_id A)) (pterm_eval A A')) = h.
  Proof.
    revert h. srapply Quotient_ind_hprop. intro h. apply pqcl_conv. cbn.
    (* [λy. (h[π₁⟨x, y⟩]) (π₂⟨x, y⟩) ∼ λy. (↑h) y ∼ h] *)
    refine (pc_trans _ (pc_eta h)). apply pc_lam. unfold psubst1. cbn.
    apply pc_app.
    - refine (pc_trans (pc_fst_beta _ _) _). rewrite psubst_psubst. unfold pwk.
      rewrite pren_as_psubst.
      apply pconv_subst_pointwise. intros A0 [[] | e]. destruct e. cbn. exact (pc_fst_beta _ _).
    - exact (pc_trans (pc_snd_beta _ _) (pc_snd_beta _ _)).
  Qed.

  Definition isexponential_pterm (A A' : T)
    : IsExponential pterm_prods (pterm_eval A A').
  Proof.
    intros c f. srefine (Build_Contr _ (pterm_curry f; pterm_curry_beta f) _).
    intros [h e]. apply path_sigma_hprop. exact (ap pterm_curry e^ @ pterm_curry_eta h).
  Defined. (* data: [exp_lam] computes to [pterm_curry] *)

  Definition pterm_exps : Exponentials pterm_prods
    := fun A A' => Build_Exponential pterm_prods A A' (parr A A') _
                     (isexponential_pterm A A').

  Example pterm_lam {c A A' : T} (f : Tm (one (pprod c A)) A')
    : exp_lam (pterm_exps A A') (c := c) (pqcl f)
      = pqcl (plam (psubst1 f (ppair (pwk pzero) pzero)))
    := idpath.

  (** The term model is cartesian closed (A–T Propositions 104, 105). *)
  Definition pterm_ccc : CartesianClosed pterm_cat
    := Build_CartesianClosed pterm_cat punit isterminal_pterm pterm_prods pterm_exps.

  Example pterm_ccc_exp (A A' : T) : exp_ob (ccc_exps _ pterm_ccc A A') = parr A A'
    := idpath.

End TermModel.
