(** The glued category over sets is cartesian closed. Let [S] have
    binary products [PS] and exponentials [ES], and let
    [F : S -> Set] preserve the products ([GlueProducts]). The
    exponential of [(X, Γ, x)] and [(Y, Δ, y)] in the glued category of
    [Glue] lies over [Γ ⇒ Δ]: its set pairs an element [e] of
    [F (Γ ⇒ Δ)] with a map [g : X -> Y] lying over it, that is with
    [y (g a) = F ev (e, x a)] for every [a] ([glue_exp_set]), a
    pullback of sets. Evaluation applies [g]. With a terminal object of
    [S], the glued category is cartesian closed
    ([glue_cartesian_closed]).

    Original, after Fiore, "Semantic analysis of normalisation by
    evaluation for typed lambda calculus", PPDP 2002, author's copy,
    section II.2, page 7: the exponential [(R, r, A ⇒ B)], [R] the
    pullback of [Q^P] and [⟨ς⟩(A ⇒ B)] over [⟨ς⟩(B)^P]; and
    Proposition 6, page 8: for [C] small and [S] cartesian closed, the
    glueing category is cartesian closed. Here [C] has one object, so
    presheaves are sets, and [F] need only preserve binary products.

    Contents:
    1. The exponential object
    2. Evaluation
    3. Currying
    4. Cartesian closure

    Layer: Categories.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Comma Exponential
  CartesianClosed Glue GlueProducts.

Section GlueExponential.

  Context `{Funext} {S : PreCategory} (F : Functor S hset_precategory) (PS : BinProducts S)
    (hF : PreservesBinProducts F PS) (ES : Exponentials PS).

  Local Notation G := (glue_cat F).
  Local Notation PG := (glue_binproducts F PS hF).
  Local Notation fpair := (fpair F PS hF).
  Local Notation E a b := (exp_ob (ES a b)).
  Local Notation ev a b := (exp_eval (ES a b)).

  (** * 1. The exponential object *)

  (** Elements of [F (Γ ⇒ Δ)] with a map lying over them. *)
  Definition glue_exp_set (A B : G) : HSet
    := Build_HSet {e : F (E A.2.1 B.2.1)
                   & {g : A.1 -> B.1
                      & forall a : A.1,
                          B.2.2 (g a) = fmor F (ev A.2.1 B.2.1) (fpair _ _ (e, A.2.2 a))}}.

  Definition glue_exp (A B : G) : G := (glue_exp_set A B; (E A.2.1 B.2.1; pr1)).

  Example glue_forget_exp (A B : G) : glue_forget F (glue_exp A B) = E A.2.1 B.2.1 := idpath.

  (** Elements of [glue_exp_set] are equal when their element and map are. *)
  Lemma path_glue_exp_set {A B : G} (z z' : glue_exp_set A B)
    : z.1 = z'.1 -> z.2.1 = z'.2.1 -> z = z'.
  Proof.
    destruct z as [e [g p]], z' as [e' [g' p']]. cbn. intros r q. destruct r, q.
    apply ap, ap. apply path_ishprop.
  Qed.

  (** * 2. Evaluation *)

  Definition glue_eval (A B : G) : hom (prod_ob PG (glue_exp A B) A) B
    := ((fun p => (fst p).2.1 (snd p), ev A.2.1 B.2.1);
        path_forall _ _ (fun p : glue_exp_set A B * A.1 => (fst p).2.2 (snd p))).

  Example glue_eval_set (A B : G) (z : glue_exp_set A B) (a : A.1)
    : fst (glue_eval A B).1 (z, a) = z.2.1 a := idpath.

  (** * 3. Currying *)

  Section Curry.

    Context {A B C : G} (f : hom (prod_ob PG C A) B).

    Local Notation lam := (exp_lam (ES A.2.1 B.2.1) (snd f.1)).

    (** The element over [c] of the transpose. *)
    Lemma glue_curry_over (c : C.1) (a : A.1)
      : B.2.2 (fst f.1 (c, a))
        = fmor F (ev A.2.1 B.2.1) (fpair _ _ (fmor F lam (C.2.2 c), A.2.2 a)).
    Proof.
      refine (ap10 f.2 (c, a) @ _). cbn.
      refine (ap (fun w => fmor F w _) (exp_beta (ES A.2.1 B.2.1) (snd f.1))^ @ _).
      refine (ap10 (fmor_comp F _ _) _ @ ap (fmor F _) (fpair_map F PS hF _ _ _ _) @ _).
      exact (ap (fun v => fmor F _ (fpair _ _ (_, v))) (ap10 (fmor_id F A.2.1) _)).
    Qed.

    Definition glue_curry : hom C (glue_exp A B)
      := (((fun c => (fmor F lam (C.2.2 c); (fun a => fst f.1 (c, a); glue_curry_over c))), lam);
          idpath).

    Example glue_curry_set (c : C.1) (a : A.1) : (fst glue_curry.1 c).2.1 a = fst f.1 (c, a)
      := idpath.

    Lemma glue_curry_beta : cat_comp (bp_map PG glue_curry (cat_id A)) (glue_eval A B) = f.
    Proof.
      apply path_comma_mor. apply path_prod'.
      - apply path_forall. intros [c a]. reflexivity.
      - exact (exp_beta (ES A.2.1 B.2.1) (snd f.1)).
    Qed.

    Lemma glue_curry_unique (h : hom C (glue_exp A B))
      (e : cat_comp (bp_map PG h (cat_id A)) (glue_eval A B) = f)
      : h = glue_curry.
    Proof.
      pose proof (exp_unique (ES A.2.1 B.2.1) (snd h.1) (snd f.1) (ap (fun m => snd m.1) e)) as r.
      pose proof (ap10 (ap (fun m => fst m.1) e)) as q. cbn in q.
      apply path_comma_mor. apply path_prod'; [|exact r].
      apply path_forall. intro c. apply path_glue_exp_set.
      - exact (ap10 h.2 c @ ap (fun w => fmor F w (C.2.2 c)) r).
      - apply path_forall. intro a. exact (q (c, a)).
    Qed.

  End Curry.

  Lemma isexponential_glue (A B : G) : IsExponential PG (glue_eval A B).
  Proof.
    intros C f. snapply Build_Contr.
    - exact (glue_curry f; glue_curry_beta f).
    - intros [h e]. apply path_sigma_hprop. exact (glue_curry_unique f h e)^.
  Defined. (* data: the exponential, whose transpose [glue_curry] computes *)

  Definition glue_exponentials : Exponentials PG
    := fun A B => Build_Exponential PG A B (glue_exp A B) (glue_eval A B) (isexponential_glue A B).

  Example glue_exp_lam {A B C : G} (f : hom (prod_ob PG C A) B)
    : exp_lam (glue_exponentials A B) f = glue_curry f := idpath.

End GlueExponential.

(** * 4. Cartesian closure *)

(** Gluing a cartesian closed [S] along a functor to sets that
    preserves its products. *)
Definition glue_cartesian_closed `{Funext} {S : PreCategory} (CS : CartesianClosed S)
  (F : Functor S hset_precategory) (hF : PreservesBinProducts F (ccc_prods S CS))
  : CartesianClosed (glue_cat F)
  := Build_CartesianClosed (glue_cat F) (glue_terminal F (ccc_terminal S CS))
       (isterminal_glue F _ (ccc_isterminal S CS)) (glue_binproducts F _ hF)
       (glue_exponentials F _ hF (ccc_exps S CS)).

Example glue_cartesian_closed_terminal `{Funext} {S : PreCategory} (CS : CartesianClosed S)
  (F : Functor S hset_precategory) (hF : PreservesBinProducts F (ccc_prods S CS))
  : glue_forget F (ccc_terminal _ (glue_cartesian_closed CS F hF)) = ccc_terminal S CS
  := idpath.
