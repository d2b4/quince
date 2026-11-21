(** Artin gluing. For a functor [F : S -> M], the glued category is
    the comma category [(id_M ↓ F)] of [Comma]: an object is an object
    [X] of [M], an object [Γ] of [S] and a morphism [X -> F Γ]; a
    morphism is a pair of morphisms making the square commute. It
    forgets to [S] ([glue_forget]), and a terminal object [t] of [S]
    gives the terminal object [(F t, t, id)] ([isterminal_glue]).

    Original, after Fiore, "Semantic analysis of normalisation by
    evaluation for typed lambda calculus", PPDP 2002, author's copy,
    section II.2, page 7: the glueing of presheaves [Set^{C^op}] along
    a functor [S -> Set^{C^op}] is the comma category, with terminal
    object [(1, t, 1)] for a functor preserving limits. Here [M] and
    [F] are any, and [(F t, t, id)] is terminal without preservation.

    Contents:
    1. The glued category
    2. The terminal object

    Layer: Categories.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Comma Terminal.

Section Glue.

  Context {S M : PreCategory} (F : Functor S M).

  (** * 1. The glued category *)

  Definition glue_cat : PreCategory := comma (functor_identity M) F.

  Definition glue_forget : Functor glue_cat S := comma_pr2 (functor_identity M) F.

  Example glue_forget_ob (z : glue_cat) : glue_forget z = z.2.1 := idpath.

  (** * 2. The terminal object *)

  (** Over a terminal [t] of [S], the identity of [F t]. *)
  Definition glue_terminal (t : S) : glue_cat := (F t; (t; cat_id (F t))).

  Example glue_forget_terminal (t : S) : glue_forget (glue_terminal t) = t := idpath.

  (** The morphism to it from [(X, Γ, x)] is [x] followed by [F] of
      the morphism [Γ -> t]. *)
  Lemma isterminal_glue (t : S) (ht : IsTerminal t) : IsTerminal (glue_terminal t).
  Proof.
    intro z. destruct z as [X [G x]].
    snapply Build_Contr.
    - refine ((cat_comp x (fmor F (@center _ (ht G))), @center _ (ht G)); _). exact (id_right _).
    - intro m. apply path_comma_mor. destruct m as [[f s] e].
      apply path_prod'; cbn.
      + exact (ap (fun w => cat_comp x (fmor F w)) (contr s) @ e^ @ id_right f).
      + exact (contr s).
  Qed.

End Glue.
