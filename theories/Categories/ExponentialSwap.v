(** Exponentials on the left factor. [Categories/Exponential] asks of
    an evaluation [e × a -> b] that every [f : c × a -> b] factors as
    [(h × 1) · ev]. UniMath, and the files adapted from it, evaluate on
    [a × e] instead and factor [f : a × c -> b] as [(1 × h) · ev]. The
    swap of factors [⟨π₂, π₁⟩] ([bp_swap]) is its own inverse
    ([bp_swap_swap]) and exchanges [f × g] with [g × f]
    ([bp_map_swap]), so an evaluation with the universal property on
    the left factor, composed with the swap, is an exponential
    ([isexponential_swap]).

    Original.

    Contents:
    1. The swap of factors
    2. Exponentials on the left factor

    Layer: Categories.
    Dependencies: Category, BinProduct, Exponential; Hierarchy
    Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category BinProduct Exponential.

Section ExponentialSwap.

  Context {C : PreCategory} (P : BinProducts C).

  Local Notation prod := (prod_ob P).
  Local Notation pr1 a b := (bp_pr1 (P a b)).
  Local Notation pr2 a b := (bp_pr2 (P a b)).

  (** * 1. The swap of factors *)

  Definition bp_swap (a b : C) : hom (prod a b) (prod b a) := bp_pair (P b a) (pr2 a b) (pr1 a b).

  Example bp_swap_unfold (a b : C) : bp_swap a b = bp_pair (P b a) (pr2 a b) (pr1 a b) := idpath.

  Lemma bp_swap_pr1 (a b : C) : cat_comp (bp_swap a b) (pr1 b a) = pr2 a b.
  Proof. exact (bp_pair_pr1 _ _ _). Qed.

  Lemma bp_swap_pr2 (a b : C) : cat_comp (bp_swap a b) (pr2 b a) = pr1 a b.
  Proof. exact (bp_pair_pr2 _ _ _). Qed.

  Lemma bp_swap_swap (a b : C) : cat_comp (bp_swap a b) (bp_swap b a) = cat_id (prod a b).
  Proof.
    apply (bp_unique (P a b)).
    - exact (assoc' _ _ _ @ ap (cat_comp _) (bp_swap_pr1 b a) @ bp_swap_pr2 a b @ (id_left _)^).
    - exact (assoc' _ _ _ @ ap (cat_comp _) (bp_swap_pr2 b a) @ bp_swap_pr1 a b @ (id_left _)^).
  Qed.

  Lemma bp_map_swap {a a' b b' : C} (f : hom a a') (g : hom b b')
    : cat_comp (bp_map P f g) (bp_swap a' b') = cat_comp (bp_swap a b) (bp_map P g f).
  Proof.
    apply (bp_unique (P b' a')).
    - refine (assoc' _ _ _ @ ap (cat_comp _) (bp_swap_pr1 a' b') @ bp_map_pr2 P f g @ _).
      exact (ap (fun w => cat_comp w g) (bp_swap_pr1 a b)^ @ assoc' _ _ _
             @ ap (cat_comp _) (bp_map_pr1 P g f)^ @ assoc _ _ _).
    - refine (assoc' _ _ _ @ ap (cat_comp _) (bp_swap_pr2 a' b') @ bp_map_pr1 P f g @ _).
      exact (ap (fun w => cat_comp w f) (bp_swap_pr2 a b)^ @ assoc' _ _ _
             @ ap (cat_comp _) (bp_map_pr2 P g f)^ @ assoc _ _ _).
  Qed.

  (** * 2. Exponentials on the left factor *)

  (** The universal property of an evaluation on [a × e]: every
      [f : a × c -> b] is [(1 × h) · ev] for a unique [h]. *)
  Definition IsExponentialLeft {a b e : C} (ev : hom (prod a e) b) : Type
    := forall (c : C) (f : hom (prod a c) b),
       Contr {h : hom c e & cat_comp (bp_map P (cat_id a) h) ev = f}.

  Example isexponentialleft_unfold {a b e : C} (ev : hom (prod a e) b)
    : IsExponentialLeft ev
      = forall (c : C) (f : hom (prod a c) b),
        Contr {h : hom c e & cat_comp (bp_map P (cat_id a) h) ev = f}
    := idpath.

  (** A morphism into the product, precomposed with the swap: the swap
      is its own inverse, so this is an equivalence of hom-sets. *)
  Lemma swap_comp_iff {a b c : C} (f : hom (prod c a) b) (g : hom (prod a c) b)
    : cat_comp (bp_swap c a) g = f <-> g = cat_comp (bp_swap a c) f.
  Proof.
    split; intro p.
    - destruct p.
      exact ((id_left g)^ @ ap (fun w => cat_comp w g) (bp_swap_swap a c)^ @ assoc' _ _ _).
    - destruct p^.
      exact (assoc _ _ _ @ ap (fun w => cat_comp w f) (bp_swap_swap c a) @ id_left f).
  Qed.

  Theorem isexponential_swap {a b e : C} (ev : hom (prod a e) b) (E : IsExponentialLeft ev)
    : IsExponential P (cat_comp (bp_swap e a) ev).
  Proof.
    intros c f.
    (* [(h × 1) · swap · ev = swap · (1 × h) · ev], so the condition on
       [h] is that of [E] at [swap · f]. *)
    pose (q h := assoc _ _ _ @ ap (fun w => cat_comp w ev) (bp_map_swap h (cat_id a))
                 @ assoc' _ _ _ : cat_comp (bp_map P h (cat_id a)) (cat_comp (bp_swap e a) ev)
                                  = cat_comp (bp_swap c a) (cat_comp (bp_map P (cat_id a) h) ev)).
    pose proof (E c (cat_comp (bp_swap a c) f)) as E'.
    exact (contr_equiv' _ (equiv_functor_sigma_id (fun h =>
             equiv_iff_hprop (fun p => q h @ snd (swap_comp_iff _ _) p)
               (fun p => fst (swap_comp_iff _ _) ((q h)^ @ p))))).
  Qed.

End ExponentialSwap.

Arguments bp_swap {C} P a b.
Arguments IsExponentialLeft {C} P {a b e} ev.
