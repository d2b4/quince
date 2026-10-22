(** The cartesian monoidal structure: binary products and a terminal
    object make a wild 1-category with equivalences symmetric monoidal.
    The pentagon and the hexagon are maps into iterated products, so
    each holds once its components agree; a local tactic, [chase],
    brackets both sides of a component to the right and applies the
    projection laws of the associator, the bifunctor's actions, the
    pairing and the braiding until both sides are the same projection.
    Section 7's wild categories (e2b).

    Composition is diagrammatic, as in [WildCore].

    Re-proved from Coq-HoTT WildCat.Products ([pentagon_binprod],
    [hexagon_identity], here [hexagon_binprod], [ismonoidal_cat_binprod],
    [issymmetricmonoidal_cat_binprod]; the module names no author).
    Coq-HoTT proves the pentagon and the hexagon by about a hundred
    lines of hand-written rewriting; here each is one call of [chase]
    per component.

    Contents:
    1. A tactic for maps into products
    2. The pentagon, the hexagon and the monoidal structures
    3. Examples

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildStrong,
    WildInitialTerminal, WildEquiv, WildEquivInstances, WildBifunctor,
    WildBifunctorCompose, WildNatTrans, WildNatEquiv, WildMonoidal,
    WildBraiding, WildTwist, WildTwistMonoidal, WildProducts,
    WildBinProducts, WildBinProductsFunctor, WildBinProductsSym,
    WildBinProductsAssoc, WildUniverse; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildStrong WildInitialTerminal WildEquiv
  WildEquivInstances WildBifunctor WildBifunctorCompose WildNatTrans WildNatEquiv WildMonoidal
  WildBraiding WildTwist WildTwistMonoidal WildProducts WildBinProducts WildBinProductsFunctor
  WildBinProductsSym WildBinProductsAssoc WildUniverse.

Local Open Scope wild_scope.

(** * 1. A tactic for maps into products *)

(** A 2-cell from a composite to its right-bracketed form. *)
Local Ltac rassoc t :=
  lazymatch t with
  | cat_comp (cat_comp ?f ?g) ?h =>
      let cell__ := rassoc (cat_comp f (cat_comp g h)) in
      uconstr:(cat_assoc_opp f g h $@ cell__)
  | cat_comp ?f ?g => let cell__ := rassoc g in uconstr:(f $@L cell__)
  | _ => uconstr:(cat_id t)
  end.

Local Ltac rassoc_goal :=
  lazymatch goal with
  | |- hom ?L ?R => let l__ := rassoc L in let r__ := rassoc R in refine (l__ $@ _ $@ r__^$)
  end.

(** A law [u ; p $== q] applied at the head of [u ; (p ; r)], and a law
    [u ; (p1 ; p2) $== q] at the head of [u ; (p1 ; (p2 ; r))]. *)
Section Tails.
  Context {A : Type} `{Is1Cat A}.

  Local Definition tail1 {a b c d : A} {u : hom a b} {p : hom b c} {q : hom a c}
    (L : cat_comp u p $== q) (r : hom c d)
    : cat_comp u (cat_comp p r) $== cat_comp q r
    := cat_assoc _ _ _ $@ (L $@R r).

  Local Definition tail2 {a b c d e : A} {u : hom a b} {p1 : hom b c} {p2 : hom c d} {q : hom a d}
    (L : cat_comp u (cat_comp p1 p2) $== q) (r : hom d e)
    : cat_comp u (cat_comp p1 (cat_comp p2 r)) $== cat_comp q r
    := (u $@L cat_assoc p1 p2 r) $@ tail1 L r.
End Tails.

(** One step of a projection law at the first place it applies in a
    right-bracketed composite, found by matching, not unification. *)
Local Ltac redex t :=
  match t with
  | cat_comp (cate_fun (wild_associator ?x ?y ?z)) (cat_comp cat_pr1 (cat_comp cat_pr1 ?r)) =>
      uconstr:(tail2 (cat_pr1_pr1_associator_binprod x y z) r)
  | cat_comp (cate_fun (wild_associator ?x ?y ?z)) (cat_comp cat_pr1 cat_pr1) =>
      uconstr:(cat_pr1_pr1_associator_binprod x y z)
  | cat_comp (cate_fun (wild_associator ?x ?y ?z)) (cat_comp cat_pr1 (cat_comp cat_pr2 ?r)) =>
      uconstr:(tail2 (cat_pr2_pr1_associator_binprod x y z) r)
  | cat_comp (cate_fun (wild_associator ?x ?y ?z)) (cat_comp cat_pr1 cat_pr2) =>
      uconstr:(cat_pr2_pr1_associator_binprod x y z)
  | cat_comp (cate_fun (wild_associator ?x ?y ?z)) (cat_comp cat_pr2 ?r) =>
      uconstr:(tail1 (cat_pr2_associator_binprod x y z) r)
  | cat_comp (cate_fun (wild_associator ?x ?y ?z)) cat_pr2 =>
      uconstr:(cat_pr2_associator_binprod x y z)
  | cat_comp (fmap01 _ ?a ?g) (cat_comp cat_pr1 ?r) =>
      uconstr:(tail1 (cat_pr1_fmap01_binprod a g) r)
  | cat_comp (fmap01 _ ?a ?g) cat_pr1 => uconstr:(cat_pr1_fmap01_binprod a g)
  | cat_comp (fmap01 _ ?a ?g) (cat_comp cat_pr2 ?r) =>
      uconstr:(tail1 (cat_pr2_fmap01_binprod a g) r)
  | cat_comp (fmap01 _ ?a ?g) cat_pr2 => uconstr:(cat_pr2_fmap01_binprod a g)
  | cat_comp (fmap10 _ ?f ?a) (cat_comp cat_pr1 ?r) =>
      uconstr:(tail1 (cat_pr1_fmap10_binprod f a) r)
  | cat_comp (fmap10 _ ?f ?a) cat_pr1 => uconstr:(cat_pr1_fmap10_binprod f a)
  | cat_comp (fmap10 _ ?f ?a) (cat_comp cat_pr2 ?r) =>
      uconstr:(tail1 (cat_pr2_fmap10_binprod f a) r)
  | cat_comp (fmap10 _ ?f ?a) cat_pr2 => uconstr:(cat_pr2_fmap10_binprod f a)
  | cat_comp (cat_binprod_corec ?f ?g) (cat_comp cat_pr1 ?r) =>
      uconstr:(tail1 (cat_binprod_beta_pr1 f g) r)
  | cat_comp (cat_binprod_corec ?f ?g) cat_pr1 => uconstr:(cat_binprod_beta_pr1 f g)
  | cat_comp (cat_binprod_corec ?f ?g) (cat_comp cat_pr2 ?r) =>
      uconstr:(tail1 (cat_binprod_beta_pr2 f g) r)
  | cat_comp (cat_binprod_corec ?f ?g) cat_pr2 => uconstr:(cat_binprod_beta_pr2 f g)
  | cat_comp (braid _ _) (cat_comp cat_pr1 ?r) => uconstr:(tail1 (cat_binprod_beta_pr1 _ _) r)
  | cat_comp (braid _ _) cat_pr1 => uconstr:(cat_binprod_beta_pr1 _ _)
  | cat_comp (braid _ _) (cat_comp cat_pr2 ?r) => uconstr:(tail1 (cat_binprod_beta_pr2 _ _) r)
  | cat_comp (braid _ _) cat_pr2 => uconstr:(cat_binprod_beta_pr2 _ _)
  | cat_comp ?f ?g => let cell__ := redex g in uconstr:(f $@L cell__)
  end.

(** Rewrite with the projection laws on one side until none applies. *)
Local Ltac lsimp :=
  repeat (lazymatch goal with |- hom ?L _ => let cell__ := redex L in refine (cell__ $@ _) end;
          rassoc_goal).

Local Ltac rsimp :=
  repeat (lazymatch goal with |- hom _ ?R => let cell__ := redex R in refine (_ $@ cell__^$) end;
          rassoc_goal).

Local Ltac chase := rassoc_goal; lsimp; rsimp; exact (cat_id _).

(** * 2. The pentagon, the hexagon and the monoidal structures *)

Section Monoidal.

  Context {A : Type} `{HasEquivs A} `{!HasBinaryProducts A}.

  Local Notation F := (fun x y : A => cat_binprod x y).

  (** Each side of the pentagon and the hexagon is a map into an
      iterated product, so it is enough that its four or three
      components agree, and [chase] reduces each component to a
      projection. *)
  Definition pentagon_binprod : PentagonIdentity F.
  Proof.
    intros a b c d.
    snapply cat_binprod_eta_pr_xx_x; [ snapply cat_binprod_eta_pr | | ]; chase.
  Defined. (* data: a 2-cell, computed with *)

  Definition hexagon_binprod : HexagonIdentity F.
  Proof.
    intros a b c.
    snapply cat_binprod_eta_pr_xx_x; chase.
  Defined. (* data: a 2-cell, computed with *)

  Context (unit : A) `{!IsWildTerminal unit}.

  Global Instance ismonoidal_cat_binprod : IsMonoidal A F unit
    := Build_IsMonoidal A _ _ _ _ _ _ F unit _ _ _ (left_unitor_binprod unit)
         (right_unitor_binprod unit) (triangle_binprod unit) pentagon_binprod.

  Global Instance issymmetricmonoidal_cat_binprod : IsSymmetricMonoidal A F unit
    := Build_IsSymmetricMonoidal A _ _ _ _ _ _ F unit _ _ hexagon_binprod.

End Monoidal.

(** * 3. Examples *)

Example ismonoidal_cat_binprod_associator {A : Type} `{HasEquivs A} `{!HasBinaryProducts A}
  (unit : A) `{!IsWildTerminal unit}
  : @cat_tensor_associator A _ _ _ _ _ _ _ unit (ismonoidal_cat_binprod unit)
    = associator_cat_binprod.
Proof. reflexivity. Qed.

Example ismonoidal_cat_binprod_left_unitor_type (X : Type) (x : X)
  : (cate_fun (@cat_tensor_left_unitor Type _ _ _ _ _ _ _ Unit
                 (ismonoidal_cat_binprod (A := Type) Unit) X) : Unit * X -> X) (tt, x) = x.
Proof. reflexivity. Qed.
