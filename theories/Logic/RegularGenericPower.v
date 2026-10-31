(** The powers [X^n] of [Logic/FinitePowers], for [X = {x | ⊤}], in
    any regular structure on the syntactic category R(T), compared
    with [{x̄ | ⊤}]. A regular structure [R] on R(T) chooses a
    terminal object and pullbacks, so its powers [fpow] of [{x | ⊤}]
    are objects that R(T) need not present as formulas. The
    comparison [rt_cmp n : {x̄ | ⊤} -> X^n] is the tuple of the
    variables [rt_var x] of [Logic/RegularTuples], so that its
    projections are the variables ([rt_cmp_proj]); it is an iso
    ([isiso_rt_cmp], [rt_pow_iso]), by induction on [n]: [{· | ⊤}]
    and [R]'s terminal object are both terminal, and a morphism
    between binary products that is an iso on one factor and the
    identity on the other is an iso ([isiso_binproduct_map]); a
    chosen pullback over the terminal object is a product
    ([isbinproduct_pbprod]).

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 6, p. 29:
    [X̄^(U) = X₁^(U) × ... × Xₙ^(U)]. Butz chooses the products in
    R(T) as formulas; here R(T) has its pullbacks only merely
    ([Logic/RegularSynRegular]), so the generic model is built over
    any choice of them, through this comparison.

    Contents:
    1. Products and isos
    2. The comparison in R(T)
    3. Examples

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, RegularCalculus, Subobject,
    SubobjectPullback, RegularCategory, FinitePowers, RegularSynCat, RegularTerminal,
    RegularTuples; Categories Category, BinProduct, Iso, Terminal;
    Hierarchy FinSets; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.Categories Require Import Category BinProduct Iso Terminal.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus Subobject SubobjectPullback RegularCategory
  FinitePowers RegularSynCat RegularTerminal RegularTuples.

(** * 1. Products and isos *)

(** The chosen pullback of the morphisms to the terminal object is a
    product. *)
Definition isbinproduct_pbprod {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  (a b : C)
  : IsBinProduct (pbpr1 tz PB (a := a) (b := b)) (pbpr2 tz PB).
Proof.
  intros c f g.
  refine (Build_Contr _ (pbpair tz PB f g; (pbpair_pr1 tz PB f g, pbpair_pr2 tz PB f g)) _).
  intros [h [e1 e2]]. apply path_sigma_hprop. cbn.
  apply pbprod_hom_unique; [exact (pbpair_pr1 tz PB f g @ e1^) | exact (pbpair_pr2 tz PB f g @ e2^)].
Defined. (* data: the pairing *)

Definition pbprod_binproduct {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  (a b : C) : BinProduct a b
  := Build_BinProduct C a b (pbprod_ob tz PB a b) _ _ (isbinproduct_pbprod tz PB a b).

(** A morphism of products that is an iso [α] on the first factor and
    the identity on the second is an iso. *)
Definition isiso_binproduct_map {C : PreCategory} {a a' b : C} (P : BinProduct a b)
  (Q : BinProduct a' b) (α : hom a a') (I : IsIso α) (h : hom (bp_ob P) (bp_ob Q))
  (e1 : cat_comp h (bp_pr1 Q) = cat_comp (bp_pr1 P) α) (e2 : cat_comp h (bp_pr2 Q) = bp_pr2 P)
  : IsIso h.
Proof.
  pose (k := bp_pair P (cat_comp (bp_pr1 Q) (iso_inv I)) (bp_pr2 Q)).
  srefine (Build_IsIso C _ _ h k _ _).
  - apply (bp_unique P).
    + refine (assoc' _ _ _ @ ap (cat_comp h) (bp_pair_pr1 P _ _) @ assoc _ _ _
              @ ap (fun w => cat_comp w _) e1 @ assoc' _ _ _ @ ap (cat_comp _) (iso_sect I)
              @ id_right _ @ (id_left _)^).
    + exact (assoc' _ _ _ @ ap (cat_comp h) (bp_pair_pr2 P _ _) @ e2 @ (id_left _)^).
  - apply (bp_unique Q).
    + refine (assoc' _ _ _ @ ap (cat_comp k) e1 @ assoc _ _ _
              @ ap (fun w => cat_comp w α) (bp_pair_pr1 P _ _) @ assoc' _ _ _
              @ ap (cat_comp _) (iso_retr I) @ id_right _ @ (id_left _)^).
    + exact (assoc' _ _ _ @ ap (cat_comp k) e2 @ bp_pair_pr2 P _ _ @ (id_left _)^).
Defined. (* data: the inverse *)

(** * 2. The comparison in R(T) *)

Section Comparison.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext} (R : IsRegular (rt_cat T)).

  Local Notation tz := (reg_isterminal R).
  Local Notation PB := (reg_pullbacks R).
  Local Notation X := (rt_pow (Sg := Sg) 1).

  (** The tuple of the variables. *)
  Definition rt_cmp (n : nat) : hom (A := rt_cat T) (rt_pow n) (fpow tz PB X n)
    := ftuple tz PB X (fun x => rt_var T x).

  Lemma rt_cmp_proj {n : nat} (x : Fin n)
    : cat_comp (rt_cmp n) (fpow_proj tz PB X x) = rt_var T x.
  Proof. exact (ftuple_proj tz PB X _ x). Qed.

  Lemma rt_cmp_succ_pr1 (n : nat)
    : cat_comp (rt_cmp (S n)) (pbpr1 tz PB) = cat_comp (A := rt_cat T) (rt_wk T n) (rt_cmp n).
  Proof.
    refine (pbpair_pr1 tz PB _ _ @ _ @ (ftuple_comp tz PB X (rt_wk T n) _)^).
    apply ftuple_ext. intro x. exact (rt_wk_var T x)^.
  Qed.

  Lemma rt_cmp_succ_pr2 (n : nat)
    : cat_comp (rt_cmp (S n)) (pbpr2 tz PB) = rt_var T (inr tt : Fin (S n)).
  Proof. exact (pbpair_pr2 tz PB _ _). Qed.

  Definition isiso_rt_cmp (n : nat) : IsIso (rt_cmp n).
  Proof.
    induction n as [|n IH].
    - exact (Build_IsIso (rt_cat T) _ _ _ (@center _ (isterminal_rt_top T _))
               (@path_contr _ (isterminal_rt_top T _) _ _) (@path_contr _ (tz _) _ _)).
    - exact (isiso_binproduct_map (rt_pow_binproduct T n) (pbprod_binproduct tz PB _ X)
               (rt_cmp n) IH (rt_cmp (S n)) (rt_cmp_succ_pr1 n) (rt_cmp_succ_pr2 n)).
  Defined. (* data: the inverse, which the generic structure uses *)

  Definition rt_pow_iso (n : nat) : Iso (C := rt_cat T) (rt_pow n) (fpow tz PB X n)
    := Build_Iso (rt_cat T) _ _ (rt_cmp n) (isiso_rt_cmp n).

  (** The inverse followed by a variable is the projection. *)
  Lemma rt_cmp_inv_var {n : nat} (x : Fin n)
    : cat_comp (iso_inv (isiso_rt_cmp n)) (rt_var T x) = fpow_proj tz PB X x.
  Proof.
    refine (ap (cat_comp _) (rt_cmp_proj x)^ @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w _) (iso_retr (isiso_rt_cmp n)) @ id_left _).
  Qed.

End Comparison.

(** * 3. Examples *)

(** With no variables the comparison is the morphism to the terminal
    object. *)
Example rt_cmp_zero {Sg : FolSig} `{Funext} (T : RegTheory Sg) (R : IsRegular (rt_cat T))
  : rt_cmp T R 0 = term_mor (reg_isterminal R) (rt_pow 0) := idpath.

(** With one variable it pairs the morphism to the terminal object with
    the variable. *)
Example rt_cmp_one {Sg : FolSig} `{Funext} (T : RegTheory Sg) (R : IsRegular (rt_cat T))
  : rt_cmp T R 1
    = pbpair (reg_isterminal R) (reg_pullbacks R) (term_mor (reg_isterminal R) (rt_pow 1))
        (rt_var T (inr tt : Fin 1))
  := idpath.

(** In sets, the chosen product's pairing is the pullback's lift. *)
Example pbprod_binproduct_pair `{Funext} {A B D : HSet} (f : D -> A) (g : D -> B)
  : bp_pair (pbprod_binproduct (C := hset_precategory) isterminal_unit hset_pullbacks A B) f g
    = pbpair (C := hset_precategory) isterminal_unit hset_pullbacks f g
  := idpath.
