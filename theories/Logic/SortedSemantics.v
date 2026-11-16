(** Butz's interpretation of the many-sorted regular language of
    [Logic/SortedRegularSyntax] in a regular category. A structure ([SortedStructure]) gives each
    sort [X] an object [X^(M)], each constant [c : X] an arrow
    [1 -> X^(M)], each function symbol [f : X₁ × ⋯ × Xₙ -> Y] an arrow
    out of the product of the [Xᵢ^(M)] ([famprod]) and each relation
    symbol a subobject of such a product. A context [Γ], a list of
    variables, is read as the product [ctx_ob Γ] of the objects of
    their sorts, the head of the list as the last factor; a variable is
    read at its first occurrence ([ctx_proj]), so a later occurrence of
    the same variable is a dummy. A term whose variables lie in [Γ] is
    an arrow out of [ctx_ob Γ] ([sinterp_term]), (T1)-(T3), and a
    formula whose free variables lie in [Γ] a subobject of it
    ([sinterp]), (F1)-(F4).

    The renaming lemma and Butz's Lemmas 3.3 and 3.4 are in
    [Logic/SortedSubstitution].

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 3: the
    interpretation of a signature and (T1)-(T3), (F1)-(F4) (p. 13).
    Differences: Butz's contexts are tuples of distinct variables, the
    new variable first; here a context is a list, as in
    [Logic/SortedRegularCalculus], which may repeat a variable, so a
    variable is read at its first occurrence, and the head of the list
    is the last factor of the product. Butz interprets [s = t] as the
    equaliser of [s] and [t]; here it is the pullback of the diagonal
    along their pair, which is that equaliser.

    Contents:
    1. Products of families
    2. Structures
    3. Contexts
    4. Terms and formulas

    Layer: Logic.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List Notations.
From Quince.Categories Require Import Category Terminal.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectImage SubobjectExists
  SubobjectStable RegularCategory FinitePowers ExtensionSquare SortedRegularSyntax
  SortedRegularCalculus.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Products of families *)

Section FamilyProducts.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C).

  (** [A₀ × ⋯ × Aₙ₋₁], the last factor outermost. *)
  Fixpoint famprod {n : nat} : (Fin n -> C) -> C
    := match n with
       | O => fun _ => z
       | S n => fun A => pbprod_ob tz PB (famprod (fun k => A (inl k))) (A (inr tt))
       end.

  Fixpoint famtup {c : C} {n : nat} : forall A : Fin n -> C, (forall k, hom c (A k)) -> hom c (famprod A)
    := match n with
       | O => fun _ _ => term_mor tz c
       | S n => fun A fs => pbpair tz PB (famtup (fun k => A (inl k)) (fun k => fs (inl k)))
                              (fs (inr tt))
       end.

  Lemma famtup_comp {c d : C} (h : hom d c) {n : nat} (A : Fin n -> C) (fs : forall k, hom c (A k))
    : cat_comp h (famtup A fs) = famtup A (fun k => cat_comp h (fs k)).
  Proof.
    induction n as [|n IH]; cbn.
    - exact (term_unique tz _ _).
    - exact (pbpair_comp tz PB _ _ _ @ ap (fun w => pbpair tz PB w _) (IH _ _)).
  Qed.

  Lemma famtup_ext {c : C} {n : nat} (A : Fin n -> C) (fs gs : forall k, hom c (A k))
    (p : forall k, fs k = gs k)
    : famtup A fs = famtup A gs.
  Proof.
    induction n as [|n IH]; cbn.
    - reflexivity.
    - exact (ap011 (pbpair tz PB) (IH _ _ _ (fun k => p (inl k))) (p (inr tt))).
  Qed.

End FamilyProducts.

Example famprod_two {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  (A : Fin 2 -> C)
  : famprod tz PB A
    = pbprod_ob tz PB (pbprod_ob tz PB z (A (inl (inr tt)))) (A (inr tt)) := idpath.

Example famtup_zero {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (c : C)
  (A : Fin 0 -> C) (fs : forall k, hom c (A k))
  : famtup tz PB A fs = term_mor tz c := idpath.

(** * 2. Structures *)

Record SortedStructure {C : PreCategory} (R : IsRegular C) (Sg : SortedSig) := {
  sst_obj : ss_sort Sg -> C ;
  sst_const : forall c : ss_const Sg, hom (reg_terminal R) (sst_obj (ss_const_sort c)) ;
  sst_func : forall f : ss_func Sg,
      hom (famprod (reg_isterminal R) (reg_pullbacks R) (fun k => sst_obj (ss_func_dom f k)))
          (sst_obj (ss_func_cod f)) ;
  sst_rel : forall Rl : ss_rel Sg,
      Subobject (famprod (reg_isterminal R) (reg_pullbacks R) (fun k => sst_obj (ss_rel_dom Rl k))) }.

Arguments Build_SortedStructure {C R Sg} sst_obj sst_const sst_func sst_rel.
Arguments sst_obj {C R Sg} _ X.
Arguments sst_const {C R Sg} _ c.
Arguments sst_func {C R Sg} _ f.
Arguments sst_rel {C R Sg} _ Rl.

(** In sets, the pointed magma signature read on the booleans: the
    constant [true], the operation [andb] and the relation [b = true]. *)
Definition bool_pm_structure `{Funext} : SortedStructure hset_regular pointed_magma_rsig
  := Build_SortedStructure (R := hset_regular) (Sg := pointed_magma_rsig)
       (fun _ => Build_HSet Bool)
       (fun _ _ => true)
       (fun _ w => andb (pbpr2 isterminal_unit hset_pullbacks (pbpr1 isterminal_unit hset_pullbacks w))
                        (pbpr2 isterminal_unit hset_pullbacks w))
       (fun _ => hset_subobject (fun w => pbpr2 isterminal_unit hset_pullbacks w = true)).

Example bool_pm_structure_const `{Funext} : sst_const bool_pm_structure tt tt = true := idpath.

(** * 3. Contexts *)

Section Contexts.

  Context {C : PreCategory} {R : IsRegular C} {Sg : SortedSig} (M : SortedStructure R Sg).

  Local Notation tz := (reg_isterminal R).
  Local Notation PB := (reg_pullbacks R).
  Local Notation Xs := (sst_obj M).

  (** The product of the objects of a context's sorts. *)
  Fixpoint ctx_ob (Γ : SortedCtx Sg) : C
    := match Γ with
       | nil => reg_terminal R
       | x :: Γ => pbprod_ob tz PB (ctx_ob Γ) (Xs (fst x))
       end.

  Definition inlist_tail {x z : SVar Sg} {Γ : SortedCtx Sg} (n : z <> x) (h : InList x (z :: Γ))
    : InList x Γ
    := match h with
       | inl p => Empty_rec (n p)
       | inr h => h
       end.

  (** A variable read at its first occurrence. *)
  Fixpoint ctx_proj (Γ : SortedCtx Sg) (x : SVar Sg)
    : InList x Γ -> hom (ctx_ob Γ) (Xs (fst x))
    := match Γ return InList x Γ -> hom (ctx_ob Γ) (Xs (fst x)) with
       | nil => fun h => Empty_rec h
       | z :: Γ => fun h => match dec_svar z x with
                            | inl p => transport (fun v => hom (ctx_ob (z :: Γ)) (Xs (fst v))) p
                                         (pbpr2 tz PB)
                            | inr n => cat_comp (pbpr1 tz PB) (ctx_proj Γ x (inlist_tail n h))
                            end
       end.

  Lemma ctx_proj_irr (Γ : SortedCtx Sg) (x : SVar Sg) (h h' : InList x Γ)
    : ctx_proj Γ x h = ctx_proj Γ x h'.
  Proof.
    induction Γ as [|z Γ IH].
    - destruct h.
    - cbn. destruct (dec_svar z x) as [p | n].
      + reflexivity.
      + exact (ap (cat_comp _) (IH _ _)).
  Qed.

  Lemma ctx_proj_head (Γ : SortedCtx Sg) (x : SVar Sg) (h : InList x (x :: Γ))
    : ctx_proj (x :: Γ) x h = pbpr2 tz PB.
  Proof.
    cbn. destruct (dec_svar x x) as [p | n].
    - assert (e : p = idpath) by apply (@path_ishprop _ (@hset_decpaths _ dec_svar x x)).
      rewrite e. reflexivity.
    - destruct (n idpath).
  Qed.

  Lemma ctx_proj_tail (Γ : SortedCtx Sg) (z x : SVar Sg) (n : z <> x) (h : InList x (z :: Γ))
    (h' : InList x Γ)
    : ctx_proj (z :: Γ) x h = cat_comp (pbpr1 tz PB) (ctx_proj Γ x h').
  Proof.
    cbn. destruct (dec_svar z x) as [p | n'].
    - destruct (n p).
    - exact (ap (cat_comp _) (ctx_proj_irr _ _ _ _)).
  Qed.

  (** The tuple of arrows, one for each variable of a context. *)
  Fixpoint ctx_tuple {c : C} (Γ : SortedCtx Sg)
    : (forall x, InList x Γ -> hom c (Xs (fst x))) -> hom c (ctx_ob Γ)
    := match Γ return (forall x, InList x Γ -> hom c (Xs (fst x))) -> hom c (ctx_ob Γ) with
       | nil => fun _ => term_mor tz c
       | z :: Γ => fun g => pbpair tz PB (ctx_tuple Γ (fun x h => g x (inr h))) (g z (inl idpath))
       end.

  Lemma ctx_tuple_proj {c : C} (Γ : SortedCtx Sg) (g : forall x, InList x Γ -> hom c (Xs (fst x)))
    (gi : forall x h h', g x h = g x h') (x : SVar Sg) (h : InList x Γ)
    : cat_comp (ctx_tuple Γ g) (ctx_proj Γ x h) = g x h.
  Proof.
    induction Γ as [|z Γ IH].
    - destruct h.
    - cbn. destruct (dec_svar z x) as [p | n].
      + destruct p. exact (pbpair_pr2 tz PB _ _ @ gi _ _ _).
      + refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (pbpair_pr1 tz PB _ _) @ _).
        exact (IH (fun x h => g x (inr h)) (fun x h h' => gi x _ _) _ @ gi _ _ _).
  Qed.

  (** A context [Γ] inside [Δ]: each variable of [Γ] read in [Δ]. *)
  Definition sctx_incl (Γ Δ : SortedCtx Sg) (s : forall x, InList x Γ -> InList x Δ)
    : hom (ctx_ob Δ) (ctx_ob Γ)
    := ctx_tuple Γ (fun x h => ctx_proj Δ x (s x h)).

  Lemma sctx_incl_proj (Γ Δ : SortedCtx Sg) (s : forall x, InList x Γ -> InList x Δ)
    (x : SVar Sg) (h : InList x Γ) (h' : InList x Δ)
    : cat_comp (sctx_incl Γ Δ s) (ctx_proj Γ x h) = ctx_proj Δ x h'.
  Proof.
    exact (ctx_tuple_proj _ _ (fun x h h' => ctx_proj_irr _ _ _ _) _ _ @ ctx_proj_irr _ _ _ _).
  Qed.

End Contexts.

Example inlist_tail_inr {Sg : SortedSig} (x z : SVar Sg) (Γ : SortedCtx Sg) (n : z <> x)
  (h : InList x Γ)
  : inlist_tail n (inr h) = h := idpath.

Example ctx_ob_nil {C : PreCategory} {R : IsRegular C} {Sg : SortedSig} (M : SortedStructure R Sg)
  : ctx_ob M nil = reg_terminal R := idpath.

Example ctx_proj_one {C : PreCategory} {R : IsRegular C} {Sg : SortedSig}
  (M : SortedStructure R Sg) (x : SVar Sg) (h : InList x [x])
  : ctx_proj M [x] x h = pbpr2 (reg_isterminal R) (reg_pullbacks R)
  := ctx_proj_head M nil x h.

Example ctx_tuple_nil {C : PreCategory} {R : IsRegular C} {Sg : SortedSig}
  (M : SortedStructure R Sg) {c : C} (g : forall x, InList x nil -> hom c (sst_obj M (fst x)))
  : ctx_tuple M nil g = term_mor (reg_isterminal R) c := idpath.

Example sctx_incl_nil {C : PreCategory} {R : IsRegular C} {Sg : SortedSig}
  (M : SortedStructure R Sg) (Δ : SortedCtx Sg) (s : forall x, InList x nil -> InList x Δ)
  : sctx_incl M nil Δ s = term_mor (reg_isterminal R) (ctx_ob M Δ) := idpath.

(** * 4. Terms and formulas *)

Section Interpretation.

  Context {C : PreCategory} {R : IsRegular C} {Sg : SortedSig} (M : SortedStructure R Sg).

  Local Notation tz := (reg_isterminal R).
  Local Notation PB := (reg_pullbacks R).
  Local Notation IM := (reg_images R).
  Local Notation Xs := (sst_obj M).

  (** (T1)-(T3). *)
  Fixpoint sinterp_term (Γ : SortedCtx Sg) {X : ss_sort Sg} (t : sterm Sg X)
    : (forall x, tfree t x -> InList x Γ) -> hom (ctx_ob M Γ) (Xs X)
    := match t as t0 in sterm _ X0
             return (forall x, tfree t0 x -> InList x Γ) -> hom (ctx_ob M Γ) (Xs X0) with
       | stvar X i => fun h => ctx_proj M Γ (X, i) (h (X, i) idpath)
       | stconst c => fun _ => cat_comp (term_mor tz _) (sst_const M c)
       | stapp f ts => fun h => cat_comp
                                  (famtup tz PB (fun k => Xs (ss_func_dom f k))
                                     (fun k => sinterp_term Γ (ts k) (fun x hx => h x (k; hx))))
                                  (sst_func M f)
       end.

  Lemma sinterp_term_irr (Γ : SortedCtx Sg) {X : ss_sort Sg} (t : sterm Sg X)
    (h h' : forall x, tfree t x -> InList x Γ)
    : sinterp_term Γ t h = sinterp_term Γ t h'.
  Proof.
    induction t as [X i | c | f ts IH]; cbn.
    - exact (ctx_proj_irr M Γ (X, i) _ _).
    - reflexivity.
    - exact (ap (fun w => cat_comp w _) (famtup_ext tz PB _ _ _ (fun k => IH k _ _))).
  Qed.

  Definition fvin_ex {X : ss_sort Sg} {i : nat} {φ : sform Sg} {Γ : SortedCtx Sg}
    (h : FvIn (sfex X i φ) Γ)
    : FvIn φ ((X, i) :: Γ)
    := fun x hx => match dec_svar (X, i) x with
                   | inl p => inl p
                   | inr n => inr (h x (hx, n))
                   end.

  (** (F1)-(F4). *)
  Fixpoint sinterp (φ : sform Sg) : forall Γ : SortedCtx Sg, FvIn φ Γ -> Subobject (ctx_ob M Γ)
    := match φ return forall Γ : SortedCtx Sg, FvIn φ Γ -> Subobject (ctx_ob M Γ) with
       | sfeq X s t => fun Γ h =>
           sub_pull PB (pbpair tz PB (sinterp_term Γ s (fun x hx => h x (inl hx)))
                          (sinterp_term Γ t (fun x hx => h x (inr hx))))
             (sub_diag tz PB (Xs X))
       | sfrel Rl ts => fun Γ h =>
           sub_pull PB (famtup tz PB (fun k => Xs (ss_rel_dom Rl k))
                          (fun k => sinterp_term Γ (ts k) (fun x hx => h x (k; hx))))
             (sst_rel M Rl)
       | sftop => fun Γ _ => sub_top (ctx_ob M Γ)
       | sfand φ ψ => fun Γ h =>
           sub_meet PB (sinterp φ Γ (fun x hx => h x (inl hx))) (sinterp ψ Γ (fun x hx => h x (inr hx)))
       | sfex X i φ => fun Γ h => sub_exists IM (pbpr1 tz PB) (sinterp φ ((X, i) :: Γ) (fvin_ex h))
       end.

End Interpretation.

Example sinterp_term_var {C : PreCategory} {R : IsRegular C} {Sg : SortedSig}
  (M : SortedStructure R Sg) (X : ss_sort Sg) (i : nat)
  (h : forall x, tfree (stvar X i) x -> InList x [(X, i)])
  : sinterp_term M [(X, i)] (stvar X i) h = pbpr2 (reg_isterminal R) (reg_pullbacks R)
  := ctx_proj_head M nil (X, i) _.

Example sinterp_top {C : PreCategory} {R : IsRegular C} {Sg : SortedSig}
  (M : SortedStructure R Sg) (Γ : SortedCtx Sg) (h : FvIn sftop Γ)
  : sinterp M sftop Γ h = sub_top (ctx_ob M Γ) := idpath.

Example fvin_ex_head {Sg : SortedSig} (X : ss_sort Sg) (i : nat) (φ : sform Sg)
  (Γ : SortedCtx Sg) (h : FvIn (sfex X i φ) Γ)
  : fvin_ex h (X, i) = fun hx => match dec_svar (X, i) (X, i) with
                                 | inl p => inl p
                                 | inr n => inr (h (X, i) (hx, n))
                                 end := idpath.
