(** The generic structure [U] of a signature, for the syntactic
    category R(T) of a regular theory, in a regular category [D] that
    R(T) embeds into by a fully faithful [F], onto objects merely
    ([FFOnto]), and the interpretation of terms in it. The carrier is
    [X = F {x | ⊤}]; through the iso [rt_cmp n : F {x̄ | ⊤} -> X^n] of
    [Logic/RegularGenericPower], a formula [φ] in [n] variables is a
    subobject [rt_sub φ] of [X^n], the image of the inclusion of
    [{x̄ | φ}] into [{x̄ | ⊤}] followed by the comparison; a function
    symbol [f] is the inverse of the comparison followed by the image
    of the graph of [f(x̄)],
    and a predicate symbol [P] is [rt_sub (P(x̄))] ([rt_generic]).

    A term [t] in scope [n] is then interpreted, after the comparison,
    as its graph [{(z̄, y) | t(z̄) = y}] ([rt_cmp_term]), and a
    substitution [σ] as its tuple ([rt_cmp_sub]), by induction on the
    term, with [rt_tuple_comp] of [Logic/RegularTuples] for the
    function symbols.

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 6, p. 29:
    [f^(U) = {(x̄, y) | f(x̄) = y}], [R^(U) = {x̄ | R(x̄)}], and
    "[t(z̄)^(U) = {(z̄, y) | t(z̄) = y}], an arrow [Z̄^(U) -> Y^(U)]".
    That [f^(U)] is an arrow is his Exercise E.12 (p. 34). He gives
    constants their own clause, [c^(U) = {x | x = c}]; here a constant
    is a function symbol of arity 0.
    Butz's [U] lives in R(T) with its products chosen as formulas;
    here it lives in any regular category R(T) embeds into, through
    the comparison iso, since R(T) has its pullbacks and
    factorisations only merely: R(T) itself with a chosen regular
    structure, or R(T) on classes ([Logic/RegularClassRegular]).

    Contents:
    1. The generic structure
    2. Terms
    3. Examples

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import FinSets.
From Quince.TypeTheory Require Import Binding.
From Quince.Categories Require Import Category Functor Iso MonicEpi FullyFaithfulPullbacks.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus Subobject RegularCategory
  FinitePowers RegularSemantics RegularSynCat RegularMonic RegularTuples RegularGenericPower.

(** * 1. The generic structure *)

Section Generic.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {D : PreCategory} (R : IsRegular D)
    (E : FFOnto (rt_cat T) D).

  Local Notation F := (ffo_functor E).
  Local Notation tz := (reg_isterminal R).
  Local Notation PB := (reg_pullbacks R).
  Local Notation X := (F (rt_pow (Sg := Sg) 1)).
  Local Notation pw := (fpow tz PB X).
  Local Notation κ := (rt_cmp T R E).
  Local Notation κinv n := (iso_inv (isiso_rt_cmp T R E n)).

  (** [{x̄ | φ}] as a subobject of [X^n]. *)
  Definition rt_sub {n : nat} (φ : rform Sg n) : Subobject (pw n)
    := Build_Subobject (C := D) (F ((n; φ) : rt_ob))
         (cat_comp (fmor F (class_of _ (rfun_incl T (rd_top φ)))) (κ n))
         (ismonic_comp _ _ (ff_ismonic F (ffo_ff E) (ffo_surj E) (ismonic_rt_incl T (rd_top φ)))
            (ismonic_iso (rt_pow_iso T R E n))).

  (** Butz's [U]. *)
  Definition rt_generic : RegStructure R Sg
    := Build_RegStructure (C := D) (R := R) X
         (fun f => cat_comp (κinv _) (fmor F (rt_tuple T (fun _ : Fin 1 => tfunc f tvar))))
         (fun P => rt_sub (ratom P tvar)).

(** * 2. Terms *)

  (** The tuple of the graphs of [t̄] is the graph of the tuple. *)
  Lemma rt_cmp_tuple {n m : nat} (ts : Fin m -> term Sg n)
    : ftuple tz PB X (fun i => fmor F (rt_tuple T (fun _ : Fin 1 => ts i)))
      = cat_comp (fmor F (rt_tuple T ts)) (κ m).
  Proof.
    apply ftuple_unique. intro x.
    refine (ftuple_proj tz PB X _ x @ _ @ assoc _ _ _).
    refine (_ @ ap (cat_comp _) (rt_cmp_proj T R E x)^).
    exact ((ap (fmor F) (rt_tuple_comp T ts (fun _ : Fin 1 => tvar x)))^
           @ fmor_comp F (rt_tuple T ts) (rt_tuple T (fun _ : Fin 1 => tvar x))).
  Qed.

  (** Butz: [t(z̄)^(U) = {(z̄, y) | t(z̄) = y}]. *)
  Theorem rt_cmp_term {n : nat} (t : term Sg n)
    : cat_comp (κ n) (rinterp_term rt_generic t) = fmor F (rt_tuple T (fun _ : Fin 1 => t)).
  Proof.
    induction t as [n x | n f ts IH].
    - exact (rt_cmp_proj T R E x).
    - change (cat_comp (κ n)
                (cat_comp (ftuple tz PB X (fun i => rinterp_term rt_generic (ts i)))
                   (cat_comp (κinv _) (fmor F (rt_tuple T (fun _ : Fin 1 => tfunc f tvar)))))
              = fmor F (rt_tuple T (fun _ : Fin 1 => tfunc f ts))).
      change (forall i : Fin (fol_func_arity f),
                 cat_comp (κ n) (rinterp_term rt_generic (ts i : term Sg n))
                 = fmor F (rt_tuple T (fun _ : Fin 1 => (ts i : term Sg n)))) in IH.
      change (Fin (fol_func_arity f) -> term Sg n) in ts.
      refine (assoc _ _ _ @ ap (fun w => cat_comp w _)
                (ftuple_comp tz PB X _ _ @ ftuple_ext tz PB X _ _ IH @ rt_cmp_tuple ts) @ _).
      refine (assoc' _ _ _ @ ap (cat_comp _) (assoc _ _ _ @ ap (fun w => cat_comp w _)
                (iso_sect (isiso_rt_cmp T R E _)) @ id_left _) @ _).
      exact ((fmor_comp F _ _)^ @ ap (fmor F) (rt_tuple_comp T ts _)).
  Qed.

  (** A substitution is its tuple. *)
  Corollary rt_cmp_sub {m n : nat} (σ : Fin m -> term Sg n)
    : cat_comp (κ n) (rinterp_sub rt_generic σ) = cat_comp (fmor F (rt_tuple T σ)) (κ m).
  Proof.
    refine (ftuple_comp tz PB X _ _ @ _ @ rt_cmp_tuple σ).
    exact (ftuple_ext tz PB X _ _ (fun i => rt_cmp_term (σ i))).
  Qed.

  (** A function symbol, read back through the comparison. *)
  Lemma rt_cmp_func (f : fol_func Sg)
    : cat_comp (κ _) (rs_func rt_generic f) = fmor F (rt_tuple T (fun _ : Fin 1 => tfunc f tvar)).
  Proof.
    refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (iso_sect (isiso_rt_cmp T R E _)) @ id_left _).
  Qed.

End Generic.

(** * 3. Examples *)

Example rt_generic_carrier {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {D : PreCategory}
  (R : IsRegular D) (E : FFOnto (rt_cat T) D)
  : rs_carrier (rt_generic T R E) = ffo_functor E (rt_pow 1) := idpath.

(** A predicate is the subobject of its atom on the variables. *)
Example rt_generic_pred {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {D : PreCategory}
  (R : IsRegular D) (E : FFOnto (rt_cat T) D) (P : fol_pred Sg)
  : sub_dom (rs_pred (rt_generic T R E) P)
    = ffo_functor E ((fol_pred_arity P; ratom P tvar) : rt_ob)
  := idpath.

(** The subobject of a formula has the formula in context as domain. *)
Example rt_sub_dom {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {D : PreCategory}
  (R : IsRegular D) (E : FFOnto (rt_cat T) D) {n : nat} (φ : rform Sg n)
  : sub_dom (rt_sub T R E φ) = ffo_functor E ((n; φ) : rt_ob) := idpath.
