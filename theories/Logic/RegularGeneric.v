(** The generic structure [U] of a signature in the syntactic category
    R(T) of a regular theory, over any regular structure [R] on R(T),
    and the interpretation of terms in it. The carrier is
    [X = {x | ⊤}]; through the iso [rt_cmp n : {x̄ | ⊤} -> X^n] of
    [Logic/RegularGenericPower], a formula [φ] in [n] variables is a
    subobject [rt_sub φ] of [X^n], the inclusion of [{x̄ | φ}] into
    [{x̄ | ⊤}] followed by the comparison; a function symbol [f] is
    the inverse of the comparison followed by the graph of [f(x̄)],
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
    Butz's [U] lives in R(T) with its products chosen as formulas;
    here it lives over any regular structure on R(T), through the
    comparison iso, since R(T) has its pullbacks and factorisations
    only merely.

    Contents:
    1. The generic structure
    2. Terms
    3. Examples

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, RegularCalculus, Subobject,
    RegularCategory, FinitePowers, RegularSemantics, RegularSynCat,
    RegularMonic, RegularTuples, RegularGenericPower; Categories
    Category, Iso, MonicEpi; TypeTheory Binding; Hierarchy FinSets;
    HoTT Basics, Types, Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import FinSets.
From Quince.TypeTheory Require Import Binding.
From Quince.Categories Require Import Category Iso MonicEpi.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus Subobject RegularCategory
  FinitePowers RegularSemantics RegularSynCat RegularMonic RegularTuples RegularGenericPower.

(** * 1. The generic structure *)

Section Generic.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence} (R : IsRegular (rt_cat T)).

  Local Notation tz := (reg_isterminal R).
  Local Notation PB := (reg_pullbacks R).
  Local Notation X := (rt_pow (Sg := Sg) 1).
  Local Notation pw := (fpow tz PB X).
  Local Notation κ := (rt_cmp T R).
  Local Notation κinv n := (iso_inv (isiso_rt_cmp T R n)).

  (** [{x̄ | φ}] as a subobject of [X^n]. *)
  Definition rt_sub {n : nat} (φ : rform Sg n) : Subobject (pw n)
    := Build_Subobject (C := rt_cat T) ((n; φ) : rt_ob)
         (cat_comp (A := rt_cat T) (class_of _ (rfun_incl T (rd_top φ))) (κ n))
         (ismonic_comp _ _ (ismonic_rt_incl T (rd_top φ)) (ismonic_iso (rt_pow_iso T R n))).

  (** Butz's [U]. *)
  Definition rt_generic : RegStructure R Sg
    := Build_RegStructure (C := rt_cat T) (R := R) X
         (fun f => cat_comp (A := rt_cat T) (κinv _) (rt_tuple T (fun _ : Fin 1 => tfunc f tvar)))
         (fun P => rt_sub (ratom P tvar)).

(** * 2. Terms *)

  (** The tuple of the graphs of [t̄] is the graph of the tuple. *)
  Lemma rt_cmp_tuple {n m : nat} (ts : Fin m -> term Sg n)
    : ftuple tz PB X (fun i => rt_tuple T (fun _ : Fin 1 => ts i))
      = cat_comp (A := rt_cat T) (rt_tuple T ts) (κ m).
  Proof.
    apply ftuple_unique. intro x.
    refine (ftuple_proj tz PB X _ x @ _ @ assoc _ _ _).
    refine (_ @ ap (cat_comp (A := rt_cat T) _) (rt_cmp_proj T R x)^).
    exact (rt_tuple_comp T ts (fun _ : Fin 1 => tvar x))^.
  Qed.

  (** Butz: [t(z̄)^(U) = {(z̄, y) | t(z̄) = y}]. *)
  Theorem rt_cmp_term {n : nat} (t : term Sg n)
    : cat_comp (κ n) (rinterp_term rt_generic t) = rt_tuple T (fun _ : Fin 1 => t).
  Proof.
    induction t as [n x | n f ts IH].
    - exact (rt_cmp_proj T R x).
    - change (cat_comp (A := rt_cat T) (κ n)
                (cat_comp (A := rt_cat T)
                   (ftuple tz PB X (fun i => rinterp_term rt_generic (ts i)))
                   (cat_comp (A := rt_cat T) (κinv _) (rt_tuple T (fun _ : Fin 1 => tfunc f tvar))))
              = rt_tuple T (fun _ : Fin 1 => tfunc f ts)).
      change (forall i : Fin (fol_func_arity f),
                 cat_comp (A := rt_cat T) (κ n) (rinterp_term rt_generic (ts i : term Sg n))
                 = rt_tuple T (fun _ : Fin 1 => (ts i : term Sg n))) in IH.
      change (Fin (fol_func_arity f) -> term Sg n) in ts.
      refine (assoc _ _ _ @ ap (fun w => cat_comp w _)
                (ftuple_comp tz PB X _ _ @ ftuple_ext tz PB X _ _ IH @ rt_cmp_tuple ts) @ _).
      refine (assoc' _ _ _ @ ap (cat_comp _) (assoc _ _ _ @ ap (fun w => cat_comp w _)
                (iso_sect (isiso_rt_cmp T R _)) @ id_left _) @ _).
      exact (rt_tuple_comp T ts _).
  Qed.

  (** A substitution is its tuple. *)
  Corollary rt_cmp_sub {m n : nat} (σ : Fin m -> term Sg n)
    : cat_comp (κ n) (rinterp_sub rt_generic σ) = cat_comp (A := rt_cat T) (rt_tuple T σ) (κ m).
  Proof.
    refine (ftuple_comp tz PB X _ _ @ _ @ rt_cmp_tuple σ).
    exact (ftuple_ext tz PB X _ _ (fun i => rt_cmp_term (σ i))).
  Qed.

  (** A function symbol, read back through the comparison. *)
  Lemma rt_cmp_func (f : fol_func Sg)
    : cat_comp (κ _) (rs_func rt_generic f) = rt_tuple T (fun _ : Fin 1 => tfunc f tvar).
  Proof.
    refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (iso_sect (isiso_rt_cmp T R _)) @ id_left _).
  Qed.

End Generic.

(** * 3. Examples *)

Example rt_generic_carrier {Sg : FolSig} (T : RegTheory Sg) `{Univalence} (R : IsRegular (rt_cat T))
  : rs_carrier (rt_generic T R) = rt_pow 1 := idpath.

(** A predicate is the subobject of its atom on the variables. *)
Example rt_generic_pred {Sg : FolSig} (T : RegTheory Sg) `{Univalence} (R : IsRegular (rt_cat T))
  (P : fol_pred Sg)
  : sub_dom (rs_pred (rt_generic T R) P) = ((fol_pred_arity P; ratom P tvar) : rt_ob)
  := idpath.

(** The subobject of a formula has the formula in context as domain. *)
Example rt_sub_dom {Sg : FolSig} (T : RegTheory Sg) `{Univalence} (R : IsRegular (rt_cat T))
  {n : nat} (φ : rform Sg n)
  : sub_dom (rt_sub T R φ) = ((n; φ) : rt_ob) := idpath.
