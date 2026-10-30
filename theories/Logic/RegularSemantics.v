(** The interpretation of regular formulas in a regular category, and
    the substitution lemma. A structure on an object [X] of a regular
    category ([RegStructure]) gives each function symbol of arity [k] a
    morphism [X^k -> X] and each predicate symbol a subobject of [X^k],
    with the powers of [Logic/FinitePowers]. A term in scope [n] is a
    morphism [X^n -> X] ([rinterp_term]), and a regular formula a
    subobject of [X^n] ([rinterp]): [s = t] is the pullback of the
    diagonal along the pair of [s] and [t], an atom the pullback of its
    predicate along the tuple of its terms, [∧] the meet, and [∃φ] the
    image of [φ] under the projection [X^(n+1) -> X^n].

    Substituting [σ : Fin m -> term n] in a term composes with the
    tuple [⟦σ⟧ : X^n -> X^m] of its terms ([rinterp_term_subst]), and in
    a formula pulls back along it ([rinterp_rsubst]), both ways in the
    preorder of subobjects; under [∃] the tuple becomes [⟦σ⟧ × 1]
    ([ftuple_lift]) and the case is [fext_beck_chevalley]. Weakening
    and instantiation are instances ([rinterp_rshift], [rinterp_rinst]).

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 3: the
    interpretation (T1)-(T3) and (F1)-(F4) (p. 13), and Lemmas 3.3 and
    3.4 (pp. 14-15) with their proofs. Butz interprets [s = t] as the
    equaliser of [s] and [t]; here it is the pullback of the diagonal,
    which is that equaliser. His Lemma 3.3 adds a dummy variable and his
    Lemma 3.4 substitutes one term for one variable; here both are
    instances of one lemma for a substitution of terms for all the
    variables at once, and the new variable is the last coordinate,
    not the first.

    Contents:
    1. Structures
    2. Terms and formulas
    3. Substitution in terms
    4. The substitution lemma

    Layer: Logic.
    Dependencies: FinitePowers, ExtensionSquare, RegularCategory, RegularSyntax, Syntax,
    Subobject, SubobjectPullback, SubobjectExists, SubobjectStable;
    TypeTheory Binding, Substitution; Categories Category, Terminal;
    Hierarchy FinSets, Notations, Orders; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Notations Orders.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Categories Require Import Category Terminal.
From Quince.Logic Require Import Syntax RegularSyntax Subobject SubobjectPullback SubobjectImage
  SubobjectExists SubobjectStable RegularCategory FinitePowers ExtensionSquare.

Local Open Scope hierarchy_scope.

(** * 1. Structures *)

Record RegStructure {C : PreCategory} (R : IsRegular C) (Sg : FolSig) := {
  rs_carrier : C ;
  rs_func : forall f : fol_func Sg,
      hom (fpow (reg_isterminal R) (reg_pullbacks R) rs_carrier (fol_func_arity f)) rs_carrier ;
  rs_pred : forall P : fol_pred Sg,
      Subobject (fpow (reg_isterminal R) (reg_pullbacks R) rs_carrier (fol_pred_arity P)) }.

Arguments Build_RegStructure {C R Sg} rs_carrier rs_func rs_pred.
Arguments rs_carrier {C R Sg} _.
Arguments rs_func {C R Sg} _ f.
Arguments rs_pred {C R Sg} _ P.

(** In sets, the relation signature with its predicate read as
    equality. *)
Definition hset_eq_structure `{Funext} (A : HSet) : RegStructure hset_regular rel_sig
  := Build_RegStructure (R := hset_regular) (Sg := rel_sig) A (fun f : fol_func rel_sig => Empty_rec f)
       (fun _ => hset_subobject
                   (fun x => fpow_proj (C := hset_precategory) isterminal_unit hset_pullbacks A
                               (inl (inr tt) : Fin 2) x
                             = fpow_proj (C := hset_precategory) isterminal_unit hset_pullbacks A
                                 (inr tt : Fin 2) x)).

Example hset_eq_structure_carrier `{Funext} (A : HSet)
  : rs_carrier (hset_eq_structure A) = A := idpath.

(** * 2. Terms and formulas *)

Section Interpretation.

  Context {C : PreCategory} {R : IsRegular C} {Sg : FolSig} (M : RegStructure R Sg).

  Local Notation tz := (reg_isterminal R).
  Local Notation PB := (reg_pullbacks R).
  Local Notation IM := (reg_images R).
  Local Notation X := (rs_carrier M).
  Local Notation pw := (fpow tz PB X).

  Fixpoint rinterp_term {n : nat} (t : term Sg n) : hom (pw n) X
    := match t in Tm _ n return hom (pw n) X with
       | @tvar _ _ x => fpow_proj tz PB X x
       | @top _ _ f ts => cat_comp (ftuple tz PB X (fun i => rinterp_term (ts i))) (rs_func M f)
       end.

  Fixpoint rinterp {n : nat} (φ : rform Sg n) : Subobject (pw n)
    := match φ in rform _ n return Subobject (pw n) with
       | @rtop _ n => sub_top (pw n)
       | @req _ _ s t => sub_pull PB (pbpair tz PB (rinterp_term s) (rinterp_term t)) (sub_diag tz PB X)
       | @ratom _ _ P ts => sub_pull PB (ftuple tz PB X (fun i => rinterp_term (ts i))) (rs_pred M P)
       | @rand _ _ φ ψ => sub_meet PB (rinterp φ) (rinterp ψ)
       | @rex _ _ φ => sub_exists IM (pbpr1 tz PB) (rinterp φ)
       end.

  (** The tuple of a substitution's terms. *)
  Definition rinterp_sub {m n : nat} (σ : Fin m -> term Sg n) : hom (pw n) (pw m)
    := ftuple tz PB X (fun x => rinterp_term (σ x)).

End Interpretation.

Example interp_term_var {C : PreCategory} {R : IsRegular C} {Sg : FolSig} (M : RegStructure R Sg)
  {n : nat} (x : Fin n)
  : rinterp_term M (tvar x : term Sg n)
    = fpow_proj (reg_isterminal R) (reg_pullbacks R) (rs_carrier M) x := idpath.

Example rinterp_rex {C : PreCategory} {R : IsRegular C} {Sg : FolSig} (M : RegStructure R Sg)
  {n : nat} (φ : rform Sg (S n))
  : rinterp M (rex φ) = sub_exists (reg_images R) (pbpr1 (reg_isterminal R) (reg_pullbacks R))
                         (rinterp M φ) := idpath.

Example interp_sub_var {C : PreCategory} {R : IsRegular C} {Sg : FolSig} (M : RegStructure R Sg)
  {n : nat}
  : rinterp_sub M (tvar : Fin n -> term Sg n)
    = ftuple (reg_isterminal R) (reg_pullbacks R) (rs_carrier M)
        (fpow_proj (reg_isterminal R) (reg_pullbacks R) (rs_carrier M)) := idpath.

(** In sets, [x₁ = x₀] holds at a point of [A^2] whose coordinates
    agree. *)
Example hset_rinterp_req `{Funext} (A : HSet) (a : A) (p q : _)
  : FactorsThrough
      (C := hset_precategory) (a := unit_hset)
      (fun _ => ((((tt, a); p), a); q) : fpow isterminal_unit hset_pullbacks A 2)
      (rinterp (hset_eq_structure A) (req (tvar var1) (tvar var0) : rform rel_sig 2)).
Proof.
  apply factors_pull. refine (factors_path _ (pbpair_comp _ _ _ _ _)^).
  apply (snd (factors_diag _ _ _ _)). reflexivity.
Qed.

(** * 3. Substitution in terms *)

Section Substitution.

  Context `{Funext} {C : PreCategory} {R : IsRegular C} {Sg : FolSig} (M : RegStructure R Sg).

  Local Notation tz := (reg_isterminal R).
  Local Notation PB := (reg_pullbacks R).
  Local Notation IM := (reg_images R).
  Local Notation X := (rs_carrier M).

  Theorem interp_term_subst {m : nat} (t : term Sg m) {n : nat} (σ : Fin m -> term Sg n)
    : rinterp_term M (subst t σ) = cat_comp (rinterp_sub M σ) (rinterp_term M t).
  Proof.
    revert n σ. induction t as [m x | m f ts IH]; intros n σ.
    - exact (ftuple_proj tz PB X _ x)^.
    - refine (_ @ (assoc _ _ _)^).
      refine (ap (fun w => cat_comp w (rs_func M f)) _).
      refine (_ @ (ftuple_comp tz PB X _ _)^).
      apply ftuple_ext. intro i. exact (IH i n σ).
  Qed.

  Lemma interp_term_rename_incl {n : nat} (t : term Sg n)
    : rinterp_term M (rename t fin_incl) = cat_comp (pbpr1 tz PB) (rinterp_term M t).
  Proof.
    refine (ap (rinterp_term M) (rename_as_subst t fin_incl) @ interp_term_subst _ _ @ _).
    exact (ap (fun w => cat_comp w _) (ftuple_fproj_incl tz PB X)).
  Qed.

  (** A lifted substitution is [⟦σ⟧ × 1]. *)
  Lemma ftuple_lift {m n : nat} (σ : Fin m -> term Sg n)
    : rinterp_sub M (lift_sub 1 σ) = fext tz PB X (rinterp_sub M σ).
  Proof.
    refine (ap (fun w => pbpair tz PB w _) _).
    refine (_ @ (ftuple_comp tz PB X _ _)^).
    apply ftuple_ext. intro x. exact (interp_term_rename_incl (σ x)).
  Qed.

End Substitution.

(** * 4. The substitution lemma *)

Section SubstitutionLemma.

  Context `{Funext} {C : PreCategory} {R : IsRegular C} {Sg : FolSig} (M : RegStructure R Sg).

  Local Notation tz := (reg_isterminal R).
  Local Notation PB := (reg_pullbacks R).
  Local Notation IM := (reg_images R).
  Local Notation X := (rs_carrier M).

  (** [⟦φ[σ]⟧ = ⟦σ⟧^*⟦φ⟧]. *)
  Theorem rinterp_rsubst {m : nat} (φ : rform Sg m) {n : nat} (σ : Fin m -> term Sg n)
    : (rinterp M (rsubst φ σ) ≤ sub_pull PB (rinterp_sub M σ) (rinterp M φ))
      * (sub_pull PB (rinterp_sub M σ) (rinterp M φ) ≤ rinterp M (rsubst φ σ)).
  Proof.
    revert n σ.
    induction φ as [m | m s t | m P ts | m φ IHφ ψ IHψ | m φ IH]; intros n σ.
    - exact (sub_pull_top PB _, sub_le_top _).
    - assert (p : pbpair tz PB (rinterp_term M (subst s σ)) (rinterp_term M (subst t σ))
                  = cat_comp (rinterp_sub M σ) (pbpair tz PB (rinterp_term M s) (rinterp_term M t))).
      { exact (ap011 (pbpair tz PB) (interp_term_subst M s σ) (interp_term_subst M t σ)
                 @ (pbpair_comp tz PB _ _ _)^). }
      exact (sub_le_trans (sub_pull_path PB p _) (fst (sub_pull_comp PB _ _ _)),
             sub_le_trans (snd (sub_pull_comp PB _ _ _)) (sub_pull_path PB p^ _)).
    - assert (p : ftuple tz PB X (fun i => rinterp_term M (subst (ts i) σ))
                  = cat_comp (rinterp_sub M σ) (ftuple tz PB X (fun i => rinterp_term M (ts i)))).
      { exact (ftuple_ext tz PB X _ _ (fun i => interp_term_subst M (ts i) σ)
                 @ (ftuple_comp tz PB X _ _)^). }
      exact (sub_le_trans (sub_pull_path PB p _) (fst (sub_pull_comp PB _ _ _)),
             sub_le_trans (snd (sub_pull_comp PB _ _ _)) (sub_pull_path PB p^ _)).
    - exact (sub_le_trans (sub_meet_mono PB (fst (IHφ n σ)) (fst (IHψ n σ)))
                          (snd (sub_pull_meet PB _ _ _)),
             sub_le_trans (fst (sub_pull_meet PB _ _ _))
                          (sub_meet_mono PB (snd (IHφ n σ)) (snd (IHψ n σ)))).
    - pose (p := ftuple_lift M σ).
      pose (bc := fext_beck_chevalley tz PB IM X (reg_stable R) (rinterp_sub M σ) (rinterp M φ)).
      split.
      + refine (sub_le_trans (sub_exists_mono IM _ (fst (IH _ (lift_sub 1 σ)))) _).
        exact (sub_le_trans (sub_exists_mono IM _ (sub_pull_path PB p _)) (snd bc)).
      + refine (sub_le_trans (fst bc) _).
        refine (sub_exists_mono IM _ _).
        exact (sub_le_trans (sub_pull_path PB p^ _) (snd (IH _ (lift_sub 1 σ)))).
  Qed.

  (** Butz's Lemma 3.3: a dummy variable pulls back along the
      projection. *)
  Corollary rinterp_rshift {n : nat} (φ : rform Sg n)
    : (rinterp M (rshift φ) ≤ sub_pull PB (pbpr1 tz PB) (rinterp M φ))
      * (sub_pull PB (pbpr1 tz PB) (rinterp M φ) ≤ rinterp M (rshift φ)).
  Proof.
    pose (p := ftuple_fproj_incl tz PB X (n := n)).
    destruct (rinterp_rsubst φ (fun x => tvar (fin_incl x))) as [a b].
    exact (sub_le_trans a (sub_pull_path PB p _), sub_le_trans (sub_pull_path PB p^ _) b).
  Qed.

  (** Butz's Lemma 3.4: instantiating the last variable by [b] pulls
      back along [⟨1, ⟦b⟧⟩]. *)
  Corollary rinterp_rinst {n : nat} (φ : rform Sg (S n)) (b : term Sg n)
    : (rinterp M (rinst φ b) ≤ sub_pull PB (pbpair tz PB (cat_id _) (rinterp_term M b)) (rinterp M φ))
      * (sub_pull PB (pbpair tz PB (cat_id _) (rinterp_term M b)) (rinterp M φ)
         ≤ rinterp M (rinst φ b)).
  Proof.
    pose (p := ap (fun w => pbpair tz PB w (rinterp_term M b)) (ftuple_fproj tz PB X (n := n))
               : rinterp_sub M (inst_sub b) = _).
    destruct (rinterp_rsubst φ (inst_sub b)) as [a c].
    exact (sub_le_trans a (sub_pull_path PB p _), sub_le_trans (sub_pull_path PB p^ _) c).
  Qed.

End SubstitutionLemma.
