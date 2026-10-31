(** The interpretation of coherent formulas in a coherent category, and
    the substitution lemma. A structure is one on the underlying regular
    category ([RegStructure] of [coh_regular K]); terms are read as in
    [Logic/RegularSemantics], and a coherent formula is a subobject of
    [X^n] ([cinterp]): the regular connectives as there, [⊥] the bottom
    subobject [coh_bot], and [∨] the join [sub_join].

    Substituting [σ : Fin m -> term n] pulls back along the tuple [⟦σ⟧]
    of its terms ([cinterp_csubst]), both ways in the preorder of
    subobjects. The new cases are [⊥], where [h^*(⊥) ≤ ⊥] is
    [sub_pull_bot], and [∨], where pullback preserves joins
    ([sub_join_stable], [sub_pull_join]). Weakening and instantiation
    are instances ([cinterp_cshift], [cinterp_cform_inst]), and a
    regular formula means the same read as a coherent one
    ([cinterp_cform_of_rform]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Theorem 4.5.3 and its proof, pp. 266-267: the
    subobject fibration of a coherent category has a fibred initial
    object and fibred joins, which interpret [⊥] and [∨]; and Butz,
    "Regular categories and regular logic" (BRICS Lecture Series
    LS-98-2, October 1998), section 3, for the regular connectives and
    the shape of the substitution lemma, as in [Logic/RegularSemantics].

    Contents:
    1. Formulas
    2. The substitution lemma
    3. Examples

    Layer: Logic.
    Dependencies: RegularSemantics, CoherentSyntax, CoherentCategory,
    HSetCoherent, FinitePowers, RegularCategory, RegularSyntax, Syntax,
    Subobject, SubobjectPullback, SubobjectExists, SubobjectStable;
    TypeTheory Binding, Substitution; Categories Category, Terminal;
    Hierarchy FinSets, Notations, Orders; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Notations Orders.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Categories Require Import Category Terminal.
From Quince.Logic Require Import Syntax RegularSyntax CoherentSyntax Subobject SubobjectPullback
  SubobjectImage SubobjectExists SubobjectStable RegularCategory CoherentCategory HSetCoherent
  FinitePowers ExtensionSquare RegularSemantics.

Local Open Scope hierarchy_scope.

(** * 1. Formulas *)

Section Interpretation.

  Context {C : PreCategory} {K : IsCoherentCategory C} {Sg : FolSig}
    (M : RegStructure (coh_regular K) Sg).

  Local Notation tz := (reg_isterminal (coh_regular K)).
  Local Notation PB := (reg_pullbacks (coh_regular K)).
  Local Notation IM := (reg_images (coh_regular K)).
  Local Notation X := (rs_carrier M).
  Local Notation pw := (fpow tz PB X).

  Fixpoint cinterp {n : nat} (φ : cform Sg n) : Subobject (pw n)
    := match φ in cform _ n return Subobject (pw n) with
       | @ctop _ n => sub_top (pw n)
       | @cbot _ n => coh_bot K (pw n)
       | @ceq _ _ s t => sub_pull PB (pbpair tz PB (rinterp_term M s) (rinterp_term M t))
                           (sub_diag tz PB X)
       | @catom _ _ P ts => sub_pull PB (ftuple tz PB X (fun i => rinterp_term M (ts i)))
                              (rs_pred M P)
       | @cand _ _ φ ψ => sub_meet PB (cinterp φ) (cinterp ψ)
       | @cor _ _ φ ψ => sub_join (coh_joins K) (cinterp φ) (cinterp ψ)
       | @cex _ _ φ => sub_exists IM (pbpr1 tz PB) (cinterp φ)
       end.

  (** A regular formula means the same read as a coherent one. *)
  Theorem cinterp_cform_of_rform {n : nat} (φ : rform Sg n)
    : cinterp (cform_of_rform φ) = rinterp M φ.
  Proof.
    induction φ as [n | n s t | n P ts | n φ IHφ ψ IHψ | n φ IH].
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - exact (ap011 (sub_meet PB) IHφ IHψ).
    - exact (ap (sub_exists IM (pbpr1 tz PB)) IH).
  Qed.

End Interpretation.

(** * 2. The substitution lemma *)

Section SubstitutionLemma.

  Context `{Funext} {C : PreCategory} {K : IsCoherentCategory C} {Sg : FolSig}
    (M : RegStructure (coh_regular K) Sg).

  Local Notation tz := (reg_isterminal (coh_regular K)).
  Local Notation PB := (reg_pullbacks (coh_regular K)).
  Local Notation IM := (reg_images (coh_regular K)).
  Local Notation J := (coh_joins K).
  Local Notation X := (rs_carrier M).

  (** [⟦φ[σ]⟧ = ⟦σ⟧^*⟦φ⟧]. *)
  Theorem cinterp_csubst {m : nat} (φ : cform Sg m) {n : nat} (σ : Fin m -> term Sg n)
    : (cinterp M (csubst φ σ) ≤ sub_pull PB (rinterp_sub M σ) (cinterp M φ))
      * (sub_pull PB (rinterp_sub M σ) (cinterp M φ) ≤ cinterp M (csubst φ σ)).
  Proof.
    revert n σ.
    induction φ as [m | m | m s t | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IH];
      intros n σ.
    - exact (sub_pull_top PB _, sub_le_top _).
    - exact (sub_bot_le (coh_isinitial K) (coh_strict K) _,
             sub_pull_bot (coh_isinitial K) (coh_strict K) PB _).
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
    - exact (sub_le_trans (sub_join_mono K (fst (IHφ n σ)) (fst (IHψ n σ)))
                          (sub_pull_join K _ _ _),
             sub_le_trans (sub_join_stable J _ _ _)
                          (sub_join_mono K (snd (IHφ n σ)) (snd (IHψ n σ)))).
    - pose (p := ftuple_lift M σ).
      pose (bc := fext_beck_chevalley tz PB IM X (reg_stable (coh_regular K)) (rinterp_sub M σ)
                    (cinterp M φ)).
      split.
      + refine (sub_le_trans (sub_exists_mono IM _ (fst (IH _ (lift_sub 1 σ)))) _).
        exact (sub_le_trans (sub_exists_mono IM _ (sub_pull_path PB p _)) (snd bc)).
      + refine (sub_le_trans (fst bc) _).
        refine (sub_exists_mono IM _ _).
        exact (sub_le_trans (sub_pull_path PB p^ _) (snd (IH _ (lift_sub 1 σ)))).
  Qed.

  (** A dummy variable pulls back along the projection. *)
  Corollary cinterp_cshift {n : nat} (φ : cform Sg n)
    : (cinterp M (cshift φ) ≤ sub_pull PB (pbpr1 tz PB) (cinterp M φ))
      * (sub_pull PB (pbpr1 tz PB) (cinterp M φ) ≤ cinterp M (cshift φ)).
  Proof.
    pose (p := ftuple_fproj_incl tz PB X (n := n)).
    destruct (cinterp_csubst φ (fun x => tvar (fin_incl x))) as [a b].
    exact (sub_le_trans a (sub_pull_path PB p _), sub_le_trans (sub_pull_path PB p^ _) b).
  Qed.

  (** Instantiating the last variable by [b] pulls back along
      [⟨1, ⟦b⟧⟩]. *)
  Corollary cinterp_cform_inst {n : nat} (φ : cform Sg (S n)) (b : term Sg n)
    : (cinterp M (cform_inst φ b)
       ≤ sub_pull PB (pbpair tz PB (cat_id _) (rinterp_term M b)) (cinterp M φ))
      * (sub_pull PB (pbpair tz PB (cat_id _) (rinterp_term M b)) (cinterp M φ)
         ≤ cinterp M (cform_inst φ b)).
  Proof.
    pose (p := ap (fun w => pbpair tz PB w (rinterp_term M b)) (ftuple_fproj tz PB X (n := n))
               : rinterp_sub M (inst_sub b) = _).
    destruct (cinterp_csubst φ (inst_sub b)) as [a c].
    exact (sub_le_trans a (sub_pull_path PB p _), sub_le_trans (sub_pull_path PB p^ _) c).
  Qed.

End SubstitutionLemma.

(** * 3. Examples *)

Example cinterp_cor {C : PreCategory} {K : IsCoherentCategory C} {Sg : FolSig}
  (M : RegStructure (coh_regular K) Sg) {n : nat} (φ ψ : cform Sg n)
  : cinterp M (cor φ ψ) = sub_join (coh_joins K) (cinterp M φ) (cinterp M ψ) := idpath.

Example cinterp_cbot {C : PreCategory} {K : IsCoherentCategory C} {Sg : FolSig}
  (M : RegStructure (coh_regular K) Sg) {n : nat}
  : sub_dom (cinterp M (cbot : cform Sg n)) = coh_initial K := idpath.

(** In sets, [x₁ = x₀ ∨ ⊥] holds at a point of [A^2] whose coordinates
    agree. *)
Example hset_cinterp_cor `{Funext} (A : HSet) (a : A) (p q : _)
  : FactorsThrough
      (C := hset_precategory) (a := unit_hset)
      (fun _ => ((((tt, a); p), a); q) : fpow isterminal_unit hset_pullbacks A 2)
      (cinterp (K := hset_coherent) (hset_eq_structure A)
         (cor (ceq (tvar var1) (tvar var0)) cbot : cform rel_sig 2)).
Proof.
  refine (factors_le _ (sub_join_l (coh_joins hset_coherent) _ _)).
  apply factors_pull. refine (factors_path _ (pbpair_comp _ _ _ _ _)^).
  apply (snd (factors_diag _ _ _ _)). reflexivity.
Qed.
