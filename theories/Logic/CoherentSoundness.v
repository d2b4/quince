(** Soundness of the coherent calculus: a sequent derivable from a
    coherent theory holds in every model of the theory in a coherent
    category. A structure is a model of a theory ([CohModel]) when each
    axiom [φ ⊢_n ψ] has [⟦φ⟧ ≤ ⟦ψ⟧] as subobjects of [X^n]; then every
    derivation of [φ ⊢_n ψ] gives [⟦φ⟧ ≤ ⟦ψ⟧] ([coh_soundness]).

    The regular rules are checked as in [Logic/RegularSoundness], on
    factorisations through [cinterp] ([factors_ceq], [factors_cconj],
    [factors_ceqs], [factors_catom]), with the substitution lemma
    [cinterp_csubst] and its weakening instance [cinterp_cshift]. The
    new rules: [⊥] is the least subobject ([sub_bot_le]), [∨] the
    least upper bound ([sub_join_l], [sub_join_r], [sub_join_lub]),
    and the distributivity rule is [sub_meet_join_distr]. A model of a
    regular theory is a model of it read as a coherent one
    ([coh_model_of_reg]), so in sets ([hset_coherent]) the relation
    read as equality is a model of [R(x₁, x₀) ⊢ x₁ = x₀]
    ([hset_eq_coh_model]).

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), Lemma 4.1
    (Soundness) and its proof, pp. 20-21, for the regular rules, as in
    [Logic/RegularSoundness]; and Jacobs, *Categorical Logic and Type
    Theory* (Elsevier, 1999), Theorem 4.5.3 and its proof, pp.
    266-267, for the bottom subobject and the distributive joins that
    the rules for [⊥] and [∨] need.

    Contents:
    1. Factorisations through interpretations
    2. Models and soundness
    3. Sets

    Layer: Logic.
    Dependencies: CoherentSemantics, CoherentCalculus, CoherentSyntax,
    CoherentCategory, HSetCoherent, RegularSoundness, RegularSemantics,
    RegularCalculus, FinitePowers, RegularCategory, RegularSyntax,
    Syntax, Subobject, SubobjectPullback, SubobjectImage,
    SubobjectExists, SubobjectStable; TypeTheory Binding; Categories
    Category; Hierarchy FinSets, Notations, Orders; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Notations Orders.
From Quince.TypeTheory Require Import Binding.
From Quince.Categories Require Import Category.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus CoherentSyntax
  CoherentCalculus Subobject SubobjectPullback SubobjectImage SubobjectExists SubobjectStable
  RegularCategory CoherentCategory HSetCoherent FinitePowers RegularSemantics RegularSoundness
  CoherentSemantics.

Local Open Scope hierarchy_scope.

(** * 1. Factorisations through interpretations *)

Section Factor.

  Context {C : PreCategory} {K : IsCoherentCategory C} {Sg : FolSig}
    (M : RegStructure (coh_regular K) Sg).

  Local Notation tz := (reg_isterminal (coh_regular K)).
  Local Notation PB := (reg_pullbacks (coh_regular K)).
  Local Notation X := (rs_carrier M).
  Local Notation pw := (fpow tz PB X).

  Lemma factors_ceq {n : nat} {a : C} (u : hom a (pw n)) (s t : term Sg n)
    : FactorsThrough u (cinterp M (ceq s t))
      <-> cat_comp u (rinterp_term M s) = cat_comp u (rinterp_term M t).
  Proof.
    exact (factors_req M u s t).
  Qed.

  Lemma factors_cconj {n k : nat} {a : C} (u : hom a (pw n)) (φs : Fin k -> cform Sg n)
    : FactorsThrough u (cinterp M (cconj k φs)) <-> forall i, FactorsThrough u (cinterp M (φs i)).
  Proof.
    induction k as [|k IH].
    - split; [intros _ [] | intros _; exact (factors_top u)].
    - split.
      + intros g [i|[]].
        * exact (fst (IH _) (factors_le g (sub_meet_l PB _ _)) i).
        * exact (factors_le g (sub_meet_r PB _ _)).
      + intro h. exact (factors_meet PB (snd (IH _) (fun i => h (inl i))) (h (inr tt))).
  Qed.

  Lemma factors_ceqs {n k : nat} {a : C} (u : hom a (pw n)) (s t : Fin k -> term Sg n)
    : FactorsThrough u (cinterp M (ceqs s t))
      <-> forall i, cat_comp u (rinterp_term M (s i)) = cat_comp u (rinterp_term M (t i)).
  Proof.
    split.
    - intros g i. exact (fst (factors_ceq u _ _) (fst (factors_cconj u _) g i)).
    - intro p. apply (snd (factors_cconj u _)). intro i. exact (snd (factors_ceq u _ _) (p i)).
  Qed.

  Definition factors_catom {n : nat} {a : C} (u : hom a (pw n)) (P : fol_pred Sg)
    (ts : Fin (fol_pred_arity P) -> term Sg n)
    : FactorsThrough u (cinterp M (catom P ts))
      <-> FactorsThrough (cat_comp u (ftuple tz PB X (fun i => rinterp_term M (ts i))))
            (rs_pred M P)
    := (pull_factors PB _, factors_pull PB _).

End Factor.

(** * 2. Models and soundness *)

Section Soundness.

  Context `{Funext} {C : PreCategory} {K : IsCoherentCategory C} {Sg : FolSig}
    (M : RegStructure (coh_regular K) Sg).

  Local Notation PB := (reg_pullbacks (coh_regular K)).
  Local Notation IM := (reg_images (coh_regular K)).
  Local Notation J := (coh_joins K).

  (** Every axiom holds in [M]. *)
  Definition CohModel (T : CohTheory Sg) : Type
    := forall (n : nat) (φ ψ : cform Sg n), T n φ ψ -> cinterp M φ ≤ cinterp M ψ.

  Definition coh_empty_model : CohModel (coh_empty_theory Sg) := fun _ _ _ e => Empty_rec e.

  Theorem coh_soundness (T : CohTheory Sg) (mT : CohModel T) {n : nat} {φ ψ : cform Sg n}
    (d : cderiv T φ ψ) : cinterp M φ ≤ cinterp M ψ.
  Proof.
    induction d.
    - exact (mT _ _ _ t).
    - exact (sub_le_refl _).
    - exact (sub_le_trans IHd1 IHd2).
    - exact (sub_le_trans (fst (cinterp_csubst M φ σ))
               (sub_le_trans (sub_pull_mono PB _ IHd) (snd (cinterp_csubst M ψ σ)))).
    - exact (sub_le_top _).
    - exact (sub_le_trans IHd (sub_meet_l PB _ _)).
    - exact (sub_le_trans IHd (sub_meet_r PB _ _)).
    - exact (sub_meet_glb PB IHd1 IHd2).
    - exact (sub_bot_le (coh_isinitial K) (coh_strict K) _).
    - exact (sub_le_trans IHd (sub_join_l J _ _)).
    - exact (sub_le_trans IHd (sub_join_r J _ _)).
    - exact (sub_join_lub J IHd1 IHd2).
    - exact (sub_meet_join_distr K _ _ _).
    - apply (snd (sub_exists_adj PB IM _ _ _)).
      exact (sub_le_trans IHd (fst (cinterp_cshift M p))).
    - refine (sub_le_trans _ (snd (cinterp_cshift M p))).
      exact (fst (sub_exists_adj PB IM _ _ _) IHd).
    - refine (sub_le_trans (fst (regular_frobenius (coh_regular K) _ _ _)) _).
      apply (sub_exists_mono IM).
      exact (sub_meet_mono PB (sub_le_refl _) (snd (cinterp_cshift M p))).
    - apply (snd (factors_ceq M _ t t)). reflexivity.
    - apply (snd (factors_ceq M _ t s)).
      exact (fst (factors_ceq M _ s t) (sub_le_refl _))^.
    - apply (snd (factors_ceq M _ s u)).
      exact (fst (factors_ceq M _ s t) (sub_meet_l PB _ _)
             @ fst (factors_ceq M _ t u) (sub_meet_r PB _ _)).
    - apply (snd (factors_ceq M _ _ _)).
      refine (assoc _ _ _ @ _ @ assoc' _ _ _).
      exact (ap (fun w => cat_comp w _)
               (ftuple_terms_path M _ s t (fst (factors_ceqs M _ s t) (sub_le_refl _)))).
    - apply (snd (factors_catom M _ P t)).
      refine (factors_path (fst (factors_catom M _ P s) (sub_meet_r PB _ _)) _).
      exact (ftuple_terms_path M _ s t (fst (factors_ceqs M _ s t) (sub_meet_l PB _ _))).
  Qed.

  (** A model of a regular theory is a model of it read as a coherent
      one. *)
  Lemma coh_model_of_reg (T : RegTheory Sg) (mT : RegModel M T) : CohModel (coh_of_reg T).
  Proof.
    intros n φ ψ [a [b [[t p] q]]]. destruct p, q.
    rewrite !cinterp_cform_of_rform. exact (mT _ _ _ t).
  Qed.

End Soundness.

Example coh_empty_model_unfold `{Funext} {C : PreCategory} {K : IsCoherentCategory C}
  {Sg : FolSig} (M : RegStructure (coh_regular K) Sg) {n : nat} (φ ψ : cform Sg n) (e : Empty)
  : coh_empty_model M n φ ψ e = Empty_rec e := idpath.

(** * 3. Sets *)

(** In sets, the relation read as equality is a model of
    [R(x₁, x₀) ⊢ x₁ = x₀] read as a coherent theory. *)
Definition hset_eq_coh_model `{Funext} (A : HSet)
  : CohModel (K := hset_coherent) (hset_eq_structure A) (coh_of_reg rel_eq_theory)
  := coh_model_of_reg (K := hset_coherent) (hset_eq_structure A) rel_eq_theory (hset_eq_model A).

(** So, by soundness, [R(x₁, x₀) ⊢ x₀ = x₁ ∨ ⊥] holds there. *)
Example hset_eq_coh_sym `{Funext} (A : HSet)
  : cinterp (K := hset_coherent) (hset_eq_structure A) (catom (Sg := rel_sig) tt tvar)
    ≤ cinterp (K := hset_coherent) (hset_eq_structure A)
        (cor (ceq (tvar var0) (tvar var1)) cbot : cform rel_sig 2)
  := coh_soundness _ (coh_of_reg rel_eq_theory) (hset_eq_coh_model A)
       (cd_or_inl _ _ _ _
          (cd_cut _ _ _ (coh_of_reg_ax rel_eq_theory _ _ rel_eq_theory_axiom)
             (cd_eq_sym _ _ _))).
