(** Soundness of first-order logic: a sequent derivable from a
    first-order theory holds in every model of the theory in a Heyting
    category. A structure is a model of a theory ([FoModel]) when each
    axiom [φ ⊢_n ψ] has [⟦φ⟧ ≤ ⟦ψ⟧] as subobjects of [X^n], with
    [⟦-⟧ = fointerp]; then every derivation of [φ ⊢_n ψ] gives
    [⟦φ⟧ ≤ ⟦ψ⟧] ([fo_soundness]).

    The rules shared with the coherent calculus are checked as in
    [Logic/CoherentSoundness], with the substitution lemma
    [fointerp_fosubst] and its weakening instance [fointerp_foshift].
    The equality rules are coherent sequents between coherent formulas,
    so they hold by [coh_soundness] for the empty theory, read through
    [fointerp_foform_of_cform] ([fointerp_le_of_cderiv]). The new
    rules: [→] is the implication [sub_imp], right adjoint to meeting
    ([sub_imp_intro], [sub_imp_elim]), and [∀] the right adjoint
    [sub_forall] to pulling back along the projection
    ([sub_forall_univ], [sub_forall_adj]). A model of a coherent theory
    is a model of it read as a first-order one ([fo_model_of_coh]), so
    in sets ([hset_heyting]) the relation read as equality satisfies
    [⊤ ⊢_0 ∀∀. R(x₁, x₀) → x₁ = x₀] ([hset_eq_foall]), derived from the
    axiom [R(x₁, x₀) ⊢_2 x₁ = x₀] by [→]- and [∀]-introduction.

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Lemma 4.3.3 (Soundness), p. 249, for first-order
    logic in a first-order fibration, and Theorem 4.5.5 and its proof,
    pp. 267-268, that the subobject fibration of a Heyting category
    (Jacobs's logos) is one; and [Logic/CoherentSoundness] for the
    shape of the proof.

    Contents:
    1. Models and soundness
    2. Coherent models
    3. Sets

    Layer: Logic.
    Dependencies: FirstOrderSemantics, FirstOrderCalculus,
    FirstOrderSyntax, CoherentSoundness, CoherentSemantics,
    CoherentCalculus, CoherentSyntax, HeytingCategory, HSetHeyting,
    CoherentCategory, RegularSoundness, RegularSemantics,
    RegularCalculus, RegularSyntax, RegularCategory, FinitePowers,
    Syntax, Subobject, SubobjectPullback, SubobjectImage,
    SubobjectExists; TypeTheory Binding; Categories Category; Hierarchy
    FinSets, Notations, Orders; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Notations Orders.
From Quince.TypeTheory Require Import Binding.
From Quince.Categories Require Import Category.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus CoherentSyntax
  CoherentCalculus FirstOrderSyntax FirstOrderCalculus Subobject SubobjectPullback
  SubobjectImage SubobjectExists RegularCategory CoherentCategory HeytingCategory
  HSetHeyting FinitePowers RegularSemantics RegularSoundness CoherentSemantics
  CoherentSoundness FirstOrderSemantics.

Local Open Scope hierarchy_scope.

(** * 1. Models and soundness *)

Section Soundness.

  Context `{Funext} {C : PreCategory} {K : IsHeytingCategory C} {Sg : FolSig}
    (M : RegStructure (coh_regular (hey_coherent K)) Sg).

  Local Notation KC := (hey_coherent K).
  Local Notation PB := (reg_pullbacks (coh_regular KC)).
  Local Notation IM := (reg_images (coh_regular KC)).
  Local Notation J := (coh_joins KC).
  Local Notation F := (hey_foralls K).

  (** Every axiom holds in [M]. *)
  Definition FoModel (T : FoTheory Sg) : Type
    := forall (n : nat) (φ ψ : foform Sg n), T n φ ψ -> fointerp M φ ≤ fointerp M ψ.

  Definition fo_empty_model : FoModel (fo_empty_theory Sg) := fun _ _ _ e => Empty_rec e.

  (** A coherent sequent derivable from no axioms holds for the
      formulas read as first-order ones. *)
  Lemma fointerp_le_of_cderiv {n : nat} {φ ψ : cform Sg n}
    (d : cderiv (coh_empty_theory Sg) φ ψ)
    : fointerp M (foform_of_cform φ) ≤ fointerp M (foform_of_cform ψ).
  Proof.
    rewrite !fointerp_foform_of_cform.
    exact (coh_soundness M _ (coh_empty_model M) d).
  Qed.

  Theorem fo_soundness (T : FoTheory Sg) (mT : FoModel T) {n : nat} {φ ψ : foform Sg n}
    (d : foderiv T φ ψ) : fointerp M φ ≤ fointerp M ψ.
  Proof.
    induction d.
    - exact (mT _ _ _ t).
    - exact (sub_le_refl _).
    - exact (sub_le_trans IHd1 IHd2).
    - exact (sub_le_trans (fst (fointerp_fosubst M φ σ))
               (sub_le_trans (sub_pull_mono PB _ IHd) (snd (fointerp_fosubst M ψ σ)))).
    - exact (sub_le_top _).
    - exact (sub_le_trans IHd (sub_meet_l PB _ _)).
    - exact (sub_le_trans IHd (sub_meet_r PB _ _)).
    - exact (sub_meet_glb PB IHd1 IHd2).
    - exact (sub_bot_le (coh_isinitial KC) (coh_strict KC) _).
    - exact (sub_le_trans IHd (sub_join_l J _ _)).
    - exact (sub_le_trans IHd (sub_join_r J _ _)).
    - exact (sub_join_lub J IHd1 IHd2).
    - apply (sub_imp_intro F).
      exact (sub_le_trans (sub_meet_glb PB (sub_meet_r PB _ _) (sub_meet_l PB _ _)) IHd).
    - exact (sub_le_trans (sub_meet_glb PB IHd2 IHd1) (sub_imp_elim F _ _)).
    - apply (snd (sub_exists_adj PB IM _ _ _)).
      exact (sub_le_trans IHd (fst (fointerp_foshift M p))).
    - refine (sub_le_trans _ (snd (fointerp_foshift M p))).
      exact (fst (sub_exists_adj PB IM _ _ _) IHd).
    - apply (sub_forall_univ F).
      exact (sub_le_trans (snd (fointerp_foshift M p)) IHd).
    - refine (sub_le_trans (fst (fointerp_foshift M p)) _).
      exact (fst (sub_forall_adj F _ _ _) IHd).
    - exact (fointerp_le_of_cderiv (cd_eq_refl t)).
    - exact (fointerp_le_of_cderiv (cd_eq_sym _ s t)).
    - exact (fointerp_le_of_cderiv (cd_eq_trans _ s t u)).
    - rewrite <- foform_of_cform_ceqs.
      exact (fointerp_le_of_cderiv (cd_eq_func _ f s t)).
    - rewrite <- foform_of_cform_ceqs.
      exact (fointerp_le_of_cderiv (cd_eq_pred _ P s t)).
  Qed.

  (** * 2. Coherent models *)

  (** A model of a coherent theory is a model of it read as a
      first-order one. *)
  Lemma fo_model_of_coh (T : CohTheory Sg) (mT : CohModel M T) : FoModel (fo_of_coh T).
  Proof.
    intros n φ ψ [a [b [[t p] q]]]. destruct p, q.
    rewrite !fointerp_foform_of_cform. exact (mT _ _ _ t).
  Qed.

End Soundness.

Example fo_empty_model_unfold `{Funext} {C : PreCategory} {K : IsHeytingCategory C}
  {Sg : FolSig} (M : RegStructure (coh_regular (hey_coherent K)) Sg) {n : nat}
  (φ ψ : foform Sg n) (e : Empty)
  : fo_empty_model M n φ ψ e = Empty_rec e := idpath.

(** * 3. Sets *)

(** In sets, the relation read as equality is a model of
    [R(x₁, x₀) ⊢ x₁ = x₀] read as a first-order theory. *)
Definition hset_eq_fo_model `{Funext} (A : HSet)
  : FoModel (K := hset_heyting) (hset_eq_structure A) (fo_of_coh (coh_of_reg rel_eq_theory))
  := fo_model_of_coh (K := hset_heyting) (hset_eq_structure A) (coh_of_reg rel_eq_theory)
       (hset_eq_coh_model A).

(** So, by soundness, [⊤ ⊢_0 ∀∀. R(x₁, x₀) → x₁ = x₀] holds there. *)
Example hset_eq_foall `{Funext} (A : HSet)
  : sub_top _
    ≤ fointerp (K := hset_heyting) (hset_eq_structure A)
        (foall (foall (foimp (foatom (Sg := rel_sig) tt tvar) (foeq (tvar var1) (tvar var0))))
         : foform rel_sig 0)
  := fo_soundness (K := hset_heyting) (hset_eq_structure A) (fo_of_coh (coh_of_reg rel_eq_theory))
       (hset_eq_fo_model A) (φ := fotop)
       (fod_all_intro _ _ _ (fod_all_intro _ _ _ (fod_imp_intro _ _ _ _
          (fod_cut _ _ _ (fod_and_r _ _ _ _ (fod_refl _))
             (foderiv_of_cderiv _ (coh_of_reg_ax rel_eq_theory _ _ rel_eq_theory_axiom)))))).
