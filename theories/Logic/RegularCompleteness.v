(** The generic structure [U] of [Logic/RegularGeneric] is a
    conservative model of [T], and regular logic is complete for
    models in regular categories: Butz's Proposition 6.4. In [R(T)],
    [{x̄ | φ} ≤ {x̄ | ψ}] as subobjects of [X^n] exactly when [φ ⊢ ψ]
    merely ([rt_sub_le_iff]): an arrow witnessing the order, read
    through the comparison, is the inclusion of [{x̄ | φ}] factored
    through [{x̄ | ψ}], so [φ(x̄) ∧ x̄ = x̄' ⊢ ψ(x̄')], and [φ ⊢ ψ] by
    Butz's Lemma 6.2 (iii) ([rd_incl_of_functional]). With
    [rinterp_generic], [⟦φ⟧ ≤ ⟦ψ⟧] in [U] exactly when [φ ⊢ ψ] merely
    ([rinterp_generic_le_iff]); so [U] is a model of [T]
    ([rt_generic_model]) in which only derivable sequents hold
    ([rt_generic_conservative]). A sequent valid in every model in
    every regular category ([RegValid]) is then derivable
    ([reg_completeness]), and with soundness validity is derivability
    ([reg_valid_iff]).

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 6, p. 30,
    Proposition 6.4 and the paragraph before it. [R(T)]'s pullbacks
    and images exist only merely (Logic/RegularSynRegular.v), and
    Butz's regular categories have their structure chosen; so [U] is
    built in any regular category [R(T)] embeds into fully faithfully,
    onto objects merely ([reg_completeness_at]), and completeness
    takes [R(T)] with classes of formulas as objects, which is regular
    with no choice (Logic/RegularClassRegular.v), so it assumes no
    regular structure ([reg_completeness]).

    Contents:
    1. U is a conservative model
    2. Completeness
    3. Examples

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Categories Require Import Category Functor Iso FullyFaithfulPullbacks.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularFunctional
  RegularPullback RegularMonic Subobject SubobjectStable RegularCategory RegularSemantics
  RegularSoundness RegularSynCat RegularGenericPower RegularGeneric RegularInclFactor
  RegularGenericForm RegularGenericExists SubobjectImage SubobjectFullyFaithful
  RegularClassCat RegularClassRegular.

Local Open Scope hierarchy_scope.

(** * 1. U is a conservative model *)

Section Conservative.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {D : PreCategory} (R : IsRegular D)
    (E : FFOnto (rt_cat T) D).

  Local Notation U := (rt_generic T R E).

  (** [{x̄ | φ} ≤ {x̄ | ψ}] in [X^n] exactly when [φ ⊢ ψ]. *)
  Lemma rt_sub_le_iff {n : nat} (φ ψ : rform Sg n)
    : rt_sub T R E φ ≤ rt_sub T R E ψ <-> merely (rderiv T φ ψ).
  Proof.
    pose (p := assoc' _ _ _ @ ap (cat_comp _) (iso_sect (isiso_rt_cmp T R E n)) @ id_right _
               : cat_comp (sub_mor (rt_sub T R E φ)) (iso_inv (isiso_rt_cmp T R E n))
                 = fmor (ffo_functor E) (sub_mor (rt_incl T φ))).
    split.
    - intro le.
      pose proof (fst (factors_ff_iff E _ _)
                    (factors_path (fst (factors_rt_sub_iff T R E _ ψ) le) p)) as g.
      refine (Trunc_functor _ _ (fst (factors_rt_incl_iff T (rfun_incl T (rd_top φ)) ψ) g)).
      exact (fun d => rd_incl_of_functional T (rf_cod_change T (rid_functional T φ) d)).
    - apply Trunc_rec; intro d.
      apply (snd (factors_rt_sub_iff T R E _ ψ)).
      refine (factors_path _ p^).
      apply (snd (factors_ff_iff E _ _)).
      exact (factors_rt_incl_deriv T d _ (sub_le_refl (rt_incl T φ))).
  Qed.

  Theorem rinterp_generic_le_iff {n : nat} (φ ψ : rform Sg n)
    : rinterp U φ ≤ rinterp U ψ <-> merely (rderiv T φ ψ).
  Proof.
    refine (iff_compose _ (rt_sub_le_iff φ ψ)).
    split.
    - intro le.
      exact (sub_le_trans (snd (rinterp_generic T R E φ))
               (sub_le_trans le (fst (rinterp_generic T R E ψ)))).
    - intro le.
      exact (sub_le_trans (fst (rinterp_generic T R E φ))
               (sub_le_trans le (snd (rinterp_generic T R E ψ)))).
  Qed.

  (** Butz's Proposition 6.4: [U] is a model of [T] ... *)
  Theorem rt_generic_model : RegModel U T.
  Proof. intros n φ ψ t. exact (snd (rinterp_generic_le_iff φ ψ) (tr (rd_ax φ ψ t))). Qed.

  (** ... and conservative. *)
  Theorem rt_generic_conservative {n : nat} {φ ψ : rform Sg n}
    : rinterp U φ ≤ rinterp U ψ -> merely (rderiv T φ ψ).
  Proof. exact (fst (rinterp_generic_le_iff φ ψ)). Qed.

End Conservative.

(** * 2. Completeness *)

(** [φ ⊢ ψ] holds in every model of [T] in every regular category. *)
Definition RegValid {Sg : FolSig} (T : RegTheory Sg) {n : nat} (φ ψ : rform Sg n) : Type
  := forall (C : PreCategory) (R : IsRegular C) (M : RegStructure R Sg),
       RegModel M T -> rinterp M φ ≤ rinterp M ψ.

(** Completeness from any regular category R(T) embeds into, such as
    R(T) itself with a regular structure ([ffo_identity]). *)
Theorem reg_completeness_at {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {D : PreCategory}
  (R : IsRegular D) (E : FFOnto (rt_cat T) D) {n : nat} {φ ψ : rform Sg n}
  (v : RegValid T φ ψ) : merely (rderiv T φ ψ).
Proof. exact (rt_generic_conservative T R E (v _ R _ (rt_generic_model T R E))). Qed.

(** R(T) with classes as objects, which R(T) embeds into. *)
Definition rtc_ffonto {Sg : FolSig} (T : RegTheory Sg) `{Univalence}
  : FFOnto (rt_cat T) (rtc_cat T)
  := Build_FFOnto (rt_cls_functor T) (fully_faithful_rt_cls T) (rt_cls_surj T).

(** Butz's Proposition 6.4, "in particular": completeness, with no
    regular structure assumed, in R(T) on classes ([rtc_regular]). *)
Theorem reg_completeness {Sg : FolSig} (T : RegTheory Sg) `{Univalence}
  {n : nat} {φ ψ : rform Sg n} (v : RegValid T φ ψ) : merely (rderiv T φ ψ).
Proof. exact (reg_completeness_at T (rtc_regular T) (rtc_ffonto T) v). Qed.

(** With soundness, Butz's Lemma 4.1. *)
Corollary reg_valid_iff {Sg : FolSig} (T : RegTheory Sg) `{Univalence}
  {n : nat} (φ ψ : rform Sg n) : RegValid T φ ψ <-> merely (rderiv T φ ψ).
Proof.
  split.
  - exact (reg_completeness T).
  - intros d C R' M mT. revert d. apply Trunc_rec. exact (reg_soundness M T mT).
Qed.

(** * 3. Examples *)

(** Every sequent [φ ⊢ φ] is valid, by reflexivity in each model. *)
Example reg_valid_refl {Sg : FolSig} (T : RegTheory Sg) {n : nat} (φ : rform Sg n)
  : RegValid T φ φ := fun _ _ _ _ => sub_le_refl _.

(** In the generic model on classes, [⊤ ≤ ⊤] holds, and so [⊤ ⊢ ⊤]
    merely. *)
Example rt_generic_top {Sg : FolSig} (T : RegTheory Sg) `{Univalence}
  {n : nat} : merely (rderiv T (rtop (n := n)) rtop)
  := rt_generic_conservative T (rtc_regular T) (rtc_ffonto T) (sub_le_refl _).

Example rtc_ffonto_functor {Sg : FolSig} (T : RegTheory Sg) `{Univalence}
  : ffo_functor (rtc_ffonto T) = rt_cls_functor T := idpath.

(** A regular structure on [R(T)] itself gives completeness too, along
    the identity. *)
Example reg_completeness_rt {Sg : FolSig} (T : RegTheory Sg) `{Univalence}
  (R : IsRegular (rt_cat T)) {n : nat} {φ ψ : rform Sg n} (v : RegValid T φ ψ)
  : merely (rderiv T φ ψ)
  := reg_completeness_at T R (ffo_identity _) v.
