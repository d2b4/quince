(** Agreement at members for the unit and identity types. With
    [CwFTermAgree]'s predicates for two strict morphisms [G1 G2] from
    the term model that preserve its unit and identity structures:
    [N₁] and [tt] agree in every context, [I_A(a, b)] agrees where [a]
    and [b] do, and [r(a)] where [a] does. Each class is found as the
    term model's operation on the classes of the parts by the [pin_*]
    lemmas of [CwFTermUnitId], and agrees by [CwFMorAgreeUnitId].

    Original, toward the uniqueness half of Castellan, Clairambault and
    Dybjer, "Categories with families: unityped, simply typed,
    dependently typed", arXiv 1904.00827v2, Theorem 10 (page 43).

    Contents:
    1. The unit type
    2. Identity types

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFMorphism, CwFUnit,
    CwFIdentity, CwFMorUnitId, CwFCalculus, CwFCalculusBoundary,
    CwFTermClasses, CwFTermCategory, CwFTermTypes, CwFTermTerms,
    CwFTermModel, CwFTermUnitId, CwFMorAgree, CwFMorAgreeUnitId,
    CwFTermAgree; Categories Category, Functor; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFMorphism CwFUnit CwFIdentity
  CwFMorUnitId CwFCalculus CwFCalculusBoundary CwFTermClasses CwFTermCategory CwFTermTypes
  CwFTermTerms CwFTermModel CwFTermUnitId CwFMorAgree CwFMorAgreeUnitId CwFTermAgree.

Section AgreeUnitId.

  Context {u : Bool} `{Univalence} {C : PreCategory} {M : CwF C} `{IsHSet (cat_ob C)}
    (G1 G2 : CwFMor (term_cwf_u u) M).

  Local Notation AgreeTyAt := (AgreeTyAt G1 G2).
  Local Notation AgreeTmAt := (AgreeTmAt G1 G2).

  (** * 1. The unit type *)

  Section Unit.

    Context {U : UnitStr M} (hu1 : PreservesUnit G1 (term_unit_str_u u) U)
      (hu2 : PreservesUnit G2 (term_unit_str_u u) U).

    Lemma agree_ty_at_unit (Γ : RCtx) : AgreeTyAt Γ rt_unit.
    Proof.
      intros X T m mT. destruct (pin_path _ (pin_tunit X) mT).
      exact (agree_unit_ty G1 G2 hu1 hu2 X).
    Qed.

    Lemma agree_tm_at_tt (Γ : RCtx) : AgreeTmAt Γ rm_tt rt_unit.
    Proof.
      intros X T t m mT mt. destruct (pin_path _ (pin_tunit X) mT).
      destruct (pin_path _ (pin_pcl _ _ : PIn (ttt X) rm_tt) mt).
      exact (agree_tt G1 G2 hu1 hu2 X).
    Qed.

  End Unit.

  (** * 2. Identity types *)

  Section Id.

    Context {J : IdStr M} (hi1 : PreservesId G1 (term_id_str_u u) J)
      (hi2 : PreservesId G2 (term_id_str_u u) J).

    (** [I_A(a, b)], for [Γ ⊢ a : A] and [Γ ⊢ b : A]. *)
    Lemma agree_ty_at_id_ty {Γ : RCtx} {A : RTy} {a b : RTm} (da : TmWfU u Γ a A) (db : TmWfU u Γ b A)
      (ha : AgreeTmAt Γ a A) (hb : AgreeTmAt Γ b A)
      : AgreeTyAt Γ (rt_eq A a b).
    Proof.
      intros X T m mT. pose (mA := pin_tty_cl m (tm_eq_ty da)).
      destruct (pin_path _ (pin_teq mA (pin_ttm_cl m mA da) (pin_ttm_cl m mA db)) mT).
      exact (agree_id_ty G1 G2 hi1 hi2 (ha _ _ _ m mA (pin_ttm_cl m mA da))
               (hb _ _ _ m mA (pin_ttm_cl m mA db))).
    Qed.

    (** [r(a)], for [Γ ⊢ a : A]. *)
    Lemma agree_tm_at_refl {Γ : RCtx} {A : RTy} {a : RTm} (da : TmWfU u Γ a A)
      (ha : AgreeTmAt Γ a A)
      : AgreeTmAt Γ (rm_refl a) (rt_eq A a a).
    Proof.
      intros X T t m mT mt. pose (mA := pin_tty_cl m (tm_eq_ty da)).
      pose (ma := pin_ttm_cl m mA da).
      destruct (pin_path _ (pin_teq mA ma ma) mT), (pin_path _ (pin_trefl ma) mt).
      exact (agree_refl G1 G2 hi1 hi2 (ha _ _ _ m mA ma)).
    Qed.

  End Id.

End AgreeUnitId.
