(** Agreement at members for Π-types. With [CwFTermAgree]'s predicates
    for two strict morphisms [G1 G2] from the term model that preserve
    its Π-structure: [Π(A, B)] agrees where [A] and [B] do, [λ_A(b)]
    where [A] and [b] do, and [λ⁻¹_B(c)] where [A], [B] and [c] do. The
    classes come from [pin_tpi], [pin_tlam] and [pin_tunlam]; the
    agreement from [CwFMorAgreePi].

    Original, toward the uniqueness half of Castellan, Clairambault and
    Dybjer, "Categories with families: unityped, simply typed,
    dependently typed", arXiv 1904.00827v2, Theorem 10 (page 43).

    Contents:
    1. Π-types, λ and λ⁻¹

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFMorphism, CwFPi, CwFMorPi,
    CwFCalculus, CwFCalculusBoundary, CwFTermClasses, CwFTermCategory,
    CwFTermTypes, CwFTermTerms, CwFTermModel, CwFTermPi, CwFTermLam,
    CwFMorAgree, CwFMorAgreePi, CwFTermAgree; Categories Category,
    Functor; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFMorphism CwFPi CwFMorPi CwFCalculus
  CwFCalculusBoundary CwFTermClasses CwFTermCategory CwFTermTypes CwFTermTerms CwFTermModel
  CwFTermPi CwFTermLam CwFMorAgree CwFMorAgreePi CwFTermAgree.

Section AgreePi.

  Context {u : Bool} `{Univalence} {C : PreCategory} {M : CwF C} `{IsHSet (cat_ob C)}
    (G1 G2 : CwFMor (term_cwf_u u) M) {P : PiStr M} (h1 : PreservesPi G1 (term_pi_str_u u) P)
    (h2 : PreservesPi G2 (term_pi_str_u u) P).

  Local Notation AgreeCtxAt := (AgreeCtxAt G1 G2).
  Local Notation AgreeTyAt := (AgreeTyAt G1 G2).
  Local Notation AgreeTmAt := (AgreeTmAt G1 G2).

  (** * 1. Π-types, λ and λ⁻¹ *)

  (** [Π(A, B)], for [Γ · A ⊢ B]. *)
  Lemma agree_ty_at_pi {Γ : RCtx} {A B : RTy} (dB : TyWfU u (rc_ext Γ A) B)
    (hA : AgreeTyAt Γ A) (hB : AgreeTyAt (rc_ext Γ A) B)
    : AgreeTyAt Γ (rt_pi A B).
  Proof.
    intros X T m mT. pose (mA := pin_tty_cl m (ctx_ext_wf_ty (ty_eq_ctx dB))).
    pose (m' := cin_text m mA). pose (mB := pin_tty_cl m' dB).
    destruct (pin_path _ (pin_tpi mA mB) mT).
    exact (agree_pi_ty G1 G2 h1 h2 (hA _ _ m mA) (hB _ _ m' mB)).
  Qed.

  (** [λ_A(b)], for [Γ · A ⊢ b : B]. *)
  Lemma agree_tm_at_lam {Γ : RCtx} {A B : RTy} {b : RTm} (db : TmWfU u (rc_ext Γ A) b B)
    (hA : AgreeTyAt Γ A) (hb : AgreeTmAt (rc_ext Γ A) b B)
    : AgreeTmAt Γ (rm_lam A b) (rt_pi A B).
  Proof.
    intros X T t m mT mt. pose (dB := tm_eq_ty db).
    pose (mA := pin_tty_cl m (ctx_ext_wf_ty (ty_eq_ctx dB))).
    pose (m' := cin_text m mA). pose (mB := pin_tty_cl m' dB).
    pose (mb := pin_ttm_cl m' mB db).
    destruct (pin_path _ (pin_tpi mA mB) mT), (pin_path _ (pin_tlam mA mb) mt).
    exact (agree_lam G1 G2 h1 h2 (hA _ _ m mA) (hb _ _ _ m' mB mb)).
  Qed.

  (** [λ⁻¹_B(c)], for [Γ · A ⊢ B] and [Γ ⊢ c : Π(A, B)]. *)
  Lemma agree_tm_at_unlam {Γ : RCtx} {A B : RTy} {c : RTm} (dB : TyWfU u (rc_ext Γ A) B)
    (dc : TmWfU u Γ c (rt_pi A B)) (hΓ : AgreeCtxAt Γ) (hA : AgreeTyAt Γ A)
    (hB : AgreeTyAt (rc_ext Γ A) B) (hc : AgreeTmAt Γ c (rt_pi A B))
    : AgreeTmAt (rc_ext Γ A) (rm_unlam B c) B.
  Proof.
    intros Y T t n mT mt. pose (m := cin_cl Γ (tm_eq_ctx dc)).
    pose (mA := pin_tty_cl m (ctx_ext_wf_ty (ty_eq_ctx dB))).
    pose (m' := cin_text m mA). pose (mB := pin_tty_cl m' dB).
    pose (mP := pin_tpi mA mB). pose (mc := pin_ttm_cl m mP dc).
    destruct (pin_path _ m' n), (pin_path _ mB mT), (pin_path _ (pin_tunlam mB mc) mt).
    exact (agree_unlam G1 G2 h1 h2 (hΓ _ m) (hA _ _ m mA) (hB _ _ m' mB) (hc _ _ _ m mP mc)).
  Qed.

End AgreePi.
