(** Derivations for covers in R(T). For a functional [φ] from [p] to
    [q] with [q ⊢ ∃x̄ φ(x̄, ȳ)], and a functional [h] from [p] to [r]
    that agrees on the kernel pair of [φ], the composite [φ° ; h],
    [∃x̄ (φ(x̄, ȳ) ∧ h(x̄, z̄))], is functional from [q] to [r]: its
    domain and totality come from those of the factors, the converse
    [φ°] total by the hypothesis, and it is single-valued because two
    witnesses [x̄₁], [x̄₂] for one [ȳ] lie in the kernel pair, where [h]
    takes the same values. Then [φ ; (φ° ; h) ⊢ h], and any [v] with
    [h ⊢ φ ; v] has [φ° ; h ⊢ v]. These are the triangle and the
    uniqueness for [{φ}] as a coequalizer (Logic/RegularCoverEpi.v).

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), Lemma 6.2 (ii)
    (p. 28), whose proof he leaves as an exercise.

    Contents:
    1. The converse at terms
    2. Agreement on the kernel pair, at terms
    3. The composite through the converse is functional
    4. The triangle and uniqueness
    5. Examples

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, RegularCalculus,
    RegularDerived, RegularBlock, RegularFunctional, RegularCompose,
    RegularLaws, RegularProduct, RegularPullback; TypeTheory Binding,
    Substitution; Hierarchy FinSets, FinBlocks; HoTT Basics, Types,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularDerived RegularBlock
  RegularFunctional RegularCompose RegularLaws RegularProduct RegularPullback.

(** * 1. The converse at terms *)

Section Converse.

  Context {Sg : FolSig} `{Funext}.

  Lemma rconv_at {m k N : nat} (φ : rform Sg (k + m)%nat) (X : Fin m -> term Sg N)
    (Y : Fin k -> term Sg N)
    : rsubst (rconv φ) (fin_app m k X Y) = rsubst φ (fin_app k m Y X).
  Proof. unfold rconv; apply rsubst_rsubst_pw; blk_pw. Qed.

  Context (T : RegTheory Sg).

  (** [γ(X̄, Ȳ) ∧ χ(Ȳ, Z̄) ⊢ (γ ; χ)(X̄, Z̄)]. *)
  Definition rd_rcomp_intro_at {m k l N : nat} (γ : rform Sg (k + m)%nat) (χ : rform Sg (l + k)%nat)
    (X : Fin m -> term Sg N) (Y : Fin k -> term Sg N) (Z : Fin l -> term Sg N)
    : rderiv T (rand (rsubst γ (fin_app k m Y X)) (rsubst χ (fin_app l k Z Y)))
        (rsubst (rcomp γ χ) (fin_app l m Z X)).
  Proof.
    refine (rd_cut _ _ _ _ (rd_exs_intro_at T k _ Y (fin_app l m Z X))).
    refine (transport (rderiv T _) (ap011 rand (rsubst_rsubst_pw γ _ _ (fin_app k m Y X) _)
                                       (rsubst_rsubst_pw χ _ _ (fin_app l k Z Y) _))^ (rd_refl _)).
    all: blk_pw.
  Defined. (* data: a derivation, which the single-valuedness uses *)

  Context {m k : nat} {p : rform Sg m} {q : rform Sg k} {φ : rform Sg (k + m)%nat}
    (fφ : RFunctional T p q φ).

  (** The domain of the converse: [φ°(ȳ, x̄) ⊢ q(ȳ) ∧ p(x̄)]. *)
  Definition rd_conv_dom : rderiv T (rconv φ) (rand (rwk m q) (rsubst p (bvar m k))).
  Proof.
    refine (rd_cut _ _ _ (rd_subst _ _ (fin_app k m (ovar m k) (bvar m k)) (rf_dom T _ _ _ fφ)) _).
    refine (transport (fun ψ => rderiv T ψ _)
              (ap011 rand (rsubst_rsubst_pw p _ _ (bvar m k) _)
                 (rsubst_rsubst_pw q _ _ (ovar m k) _))^ (rd_and_comm T _ _)).
    all: intro; blk_simp.
  Defined. (* data: a derivation, which the composite's domain uses *)

End Converse.

(** * 2. Agreement on the kernel pair, at terms *)

Section KernelPair.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext} {m k l : nat} {φ : rform Sg (k + m)%nat}
    {h : rform Sg (l + m)%nat}
    (kp : rderiv T (rcomp (rgraph (rpb_form φ φ) (bvar m m)) h)
            (rcomp (rgraph (rpb_form φ φ) (ovar m m)) h)).

  (** [P(X̄, X̄') ∧ h(X̄', Z̄) ⊢ h(X̄, Z̄)], with [P] the kernel pair:
      the equation [π₂ ; h = π₁ ; h] with both graphs opened. *)
  Definition rd_kp_at {N : nat} (X X' : Fin m -> term Sg N) (Z : Fin l -> term Sg N)
    : rderiv T (rand (rsubst (rpb_form φ φ) (fin_app m m X' X)) (rsubst h (fin_app l m Z X')))
        (rsubst h (fin_app l m Z X)).
  Proof.
    pose proof (rd_subst _ _ (fin_app l (m + m) Z (fin_app m m X' X))
                  (rd_cut _ _ _ (rd_graph_comp_intro T _ _ _)
                     (rd_cut _ _ _ kp (rd_cut _ _ _ (rd_graph_comp_elim T _ _ _) (rd_and_snd T _ _)))))
      as d.
    refine (transport (fun ψ => rderiv T ψ _)
              (ap011 rand (rsubst_rsubst_pw _ _ _ (fin_app m m X' X) _)
                 (rsubst_rsubst_pw h _ _ (fin_app l m Z X') _))
              (transport (rderiv T _) (rsubst_rsubst_pw h _ _ (fin_app l m Z X) _) d)).
    all: try (intro; blk_simp); blk_pw.
  Defined. (* data: a derivation, which single-valuedness and the triangle use *)

End KernelPair.

(** * 3. The composite through the converse is functional *)

Section Functional.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext} {m k l : nat} {p : rform Sg m}
    {q : rform Sg k} {r : rform Sg l} {φ : rform Sg (k + m)%nat} {h : rform Sg (l + m)%nat}
    (fφ : RFunctional T p q φ) (fh : RFunctional T p r h)
    (kp : rderiv T (rcomp (rgraph (rpb_form φ φ) (bvar m m)) h)
            (rcomp (rgraph (rpb_form φ φ) (ovar m m)) h)).

  (** [φ(x̄₂, ȳ) ∧ h(x̄₂, z̄₂) ∧ φ(x̄₁, ȳ) ∧ h(x̄₁, z̄₁) ⊢ z̄₁ = z̄₂]:
      [x̄₁], [x̄₂] lie in the kernel pair, so [h(x̄₂, z̄₁)], and [h] is
      single-valued. *)
  Definition rd_cover_core {N : nat} (X1 X2 : Fin m -> term Sg N) (Y : Fin k -> term Sg N)
    (Z1 Z2 : Fin l -> term Sg N)
    : rderiv T (rand (rand (rsubst φ (fin_app k m Y X2)) (rsubst h (fin_app l m Z2 X2)))
                  (rand (rsubst φ (fin_app k m Y X1)) (rsubst h (fin_app l m Z1 X1))))
        (reqs Z1 Z2).
  Proof.
    refine (rd_cut _ _ _ (rd_and_intro T _ _ _ _ (rd_cut _ _ _ (rd_and_fst T _ _) (rd_and_snd T _ _)))
              (rd_single_at T (rf_single T _ _ _ fh) Z2 Z1 X2)).
    refine (rd_cut _ _ _ (rd_and_intro T _ _ _ _ (rd_cut _ _ _ (rd_and_snd T _ _) (rd_and_snd T _ _)))
              (rd_kp_at T kp X2 X1 Z1)).
    refine (rd_cut _ _ _ _ (rd_rcomp_intro_at T φ (rconv φ) X2 Y X1)).
    refine (transport (fun ψ => rderiv T _ (rand _ ψ)) (rconv_at φ X1 Y)^ _).
    exact (rd_and_intro T _ _ _ (rd_cut _ _ _ (rd_and_fst T _ _) (rd_and_fst T _ _))
             (rd_cut _ _ _ (rd_and_snd T _ _) (rd_and_fst T _ _))).
  Defined. (* data: a derivation, which single-valuedness uses *)

  Definition rd_cover_single : RCompCore T (γ := rconv φ) (χ := h).
  Proof.
    unfold RCompCore.
    refine (transport (fun ψ => rderiv T ψ _)
              (ap011 rand (ap011 rand (rconv_at φ _ _) idpath)
                 (ap011 rand (rconv_at φ _ _) idpath))^ (rd_cover_core _ _ _ _ _)).
  Defined. (* data: a derivation, which the mediating map uses *)

  (** [φ° ; h] is functional from [q] to [r] when [q ⊢ ∃x̄ φ]. *)
  Definition rcover_functional (cov : rderiv T q (rexs m (rconv φ)))
    : RFunctional T q r (rcomp (rconv φ) h)
    := Build_RFunctional T _ _ q r _ (rd_rcomp_dom T (rd_conv_dom T fφ) (rf_dom T _ _ _ fh))
         (rd_rcomp_total T (rd_conv_dom T fφ) cov (rf_total T _ _ _ fh))
         (rd_rcomp_single T rd_cover_single).

  (** * 4. The triangle and uniqueness *)

  (** [φ ; (φ° ; h) ⊢ (φ ; φ°) ; h ⊢ h]: the kernel pair carries [h]
      back. *)
  Definition rd_cover_triangle : rderiv T (rcomp φ (rcomp (rconv φ) h)) h.
  Proof.
    refine (rd_cut _ _ _ (rd_rcomp_assoc_inv T φ (rconv φ) h) (rd_exs_elim T m _ _ _)).
    refine (transport (rderiv T _) _ (rd_kp_at T kp (blk3 m l m) (blk1 m l m) (blk2 m l m))).
    apply rsubst_ext; blk_pw.
  Defined. (* data: a derivation, which the coequalizer's triangle uses *)

  (** [h ⊢ φ ; v] gives [φ° ; h ⊢ v]: the witness of [φ ; v] is [ȳ],
      by single-valuedness of [φ]. *)
  Definition rd_cover_unique {v : rform Sg (l + k)%nat} (hv : rderiv T h (rcomp φ v))
    : rderiv T (rcomp (rconv φ) h) v.
  Proof.
    refine (rd_exs_elim T m _ _ _).
    refine (rd_cut _ _ _ _ (transport (rderiv T _) _
              (rd_rcomp_cancel T (rf_single T _ _ _ fφ) v (blk1 m l k) (blk3 m l k) (blk2 m l k)))).
    - refine (rd_and_intro T _ _ _ (rd_cut _ _ _ (rd_and_snd T _ _) (rd_subst _ _ _ hv)) _).
      exact (transport (rderiv T _) (rconv_at φ _ _) (rd_and_fst T _ _)).
    - apply rsubst_ext; blk_pw.
  Defined. (* data: a derivation, which the coequalizer's uniqueness uses *)

End Functional.

(** * 5. Examples *)

(** The composite through the converse, in one variable on each side,
    binds the one variable of [x̄]. *)
Example rcomp_conv_unfold {Sg : FolSig} (φ : rform Sg (1 + 1)%nat) (h : rform Sg (1 + 1)%nat)
  : rcomp (rconv φ) h
    = rexs 1 (rand (rsubst (rconv φ) (fin_app 1 1 (blk1 1 1 1) (blk3 1 1 1)))
                 (rsubst h (fin_app 1 1 (blk2 1 1 1) (blk1 1 1 1))))
  := idpath.
