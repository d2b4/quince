(** The two translations of [NaturalModelCwF] are inverse up to
    isomorphism. From a natural model [p : Tm -> Ty] to a cwf and back,
    the types, context extensions and projections are the same, and the
    total presheaf of the fibres of [p] is isomorphic to [Tm] over
    [Ty], sending [q_A] to [q_A]. From a cwf to a natural model and
    back, the same holds for the types and the comprehension, and the
    fibre of the first projection over [A] is isomorphic to the terms of
    [A], naturally on the category of elements of [Ty], again sending
    [q_A] to [q_A]. So a natural model is a category with families.

    Original, following Awodey, "Natural models of homotopy type
    theory", arXiv 1406.3219v4, Proposition 2 (page 5): the
    correspondence is stated there without proof. The terms agree up to
    isomorphism, not equality: equal presheaves of terms would need
    univalence for the sets of terms.

    Contents:
    1. From a natural model to a cwf and back
    2. From a cwf to a natural model and back

    Layer: TypeTheory.
    Dependencies: Categories Category, Functor, NaturalTransformation,
    Terminal, Elements, FunctorCategory, Iso, Presheaf; TypeTheory CwF,
    NaturalModel, NaturalModelCwF; Hierarchy Operations, Notations; HoTT
    Basics, Types, HFiber.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types HFiber.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Terminal Elements
  FunctorCategory Iso Presheaf.
From Quince.TypeTheory Require Import CwF NaturalModel NaturalModelCwF.

(** * 1. From a natural model to a cwf and back *)

Section NaturalModelRoundTrip.

  Context `{Funext} {C : PreCategory} (M : NaturalModel C) (one : C) (hone : IsTerminal one).

  Local Notation N := (cwf_nm (nm_cwf M one hone)).
  Local Notation p := (nm_typing M).

  Example nm_round_ty : nm_ty N = nm_ty M := idpath.

  Example nm_round_ext (Γ : C) (A : nm_ty M Γ) : nm_ext N Γ A = nm_ext M Γ A := idpath.

  Example nm_round_p (Γ : C) (A : nm_ty M Γ) : nm_p N Γ A = nm_p M Γ A := idpath.

  (** A type with a term typed by it is the term. *)
  Definition nm_round_tm_mor : NatTrans (nm_tm N) (nm_tm M).
  Proof.
    snapply (Build_NatTrans _ _ (nm_tm N) (nm_tm M) (fun Γ (z : nm_tm N Γ) => z.2.1)).
    intros Γ Δ s. reflexivity.
  Defined. (* data: the term of the fibre *)

  Lemma isequiv_nm_round_tm_mor (Γ : C) : IsEquiv (nm_round_tm_mor Γ).
  Proof. exact (isequiv_inverse (equiv_fibration_replacement (p Γ))). Qed.

  Definition nm_round_tm_iso : Iso (C := presheaf_precategory C) (nm_tm N) (nm_tm M)
    := iso_functor_hset_pointwise nm_round_tm_mor isequiv_nm_round_tm_mor.

  (** The isomorphism is over the types. *)
  Lemma nm_round_typing (Γ : C) (z : nm_tm N Γ) : p Γ (nm_round_tm_mor Γ z) = nm_typing N Γ z.
  Proof. exact z.2.2. Qed.

  Example nm_round_q (Γ : C) (A : nm_ty M Γ) : nm_round_tm_mor _ (nm_q N Γ A) = nm_q M Γ A
    := idpath.

End NaturalModelRoundTrip.

(** * 2. From a cwf to a natural model and back *)

Section CwFRoundTrip.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation N := (nm_cwf (cwf_nm M) (cwf_empty M) (cwf_empty_terminal M)).
  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  Example cwf_round_ty : cwf_ty N = Ty := idpath.

  Example cwf_round_ext (Γ : C) (A : Ty Γ) : cwf_ext N Γ A = cwf_ext M Γ A := idpath.

  Example cwf_round_p (Γ : C) (A : Ty Γ) : cwf_p N Γ A = cwf_p M Γ A := idpath.

  Lemma cwf_round_natural {a b : elements Ty} (g : hom a b) (x : Tm a)
    : fib_tm_fmor (cwf_nm M) g ((a.2; x); idpath)
      = ((b.2; @fmor _ _ Tm a b g x); idpath) :> cwf_tm N b.
  Proof.
    destruct a as [Γ A], b as [Δ B], g as [s e]. cbn in s, e |- *.
    apply path_sigma_hprop. destruct e. reflexivity.
  Qed.

  (** A term of [A] is a type with a term of it, the type [A]. *)
  Definition cwf_round_tm_mor : NatTrans Tm (cwf_tm N).
  Proof.
    snapply (Build_NatTrans _ _ Tm (cwf_tm N) (fun a (x : Tm a) => ((a.2; x); idpath))).
    intros a b g. apply path_forall. intro x. exact (cwf_round_natural g x)^.
  Defined. (* data: the inclusion of the terms of [A] in the fibre over [A] *)

  Lemma isequiv_cwf_round_tm_mor (a : elements Ty) : IsEquiv (cwf_round_tm_mor a).
  Proof. exact (equiv_isequiv (hfiber_fibration a.2 (fun B => Tm (a.1; B)))). Qed.

  Definition cwf_round_tm_iso
    : Iso (C := functor_precategory (elements Ty) hset_precategory) Tm (cwf_tm N)
    := iso_functor_hset_pointwise cwf_round_tm_mor isequiv_cwf_round_tm_mor.

  Example cwf_round_q (Γ : C) (A : Ty Γ)
    : cwf_round_tm_mor _ (cwf_q M Γ A) = cwf_q N Γ A := idpath.

End CwFRoundTrip.
