(** Universes in a category with families, Tarski style. A universe is
    a type [U] in every context, stable under substitution, with a
    decoding [El] sending a term [a] of [U] in [Γ], a code, to a type
    [El a] in [Γ], also stable under substitution: [(El a)[s]] is
    [El (a[s])]. A universe contains the unit type when it has a code
    for it in every context, stable under substitution, decoding to the
    unit type. A closed type [U] with a type [E] over the context
    [1.U], the form Hofmann gives the universe [Prop] with [Prf], is a
    universe: [U] in [Γ] is [U] substituted along [⟨⟩ : Γ -> 1], and
    [El a] is [E] substituted along [⟨⟨⟩, a⟩ : Γ -> 1.U].

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), preprint of 54 pages: section 2.1.6 (pages 12-13)
    for the rules U-F and El-F, and Definition 3.20 (page 36) for the
    closed type [Prop] and the type [Prf] over it, with codes in [Γ] the
    morphisms [Γ -> 1.Prop].

    Contents:
    1. Tarski universes
    2. A code for the unit type
    3. The universe of a closed type and a type over it

    Layer: TypeTheory.
    Dependencies: CwF, CwFUnit, CwFWeaken; Categories Category,
    Functor, Elements; Hierarchy Operations, Notations; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUnit CwFWeaken.

Section Universe.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  (** * 1. Tarski universes *)

  Record UnivStr := {
    univ_ty : forall Γ : C, Ty Γ ;
    univ_ty_subst : forall (Γ Δ : C) (s : hom Δ Γ), ty_subst Ty s (univ_ty Γ) = univ_ty Δ ;
    univ_el : forall Γ : C, Tm (Γ; univ_ty Γ) -> Ty Γ ;
    univ_el_subst : forall (Γ Δ : C) (s : hom Δ Γ) (a : Tm (Γ; univ_ty Γ)),
      ty_subst Ty s (univ_el Γ a)
      = univ_el Δ (transport (fun B => Tm (Δ; B)) (univ_ty_subst Γ Δ s) (tm_subst Ty Tm s a)) }.

  Context (V : UnivStr).

  (** [a[s]], a code in [Δ]. *)
  Definition univ_subst {Γ Δ : C} (s : hom Δ Γ) (a : Tm (Γ; univ_ty V Γ)) : Tm (Δ; univ_ty V Δ)
    := transport (fun B => Tm (Δ; B)) (univ_ty_subst V Γ Δ s) (tm_subst Ty Tm s a).

  Example univ_el_subst_code {Γ Δ : C} (s : hom Δ Γ) (a : Tm (Γ; univ_ty V Γ))
    : ty_subst Ty s (univ_el V Γ a) = univ_el V Δ (univ_subst s a)
    := univ_el_subst V Γ Δ s a.

  (** * 2. A code for the unit type *)

  Record UnivUnit (N : UnitStr M) := {
    univ_unit_code : forall Γ : C, Tm (Γ; univ_ty V Γ) ;
    univ_unit_el : forall Γ : C, univ_el V Γ (univ_unit_code Γ) = unit_ty N Γ ;
    univ_unit_subst : forall (Γ Δ : C) (s : hom Δ Γ),
      univ_subst s (univ_unit_code Γ) = univ_unit_code Δ }.

  (** The decoding of the code of the unit type has exactly one term. *)
  Lemma contr_univ_unit_el {N : UnitStr M} (c : UnivUnit N) (Γ : C)
    : Contr (Tm (Γ; univ_el V Γ (univ_unit_code N c Γ))).
  Proof.
    exact (transport (fun B => Contr (Tm (Γ; B))) (univ_unit_el N c Γ)^ (unit_tm_contr N Γ)).
  Defined. (* data: a centre of contraction *)

End Universe.

Arguments univ_ty {_ C M} V Γ : rename.
Arguments univ_ty_subst {_ C M} V {Γ Δ} s : rename.
Arguments univ_el {_ C M} V {Γ} a : rename.
Arguments univ_el_subst {_ C M} V {Γ Δ} s a : rename.
Arguments univ_subst {_ C M} V {Γ Δ} s a : rename.
Arguments UnivUnit {_ C M} V N : rename.
Arguments univ_unit_code {_ C M V N} c Γ : rename.
Arguments univ_unit_el {_ C M V N} c Γ : rename.
Arguments univ_unit_subst {_ C M V N} c {Γ Δ} s : rename.

(** * 3. The universe of a closed type and a type over it *)

Section Closed.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation one := (cwf_empty M).

  Context (U : Ty one) (E : Ty (cwf_ext M one U)).

  Definition closed_univ_ty (Γ : C) : Ty Γ := ty_subst Ty (cwf_bang M Γ) U.

  (** [U[⟨⟩][s] = U[⟨⟩]], since [s · ⟨⟩ = ⟨⟩]. *)
  Definition closed_univ_ty_subst {Γ Δ : C} (s : hom Δ Γ)
    : ty_subst Ty s (closed_univ_ty Γ) = closed_univ_ty Δ
    := (ty_subst_comp Ty s (cwf_bang M Γ) U)^
       @ ap (fun t => ty_subst Ty t U) (cwf_bang_unique M (cat_comp s (cwf_bang M Γ))).

  (** [El a = E[⟨⟨⟩, a⟩]]. *)
  Definition closed_univ_el {Γ : C} (a : Tm (Γ; closed_univ_ty Γ)) : Ty Γ
    := ty_subst Ty (cwf_pair M (cwf_bang M Γ) a) E.

  (** Pairing along equal substitutions, with the term transported. *)
  Lemma cwf_pair_transport {Γ Δ : C} {A : Ty Γ} {t t' : hom Δ Γ} (e : t = t')
    (a : Tm (Δ; ty_subst Ty t A))
    : cwf_pair M t a
      = cwf_pair M t' (transport (fun B => Tm (Δ; B)) (ap (fun r => ty_subst Ty r A) e) a).
  Proof. destruct e. reflexivity. Qed.

  Lemma closed_univ_el_subst {Γ Δ : C} (s : hom Δ Γ) (a : Tm (Γ; closed_univ_ty Γ))
    : ty_subst Ty s (closed_univ_el a)
      = closed_univ_el
          (transport (fun B => Tm (Δ; B)) (closed_univ_ty_subst s) (tm_subst Ty Tm s a)).
  Proof.
    unfold closed_univ_el.
    refine ((ty_subst_comp Ty s _ E)^ @ ap (fun t => ty_subst Ty t E) _).
    refine (cwf_pair_comp M s _ a @ cwf_pair_transport (cwf_bang_unique M _) _ @ _).
    apply ap. unfold closed_univ_ty_subst.
    rewrite transport_pp. reflexivity.
  Qed.

  Definition closed_univ : UnivStr M
    := @Build_UnivStr _ _ M closed_univ_ty (fun Γ Δ s => closed_univ_ty_subst s)
         (fun Γ a => closed_univ_el a) (fun Γ Δ s a => closed_univ_el_subst s a).

  Example closed_univ_el_compute {Γ : C} (a : Tm (Γ; closed_univ_ty Γ))
    : univ_el closed_univ a = ty_subst Ty (cwf_pair M (cwf_bang M Γ) a) E := idpath.

End Closed.
