(** Categories with families supporting the Calculus of Constructions.
    Hofmann's Definition 3.20: a category with families with Π-types,
    a closed type [Prop] in the empty context [1], a type [Prf] over
    [1.Prop], and for each type [σ] in [Γ] and morphism
    [p : Γ.σ -> 1.Prop] a morphism [∀_σ(p) : Γ -> 1.Prop], with a term
    former [λ_{σ,p}] from the terms of [Prf{p}] in [Γ.σ] to those of
    [Prf{∀_σ(p)}] in [Γ] making the second a dependent function space of
    the first over [σ], all of it stable under substitution. Here
    [Prf{p}] is [Prf] substituted along [p]. The quantification is
    impredicative: [σ] is any type, [Prop] itself included.

    From such a structure: the universe [(Prop, Prf)] of [CwFUniverse],
    whose codes in [Γ] are the morphisms [Γ -> 1.Prop]
    ([equiv_closed_ext_tm]); application and β; the terms of
    [Prf{∀_σ(p)}] in bijection with those of [Π(σ, Prf{p})]
    ([coc_all_pi_equiv]), which is how Hofmann relates the two in the
    set-theoretic model, where they are not equal; and the universe
    closed under impredicative quantification, a code [∀̂(σ, a)] in [Γ]
    for each code [a] in [Γ.σ] whose decoding has the terms of
    [El a] over [σ] ([coc_univ_all_equiv]), the rules U-∀ and U-∀-I.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), preprint of 54 pages: Definition 3.20 (page 36), and
    section 2.1.6 (pages 13-14) for the rules U-∀, U-∀-I, U-∀-E and
    U-∀-C. Differences: Hofmann asks for [λ_{σ,p}] and a morphism
    [App_{σ,p}] as in his Proposition 3.16 (page 33); here [λ_{σ,p}] is
    an equivalence, as [CwFPi] does for Π-types, and application is
    derived from its inverse. The stability of [λ_{σ,p}] is stated, and
    that of its inverse follows. The structure includes the Π-types
    Definition 3.20 asks for.

    Contents:
    1. Closed types and the morphisms into their extension
    2. The Calculus of Constructions structure
    3. Application and β
    4. Impredicative quantification and Π-types
    5. The universe closed under impredicative quantification

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFPi CwFUniverse.

Section CoC.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation one := (cwf_empty M).

  (** * 1. Closed types and the morphisms into their extension *)

  (** A morphism [Γ -> 1.A] is a term of [A[⟨⟩]] in [Γ], since the
      morphism [Γ -> 1] is unique. *)
  Definition equiv_closed_ext_tm (A : Ty one) (Γ : C)
    : hom Γ (cwf_ext M one A) <~> Tm (Γ; ty_subst Ty (cwf_bang M Γ) A)
    := @equiv_contr_sigma (hom Γ one) (fun s => Tm (Γ; ty_subst Ty s A)) (cwf_empty_terminal M Γ)
       oE Build_Equiv _ _ _ (cwf_ext_equiv M one A Γ).

  Example equiv_closed_ext_tm_inv (A : Ty one) {Γ : C} (a : Tm (Γ; ty_subst Ty (cwf_bang M Γ) A))
    : (equiv_closed_ext_tm A Γ)^-1 a = cwf_pair M (cwf_bang M Γ) a := idpath.

  (** [Prf{p}], the type [E] substituted along [p : Γ -> 1.A]. *)
  Definition closed_ext_ty {A : Ty one} (E : Ty (cwf_ext M one A)) {Γ : C}
    (p : hom Γ (cwf_ext M one A)) : Ty Γ
    := ty_subst Ty p E.

  (** [Prf{p}[s] = Prf{s · p}]. *)
  Definition closed_ext_ty_subst {A : Ty one} (E : Ty (cwf_ext M one A)) {Γ Δ : C}
    (s : hom Δ Γ) (p : hom Γ (cwf_ext M one A))
    : ty_subst Ty s (closed_ext_ty E p) = closed_ext_ty E (cat_comp s p)
    := (ty_subst_comp Ty s p E)^.

  Example closed_ext_ty_subst_compute {A : Ty one} (E : Ty (cwf_ext M one A)) {Γ Δ : C}
    (s : hom Δ Γ) (p : hom Γ (cwf_ext M one A))
    : closed_ext_ty_subst E s p = (ty_subst_comp Ty s p E)^ := idpath.

  Example closed_ext_ty_compute {A : Ty one} (E : Ty (cwf_ext M one A)) {Γ : C}
    (p : hom Γ (cwf_ext M one A)) : closed_ext_ty E p = ty_subst Ty p E := idpath.

  (** * 2. The Calculus of Constructions structure *)

  Record CoCStr := {
    coc_pi : PiStr M ;
    coc_prop : Ty one ;
    coc_prf : Ty (cwf_ext M one coc_prop) ;
    coc_all : forall (Γ : C) (σ : Ty Γ),
      hom (cwf_ext M Γ σ) (cwf_ext M one coc_prop) -> hom Γ (cwf_ext M one coc_prop) ;
    coc_all_subst : forall (Γ Δ : C) (s : hom Δ Γ) (σ : Ty Γ)
      (p : hom (cwf_ext M Γ σ) (cwf_ext M one coc_prop)),
      cat_comp s (coc_all Γ σ p) = coc_all Δ (ty_subst Ty s σ) (cat_comp (cwf_weaken M s σ) p) ;
    coc_lam : forall (Γ : C) (σ : Ty Γ) (p : hom (cwf_ext M Γ σ) (cwf_ext M one coc_prop)),
      Tm (cwf_ext M Γ σ; closed_ext_ty coc_prf p) -> Tm (Γ; closed_ext_ty coc_prf (coc_all Γ σ p)) ;
    coc_lam_equiv : forall (Γ : C) (σ : Ty Γ) (p : hom (cwf_ext M Γ σ) (cwf_ext M one coc_prop)),
      IsEquiv (coc_lam Γ σ p) ;
    coc_lam_subst : forall (Γ Δ : C) (s : hom Δ Γ) (σ : Ty Γ)
      (p : hom (cwf_ext M Γ σ) (cwf_ext M one coc_prop))
      (b : Tm (cwf_ext M Γ σ; closed_ext_ty coc_prf p)),
      transport (fun B => Tm (Δ; B))
        (closed_ext_ty_subst coc_prf s (coc_all Γ σ p)
         @ ap (closed_ext_ty coc_prf) (coc_all_subst Γ Δ s σ p))
        (tm_subst Ty Tm s (coc_lam Γ σ p b))
      = coc_lam Δ (ty_subst Ty s σ) (cat_comp (cwf_weaken M s σ) p)
          (transport (fun B => Tm (cwf_ext M Δ (ty_subst Ty s σ); B))
             (closed_ext_ty_subst coc_prf (cwf_weaken M s σ) p)
             (tm_subst Ty Tm (cwf_weaken M s σ) b)) }.

  Context (K : CoCStr).

  Local Notation PropC := (cwf_ext M one (coc_prop K)).
  Local Notation Prf p := (closed_ext_ty (coc_prf K) p).

  (** The universe [(Prop, Prf)]: [Prop] in [Γ] is [Prop[⟨⟩]], and
      [El a] is [Prf{⟨⟨⟩, a⟩}]. *)
  Definition coc_univ : UnivStr M := closed_univ M (coc_prop K) (coc_prf K).

  Example coc_univ_el {Γ : C} (a : Tm (Γ; univ_ty coc_univ Γ))
    : univ_el coc_univ a = Prf ((equiv_closed_ext_tm (coc_prop K) Γ)^-1 a) := idpath.

  (** * 3. Application and β *)

  Definition coc_unlam {Γ : C} {σ : Ty Γ} {p : hom (cwf_ext M Γ σ) PropC}
    : Tm (Γ; Prf (coc_all K Γ σ p)) -> Tm (cwf_ext M Γ σ; Prf p)
    := @equiv_inv _ _ _ (coc_lam_equiv K Γ σ p).

  Example coc_unlam_lam {Γ : C} {σ : Ty Γ} {p : hom (cwf_ext M Γ σ) PropC}
    (b : Tm (cwf_ext M Γ σ; Prf p))
    : coc_unlam (coc_lam K Γ σ p b) = b
    := @eissect _ _ _ (coc_lam_equiv K Γ σ p) b.

  (** [App(c, a) = λ⁻¹(c)[⟨id, a⟩]], a term of [Prf{⟨id, a⟩ · p}]. *)
  Definition coc_app {Γ : C} {σ : Ty Γ} {p : hom (cwf_ext M Γ σ) PropC}
    (c : Tm (Γ; Prf (coc_all K Γ σ p))) (a : Tm (Γ; σ))
    : Tm (Γ; Prf (cat_comp (cwf_inst M a) p))
    := transport (fun B => Tm (Γ; B)) (closed_ext_ty_subst (coc_prf K) (cwf_inst M a) p)
         (tm_subst Ty Tm (cwf_inst M a) (coc_unlam c)).

  Example coc_app_unlam {Γ : C} {σ : Ty Γ} {p : hom (cwf_ext M Γ σ) PropC}
    (c : Tm (Γ; Prf (coc_all K Γ σ p))) (a : Tm (Γ; σ))
    : coc_app c a
      = transport (fun B => Tm (Γ; B)) (ty_subst_comp Ty (cwf_inst M a) p (coc_prf K))^
          (tm_subst Ty Tm (cwf_inst M a) (coc_unlam c))
    := idpath.

  (** β, the rule U-∀-C: [App(λ(b), a) = b[⟨id, a⟩]]. *)
  Lemma coc_beta {Γ : C} {σ : Ty Γ} {p : hom (cwf_ext M Γ σ) PropC}
    (b : Tm (cwf_ext M Γ σ; Prf p)) (a : Tm (Γ; σ))
    : coc_app (coc_lam K Γ σ p b) a
      = transport (fun B => Tm (Γ; B)) (closed_ext_ty_subst (coc_prf K) (cwf_inst M a) p)
          (tm_subst Ty Tm (cwf_inst M a) b).
  Proof.
    unfold coc_app, coc_unlam.
    exact (ap (fun x => transport (fun B => Tm (Γ; B)) _ (tm_subst Ty Tm (cwf_inst M a) x))
             (@eissect _ _ _ (coc_lam_equiv K Γ σ p) b)).
  Qed.

  (** η: [λ(λ⁻¹(c)) = c]. *)
  Lemma coc_eta {Γ : C} {σ : Ty Γ} {p : hom (cwf_ext M Γ σ) PropC}
    (c : Tm (Γ; Prf (coc_all K Γ σ p)))
    : coc_lam K Γ σ p (coc_unlam c) = c.
  Proof. exact (@eisretr _ _ _ (coc_lam_equiv K Γ σ p) c). Qed.

  (** * 4. Impredicative quantification and Π-types *)

  (** [Prf{∀_σ(p)}] and [Π(σ, Prf{p})] have the same terms: both are
      dependent function spaces of [Prf{p}] over [σ]. *)
  Theorem coc_all_pi_equiv {Γ : C} (σ : Ty Γ) (p : hom (cwf_ext M Γ σ) PropC)
    : Tm (Γ; Prf (coc_all K Γ σ p)) <~> Tm (Γ; pi_ty (coc_pi K) σ (Prf p)).
  Proof.
    exact (Build_Equiv _ _ _ (pi_lam_equiv M (coc_pi K) Γ σ (Prf p))
           oE (Build_Equiv _ _ _ (coc_lam_equiv K Γ σ p))^-1).
  Defined. (* computes: it is λ⁻¹ followed by Π's abstraction *)

  Example coc_all_pi_equiv_compute {Γ : C} (σ : Ty Γ) (p : hom (cwf_ext M Γ σ) PropC)
    (c : Tm (Γ; Prf (coc_all K Γ σ p)))
    : coc_all_pi_equiv σ p c = pi_lam (coc_pi K) (coc_unlam c) := idpath.

  (** * 5. The universe closed under impredicative quantification *)

  Local Notation code := (equiv_closed_ext_tm (coc_prop K)).

  (** [∀̂(σ, a)], the code of [∀_σ(p)] for the morphism [p] of the code
      [a] in [Γ.σ], the rule U-∀. [σ] may be any type of [Γ]. *)
  Definition coc_code_all {Γ : C} (σ : Ty Γ) (a : Tm (cwf_ext M Γ σ; univ_ty coc_univ _))
    : Tm (Γ; univ_ty coc_univ Γ)
    := code Γ (coc_all K Γ σ ((code _)^-1 a)).

  (** Quantification over the universe itself. *)
  Example coc_code_all_univ {Γ : C}
    (a : Tm (cwf_ext M Γ (univ_ty coc_univ Γ); univ_ty coc_univ _))
    : coc_code_all (univ_ty coc_univ Γ) a
      = code Γ (coc_all K Γ (univ_ty coc_univ Γ) ((code _)^-1 a))
    := idpath.

  (** [El(∀̂(σ, a)) = Prf{∀_σ(p)}], along the round trip of codes. *)
  Definition coc_code_all_el {Γ : C} (σ : Ty Γ) (a : Tm (cwf_ext M Γ σ; univ_ty coc_univ _))
    : univ_el coc_univ (coc_code_all σ a) = Prf (coc_all K Γ σ ((code _)^-1 a))
    := ap (closed_ext_ty (coc_prf K)) (eissect (code Γ) _).

  Example coc_code_all_el_compute {Γ : C} (σ : Ty Γ)
    (a : Tm (cwf_ext M Γ σ; univ_ty coc_univ _))
    : coc_code_all_el σ a = ap (closed_ext_ty (coc_prf K)) (eissect (code Γ) _) := idpath.

  (** U-∀-I and its inverse: the terms of [El(∀̂(σ, a))] in [Γ] are those
      of [El a] in [Γ.σ]. *)
  Theorem coc_univ_all_equiv {Γ : C} (σ : Ty Γ) (a : Tm (cwf_ext M Γ σ; univ_ty coc_univ _))
    : Tm (cwf_ext M Γ σ; univ_el coc_univ a) <~> Tm (Γ; univ_el coc_univ (coc_code_all σ a)).
  Proof.
    refine (equiv_transport (fun B => Tm (Γ; B)) (coc_code_all_el σ a)^ oE _).
    exact (Build_Equiv _ _ _ (coc_lam_equiv K Γ σ ((code _)^-1 a))).
  Defined. (* computes: it is λ followed by the transport along the round trip *)

  Example coc_univ_all_equiv_compute {Γ : C} (σ : Ty Γ)
    (a : Tm (cwf_ext M Γ σ; univ_ty coc_univ _)) (b : Tm (cwf_ext M Γ σ; univ_el coc_univ a))
    : coc_univ_all_equiv σ a b
      = transport (fun B => Tm (Γ; B)) (coc_code_all_el σ a)^ (coc_lam K Γ σ _ b)
    := idpath.

End CoC.

Arguments coc_pi {_ C M} K : rename.
Arguments coc_prop {_ C M} K : rename.
Arguments coc_prf {_ C M} K : rename.
Arguments coc_all {_ C M} K {Γ} σ p : rename.
Arguments coc_all_subst {_ C M} K {Γ Δ} s σ p : rename.
Arguments coc_lam {_ C M} K {Γ σ p} b : rename.
Arguments coc_lam_equiv {_ C M} K Γ σ p : rename.
Arguments coc_lam_subst {_ C M} K {Γ Δ} s σ p b : rename.
