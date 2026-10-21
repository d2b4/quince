(** Π-types in a category with families. A Π-structure gives, for a
    type [A] in [Γ] and a type [B] in [Γ.A], a type [Π(A, B)] in [Γ]
    and an abstraction [λ] from the terms of [B] in [Γ.A], an
    equivalence onto the terms of [Π(A, B)]; the type is stable under
    substitution, [Π(A, B)[s] = Π(A[s], B[s⁺])], and so is abstraction,
    [λ(b)[s] = λ(b[s⁺])]. Application [ap(c, a) = λ⁻¹(c)[⟨id, a⟩]], a
    term of [B[⟨id, a⟩]], then has [ap(λ(b), a) = b[⟨id, a⟩]] (β),
    [λ(ap(c[p], q)) = c] (η) and [ap(c, a)[s] = ap(c[s], a[s])], each
    along the equations of [CwFWeaken] relating the types.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 28 (page 40), with the equations of
    Definition 22 that it names: the term formers [λ] and [ap] and the
    β and η equations are stated as abstraction being an equivalence,
    the isomorphism the paragraph after Definition 28 describes, and
    application is defined from it.

    Contents:
    1. Π-structures
    2. Application, β and η
    3. Application stable under substitution

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFWeaken; Categories
    Category, Functor, Elements; Hierarchy Operations, Notations; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken.

Section Pi.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  (** * 1. Π-structures *)

  Record PiStr := {
    pi_ty : forall (Γ : C) (A : Ty Γ), Ty (cwf_ext M Γ A) -> Ty Γ ;
    pi_lam : forall (Γ : C) (A : Ty Γ) (B : Ty (cwf_ext M Γ A)),
      Tm (cwf_ext M Γ A; B) -> Tm (Γ; pi_ty Γ A B) ;
    pi_lam_equiv : forall (Γ : C) (A : Ty Γ) (B : Ty (cwf_ext M Γ A)), IsEquiv (pi_lam Γ A B) ;
    pi_ty_subst : forall (Γ Δ : C) (s : hom Δ Γ) (A : Ty Γ) (B : Ty (cwf_ext M Γ A)),
      ty_subst Ty s (pi_ty Γ A B)
      = pi_ty Δ (ty_subst Ty s A) (ty_subst Ty (cwf_weaken M s A) B) ;
    pi_lam_subst : forall (Γ Δ : C) (s : hom Δ Γ) (A : Ty Γ) (B : Ty (cwf_ext M Γ A))
      (b : Tm (cwf_ext M Γ A; B)),
      transport (fun B' => Tm (Δ; B')) (pi_ty_subst Γ Δ s A B) (tm_subst Ty Tm s (pi_lam Γ A B b))
      = pi_lam Δ _ _ (tm_subst Ty Tm (cwf_weaken M s A) b) }.

  Context (P : PiStr).

  (** * 2. Application, β and η *)

  Definition pi_unlam {Γ : C} {A : Ty Γ} {B : Ty (cwf_ext M Γ A)}
    : Tm (Γ; pi_ty P Γ A B) -> Tm (cwf_ext M Γ A; B)
    := @equiv_inv _ _ _ (pi_lam_equiv P Γ A B).

  (** [ap(c, a) = λ⁻¹(c)[⟨id, a⟩]]. *)
  Definition pi_app {Γ : C} {A : Ty Γ} {B : Ty (cwf_ext M Γ A)} (c : Tm (Γ; pi_ty P Γ A B))
    (a : Tm (Γ; A)) : Tm (Γ; ty_subst Ty (cwf_inst M a) B)
    := tm_subst Ty Tm (cwf_inst M a) (pi_unlam c).

  Example pi_app_unlam {Γ : C} {A : Ty Γ} {B : Ty (cwf_ext M Γ A)} (c : Tm (Γ; pi_ty P Γ A B))
    (a : Tm (Γ; A)) : pi_app c a = tm_subst Ty Tm (cwf_inst M a) (pi_unlam c) := idpath.

  (** β: [ap(λ(b), a) = b[⟨id, a⟩]]. *)
  Lemma pi_beta {Γ : C} {A : Ty Γ} {B : Ty (cwf_ext M Γ A)} (b : Tm (cwf_ext M Γ A; B))
    (a : Tm (Γ; A)) : pi_app (pi_lam P Γ A B b) a = tm_subst Ty Tm (cwf_inst M a) b.
  Proof. exact (ap (tm_subst Ty Tm (cwf_inst M a)) (@eissect _ _ _ (pi_lam_equiv P Γ A B) b)). Qed.

  (** [c[s]], a term of [Π(A[s], B[s⁺])]. *)
  Definition pi_tm_subst {Γ Δ : C} (s : hom Δ Γ) {A : Ty Γ} {B : Ty (cwf_ext M Γ A)}
    (c : Tm (Γ; pi_ty P Γ A B))
    : Tm (Δ; pi_ty P Δ (ty_subst Ty s A) (ty_subst Ty (cwf_weaken M s A) B))
    := transport (fun B' => Tm (Δ; B')) (pi_ty_subst P Γ Δ s A B) (tm_subst Ty Tm s c).

  Example pi_tm_subst_lam {Γ Δ : C} (s : hom Δ Γ) {A : Ty Γ} {B : Ty (cwf_ext M Γ A)}
    (b : Tm (cwf_ext M Γ A; B))
    : pi_tm_subst s (pi_lam P Γ A B b) = pi_lam P Δ _ _ (tm_subst Ty Tm (cwf_weaken M s A) b)
    := pi_lam_subst P Γ Δ s A B b.

  (** [λ⁻¹(c[s]) = λ⁻¹(c)[s⁺]]. *)
  Lemma pi_unlam_subst {Γ Δ : C} (s : hom Δ Γ) {A : Ty Γ} {B : Ty (cwf_ext M Γ A)}
    (c : Tm (Γ; pi_ty P Γ A B))
    : pi_unlam (pi_tm_subst s c) = tm_subst Ty Tm (cwf_weaken M s A) (pi_unlam c).
  Proof.
    refine (ap (fun c0 => pi_unlam (pi_tm_subst s c0))
              (@eisretr _ _ _ (pi_lam_equiv P Γ A B) c)^ @ _).
    exact (ap pi_unlam (pi_lam_subst P Γ Δ s A B _) @ @eissect _ _ _ (pi_lam_equiv P _ _ _) _).
  Qed.

  (** η: [λ(ap(c[p], q)) = c], along [B[p⁺][⟨id, q⟩] = B]. *)
  Theorem pi_eta {Γ : C} {A : Ty Γ} {B : Ty (cwf_ext M Γ A)} (c : Tm (Γ; pi_ty P Γ A B))
    : pi_lam P Γ A B (transport (fun B' => Tm (cwf_ext M Γ A; B')) (cwf_inst_q_weaken_ty M A B)
                        (pi_app (pi_tm_subst (cwf_p M Γ A) c) (cwf_q M Γ A)))
      = c.
  Proof.
    refine (_ @ @eisretr _ _ _ (pi_lam_equiv P Γ A B) c). apply ap.
    apply total_path_transport.
    refine (ap (fun x => total_tm_fmor M (cwf_inst M (cwf_q M Γ A))
                           (ty_subst Ty (cwf_weaken M (cwf_p M Γ A) A) B; x))
              (pi_unlam_subst _ c) @ _).
    refine ((total_tm_fmor_comp M (cwf_weaken M (cwf_p M Γ A) A) (cwf_inst M (cwf_q M Γ A))
               (B; pi_unlam c))^ @ _).
    exact (ap (fun u => total_tm_fmor M u (B; pi_unlam c)) (cwf_inst_q_weaken M A)
           @ total_tm_fmor_id M _ _).
  Qed.

  (** * 3. Application stable under substitution *)

  (** [ap(c, a)[s] = ap(c[s], a[s])], along [B[⟨id, a⟩][s] = B[s⁺][⟨id, a[s]⟩]]. *)
  Theorem pi_app_subst {Γ Δ : C} (s : hom Δ Γ) {A : Ty Γ} {B : Ty (cwf_ext M Γ A)}
    (c : Tm (Γ; pi_ty P Γ A B)) (a : Tm (Γ; A))
    : transport (fun B' => Tm (Δ; B')) (cwf_inst_subst_ty M s a B) (tm_subst Ty Tm s (pi_app c a))
      = pi_app (pi_tm_subst s c) (tm_subst Ty Tm s a).
  Proof.
    apply total_path_transport.
    refine ((total_tm_fmor_comp M (cwf_inst M a) s (B; pi_unlam c))^ @ _).
    refine (ap (fun u => total_tm_fmor M u (B; pi_unlam c)) (cwf_inst_subst M s a) @ _).
    refine (total_tm_fmor_comp M (cwf_weaken M s A) _ _ @ _).
    exact (ap (fun x => total_tm_fmor M (cwf_inst M (tm_subst Ty Tm s a))
                          (ty_subst Ty (cwf_weaken M s A) B; x))
             (pi_unlam_subst s c)^).
  Qed.

End Pi.

Arguments pi_ty {_ C M} P {Γ} A B : rename.
Arguments pi_lam {_ C M} P {Γ A B} b : rename.
Arguments pi_app {_ C M} P {Γ A B} c a : rename.
