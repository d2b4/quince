(** The map comparing two comprehensions of a Π-type's codomain under a
    substitution, for a pseudo cwf-morphism. For [(F, σ)] from [M] to
    [N], [v : Δ -> Γ] in [M], [A] over [Γ] and [B] over [Γ.A], write
    [A' = A[v]] and [B' = B[v⁺]]. First [(Fv)⁺ · ρ⁻¹ = E · F(v⁺)] for
    [E = θ · ρ⁻¹] ([pm_weaken_unrho]). The map
    [V : FΔ.σA'.σB'[ρ⁻¹] -> FΓ.σA.σB[ρ⁻¹]] ([pm_pi_cmp]) is the map into
    the substitution of [σB] along [ρ⁻¹] with parts [p · θ⁻¹ · (Fv)⁺]
    and [(ρ⁻¹)⁺ · θ⁻¹ · (F(v⁺))⁺]; it satisfies [V · R = R' · F(v⁺⁺)]
    for [R = (ρ⁻¹)⁺ · ρ⁻¹] of [CwFPseudoPiStable.pm_pi_unrho] at [(A, B)]
    and [R'] at [(A', B')] ([pm_pi_cmp_unrho]). [CwFPseudoPiIso] reads
    the comparison of Π-types through [V].

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules:
    the isomorphisms [i_{A,B}] of its Definition 4.15 (page 18) are
    compared with their substitutions through [K], which the paper's
    section 4.4.1 (page 22) leaves implicit.

    Contents:
    1. The map [V]

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFTySubst CwFPseudoMor
  CwFPseudoPreserves CwFPseudoWeaken CwFPseudoPiStable.

(** * 1. The map [V] *)

Section Cmp.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFData M N)
    `{!IsPseudoCwFMor P}.

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation TyN := (cwf_ty N).

  Context {Γ Δ : C} (v : hom Δ Γ) (A : TyM Γ) (B : TyM (cwf_ext M Γ A)).

  Local Notation A' := (ty_subst TyM v A).
  Local Notation vp := (cwf_weaken M v A).
  Local Notation B' := (ty_subst TyM vp B).
  Local Notation θA := (pm_theta P v A).
  Local Notation θB := (pm_theta P vp B).
  Local Notation E := (pm_ext_theta P v A).
  Local Notation Fvw := (cwf_weaken N (fmor F v) (pm_ty P A)).
  Local Notation θAi := (iso_inv (iso_is_iso θA)).
  Local Notation θBi := (iso_inv (iso_is_iso θB)).
  Local Notation X := (cwf_ext N (cwf_ext N (F Δ) (pm_ty P A')) (pm_ty_ext P B')).

  (** [(Fv)⁺ · ρ⁻¹ = E · F(v⁺)]. *)
  Lemma pm_weaken_unrho : cat_comp Fvw (pm_rho_inv P Γ A) = cat_comp E (fmor F vp).
  Proof.
    refine (ap (fun w => cat_comp w _) (pm_theta_weaken P v A)^ @ _).
    exact (assoc' _ _ _ @ ap (cat_comp _) (iso_sect (iso_is_iso (pm_rho P Γ A))) @ id_right _).
  Qed.

  (** [p · θ⁻¹ · (Fv)⁺ : FΔ.σA[v].σB[v⁺][ρ⁻¹] -> FΓ.σA]. *)
  Definition pm_pi_cmp_base : hom X (cwf_ext N (F Γ) (pm_ty P A))
    := cat_comp (cwf_p N _ _) (cat_comp θAi.1 Fvw).

  Example pm_pi_cmp_base_def : pm_pi_cmp_base = cat_comp (cwf_p N _ _) (cat_comp θAi.1 Fvw)
    := idpath.

  (** [(ρ⁻¹)⁺ · θ⁻¹ · (F(v⁺))⁺ : FΔ.σA[v].σB[v⁺][ρ⁻¹] -> F(Γ.A).σB]. *)
  Definition pm_pi_cmp_top : hom X (cwf_ext N (F (cwf_ext M Γ A)) (pm_ty P B))
    := cat_comp (cwf_weaken N (pm_rho_inv P Δ A') (pm_ty P B'))
         (cat_comp θBi.1 (cwf_weaken N (fmor F vp) (pm_ty P B))).

  Example pm_pi_cmp_top_def
    : pm_pi_cmp_top = cat_comp (cwf_weaken N (pm_rho_inv P Δ A') (pm_ty P B'))
                        (cat_comp θBi.1 (cwf_weaken N (fmor F vp) (pm_ty P B)))
    := idpath.

  Lemma pm_pi_cmp_sq
    : cat_comp pm_pi_cmp_top (cwf_p N _ (pm_ty P B)) = cat_comp pm_pi_cmp_base (pm_rho_inv P Γ A).
  Proof.
    unfold pm_pi_cmp_top, pm_pi_cmp_base.
    rewrite !assoc', (cwf_p_weaken N), !assoc, <- (assoc _ θBi.1), θBi.2, (cwf_p_weaken N).
    rewrite (assoc' _ Fvw), pm_weaken_unrho. unfold pm_ext_theta. rewrite !assoc.
    rewrite <- (assoc _ θAi.1).
    rewrite (ap pr1 (iso_retr (iso_is_iso θA)) : cat_comp θAi.1 (iso_mor θA).1 = cat_id _), id_right.
    reflexivity.
  Qed.

  (** [V : FΔ.σA[v].σB[v⁺][ρ⁻¹] -> FΓ.σA.σB[ρ⁻¹]], the map into the substitution of [σB]
      along [ρ⁻¹] with parts [p · θ⁻¹ · (Fv)⁺] and [(ρ⁻¹)⁺ · θ⁻¹ · (F(v⁺))⁺]. *)
  Definition pm_pi_cmp : hom X (cwf_ext N (cwf_ext N (F Γ) (pm_ty P A)) (pm_ty_ext P B))
    := (ext_over_restrict N (pm_rho_inv P Γ A) (pm_ty P B)
          (pm_pi_cmp_top; pm_pi_cmp_sq)).1.

  Example pm_pi_cmp_def
    : pm_pi_cmp = (ext_over_restrict N (pm_rho_inv P Γ A) (pm_ty P B)
                     (pm_pi_cmp_top; pm_pi_cmp_sq)).1
    := idpath.

  Lemma pm_pi_cmp_p : cat_comp pm_pi_cmp (cwf_p N _ _) = pm_pi_cmp_base.
  Proof. exact (ext_over_restrict N _ _ _).2. Qed.

  Lemma pm_pi_cmp_weaken
    : cat_comp pm_pi_cmp (cwf_weaken N (pm_rho_inv P Γ A) (pm_ty P B)) = pm_pi_cmp_top.
  Proof. exact (ext_over_restrict_weaken N _ _ _). Qed.

  (** [V · R = R' · F(v⁺⁺)], for [R = (ρ⁻¹)⁺ · ρ⁻¹] at [(A, B)] and [R'] at
      [(A[v], B[v⁺])]. *)
  Theorem pm_pi_cmp_unrho
    : cat_comp pm_pi_cmp (pm_pi_unrho P A B)
      = cat_comp (pm_pi_unrho P A' B') (fmor F (cwf_weaken M vp B)).
  Proof.
    unfold pm_pi_unrho. rewrite assoc, pm_pi_cmp_weaken. unfold pm_pi_cmp_top.
    rewrite !assoc'. apply ap.
    pose proof (pm_weaken_rho P vp B) as w.
    symmetry.
    refine ((id_right _)^ @ ap (cat_comp _) (iso_sect (iso_is_iso (pm_rho P (cwf_ext M Γ A) B)))^
            @ _).
    unfold pm_rho_inv. rewrite !assoc. rewrite (assoc' (iso_inv _) (fmor F _)), w.
    rewrite !assoc, (iso_retr (iso_is_iso (pm_rho P _ B'))), id_left. reflexivity.
  Qed.

End Cmp.

Arguments pm_pi_cmp {_ C D M N} P {_ Γ Δ} v A B : rename.
