(** The comparison of Π-types under a substitution. For a pseudo
    cwf-morphism [(F, σ)] from [M] to [N], [N] with a Π-structure,
    [v : Δ -> Γ] in [M], [A] over [Γ] and [B] over [Γ.A], with
    [A' = A[v]], [B' = B[v⁺]] and [E = θ · ρ⁻¹ : FΔ.σA[Fv] -> F(Δ.A')]
    ([CwFPseudoPiStable.pm_ext_theta]): the isomorphism
    [j : σB[ρ⁻¹][(Fv)⁺] ≅ σB'[ρ⁻¹][θ]] is [θ_{v⁺,B}] moved along [E]
    between two paths of types ([pm_pi_j]), with [j · θ⁺ · V = ((Fv)⁺)⁺]
    for the map [V] of [CwFPseudoPiCmp] ([pm_pi_j_cmp]); and
    [K : Π(σA, σB[ρ⁻¹])[Fv] ≅ Π(σA', σB'[ρ⁻¹])] is [CwFPiIsoTy.pi_iso] of
    [θ_{v,A}] and [j] after [Π(σA, σB[ρ⁻¹])[Fv] = Π(σA[Fv],
    σB[ρ⁻¹][(Fv)⁺])] ([pm_pi_cmp_iso]). On the maps of terms [K] is read
    through [V]: the map of [K(t)] followed by [V] is the map of [t] after
    [θ⁻¹] ([pm_pi_cmp_map]).

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules:
    the isomorphisms [i_{A,B}] of its Definition 4.15 (page 18) are
    compared with their substitutions through [K], which the paper's
    section 4.4.1 (page 22) leaves implicit.

    Contents:
    1. The isomorphism [j]
    2. The comparison acting on the maps of terms

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Iso FullyFaithful.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFTypeCat CwFTySubst CwFPseudoMor
  CwFPi CwFPiMaps CwFPiMapsWk CwFPiIsoTy CwFPseudoPreserves CwFPseudoPiStable CwFTyPaths
  CwFPseudoPiCmp.

Section PiJ.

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

  (** * 1. The isomorphism [j] *)

  Local Notation tymorN X e := (iso_mor (idtoiso (C := ty_precategory N X) e)).
  Local Notation W1 := (cwf_ext N (F Δ) (ty_subst TyN (fmor F v) (pm_ty P A))).

  (** [σB[ρ⁻¹][(Fv)⁺] = σB[F(v⁺)][E]], since [(Fv)⁺ · ρ⁻¹ = E · F(v⁺)]. *)
  Definition pm_pi_j_src
    : ty_subst TyN Fvw (pm_ty_ext P B) = ty_subst TyN E (ty_subst TyN (fmor F vp) (pm_ty P B))
    := (ty_subst_comp TyN Fvw (pm_rho_inv P Γ A) (pm_ty P B))^
       @ ap (fun w => ty_subst TyN w (pm_ty P B)) (pm_weaken_unrho P v A)
       @ ty_subst_comp TyN E (fmor F vp) (pm_ty P B).

  (** [σ(B[v⁺])[E] = σ(B[v⁺])[ρ⁻¹][θ]]. *)
  Definition pm_pi_j_tgt
    : ty_subst TyN E (pm_ty P B') = ty_subst TyN (iso_mor θA).1 (pm_ty_ext P B')
    := ty_subst_comp TyN (iso_mor θA).1 (pm_rho_inv P Δ A') (pm_ty P B').

  (** [j : σB[ρ⁻¹][(Fv)⁺] ≅ σ(B[v⁺])[ρ⁻¹][θ]], [θ_{v⁺,B}] moved along [E]. *)
  Definition pm_pi_j
    : Iso (C := ty_precategory N W1)
        (ty_subst TyN Fvw (pm_ty_ext P B)) (ty_subst TyN (iso_mor θA).1 (pm_ty_ext P B'))
    := iso_comp (idtoiso (C := ty_precategory N W1) pm_pi_j_src)
         (iso_comp (functor_on_iso (ty_subst_functor N E) θB)
            (idtoiso (C := ty_precategory N W1) pm_pi_j_tgt)).

  Example pm_pi_j_mor
    : (iso_mor pm_pi_j).1
      = cat_comp (tymorN W1 pm_pi_j_src).1
          (cat_comp (ty_subst_hom N E (iso_mor θB)).1 (tymorN W1 pm_pi_j_tgt).1)
    := idpath.

  (** [j · θ⁺ · V = ((Fv)⁺)⁺]. *)
  Lemma pm_pi_j_cmp
    : cat_comp (cat_comp (iso_mor pm_pi_j).1 (cwf_weaken N (iso_mor θA).1 (pm_ty_ext P B')))
        (pm_pi_cmp P v A B)
      = cwf_weaken N Fvw (pm_ty_ext P B).
  Proof.
    apply (weaken_cancel N (pm_rho_inv P Γ A) (pm_ty P B)).
    - rewrite (assoc' _ (pm_pi_cmp P v A B)), (pm_pi_cmp_p P v A B). unfold pm_pi_cmp_base.
      rewrite (cwf_p_weaken N), !assoc. apply (ap (fun w => cat_comp w Fvw)).
      rewrite (assoc' (iso_mor pm_pi_j).1), (cwf_p_weaken N), assoc, (iso_mor pm_pi_j).2, assoc'.
      rewrite (ap pr1 (iso_sect (iso_is_iso θA)) : cat_comp (iso_mor θA).1 θAi.1 = cat_id _).
      exact (id_right _).
    - rewrite (assoc' _ (pm_pi_cmp P v A B)), (pm_pi_cmp_weaken P v A B). unfold pm_pi_cmp_top.
      pose proof (weaken_comp_tymor N (iso_mor θA).1 (pm_rho_inv P Δ A') E (pm_ty P B') idpath
                    pm_pi_j_tgt) as wa.
      pose proof (weaken_comp_swap N Fvw (pm_rho_inv P Γ A) E (fmor F vp) (pm_ty P B)
                    (pm_weaken_unrho P v A) pm_pi_j_src) as wb.
      pose proof (ty_subst_hom_weaken N E θBi) as wc.
      rewrite <- wb.
      change (iso_mor pm_pi_j).1
        with (cat_comp (tymorN W1 pm_pi_j_src).1
                (cat_comp (ty_subst_hom N E (iso_mor θB)).1 (tymorN W1 pm_pi_j_tgt).1)).
      rewrite !assoc'. apply ap. rewrite !assoc.
      apply (ap (fun w => cat_comp w (cwf_weaken N (fmor F vp) (pm_ty P B)))).
      rewrite (assoc' (cat_comp _ (tymorN W1 pm_pi_j_tgt).1) (cwf_weaken N (iso_mor θA).1 _)).
      rewrite (assoc' (ty_subst_hom N E (iso_mor θB)).1 (tymorN W1 pm_pi_j_tgt).1).
      change (pm_ty_ext P B') with (ty_subst TyN (pm_rho_inv P Δ A') (pm_ty P B')). rewrite wa.
      rewrite assoc', <- wc, assoc.
      change (cat_comp (ty_subst_hom N E (iso_mor θB)).1 (ty_subst_hom N E θBi).1)
        with (ty_comp N W1 (ty_subst_hom N E (iso_mor θB)) (ty_subst_hom N E θBi)).1.
      rewrite <- (ty_subst_hom_comp N).
      rewrite (iso_sect (iso_is_iso θB) : ty_comp N _ (iso_mor θB) θBi = ty_id N _ _).
      rewrite (ty_subst_hom_id N). exact (id_left _).
  Qed.

  Example pm_pi_j_src_def
    : pm_pi_j_src
      = (ty_subst_comp TyN Fvw (pm_rho_inv P Γ A) (pm_ty P B))^
        @ ap (fun w => ty_subst TyN w (pm_ty P B)) (pm_weaken_unrho P v A)
        @ ty_subst_comp TyN E (fmor F vp) (pm_ty P B)
    := idpath.

  Example pm_pi_j_tgt_def
    : pm_pi_j_tgt = ty_subst_comp TyN (iso_mor θA).1 (pm_rho_inv P Δ A') (pm_ty P B')
    := idpath.

End PiJ.

Arguments pm_pi_j {_ C D M N} P {_ Γ Δ} v A B : rename.

(** * 2. The comparison acting on the maps of terms *)

Section CmpIso.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFData M N)
    `{!IsPseudoCwFMor P} (Q' : PiStr N).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation TyN := (cwf_ty N).

  Context {Γ Δ : C} (v : hom Δ Γ) (A : TyM Γ) (B : TyM (cwf_ext M Γ A)).

  Local Notation A' := (ty_subst TyM v A).
  Local Notation vp := (cwf_weaken M v A).
  Local Notation B' := (ty_subst TyM vp B).
  Local Notation θA := (pm_theta P v A).
  Local Notation θAi := (iso_inv (iso_is_iso θA)).

  (** [K : Π(σA, σB[ρ⁻¹])[Fv] = Π(σA[Fv], σB[ρ⁻¹][(Fv)⁺]) ≅ Π(σ(A[v]), σ(B[v⁺])[ρ⁻¹])],
      by [CwFPiIsoTy.pi_iso] of [θ] and [j]. *)
  Definition pm_pi_cmp_iso
    : Iso (C := ty_precategory N (F Δ))
        (ty_subst TyN (fmor F v) (pi_ty Q' (pm_ty P A) (pm_ty_ext P B)))
        (pi_ty Q' (pm_ty P A') (pm_ty_ext P B'))
    := iso_comp (idtoiso (C := ty_precategory N (F Δ))
                   (pi_ty_subst N Q' _ _ (fmor F v) (pm_ty P A) (pm_ty_ext P B)))
         (pi_iso N Q' θA (pm_pi_j P v A B)).

  Example pm_pi_cmp_iso_def
    : pm_pi_cmp_iso
      = iso_comp (idtoiso (C := ty_precategory N (F Δ))
                    (pi_ty_subst N Q' _ _ (fmor F v) (pm_ty P A) (pm_ty_ext P B)))
          (pi_iso N Q' θA (pm_pi_j P v A B))
    := idpath.

  (** On the maps of terms, [K] is read through [V]: for a term [t] of
      [Π(σA, σB[ρ⁻¹])[Fv][s]], the map of [K(t)] followed by [V] is the map of [t], read in
      [Π(σA, σB[ρ⁻¹])[s · Fv]], after [θ⁻¹[s]]. *)
  Theorem pm_pi_cmp_map {W : D} (s : hom W (F Δ))
    (t' : cwf_tm N (W; ty_subst TyN s (ty_subst TyN (fmor F v)
                                         (pi_ty Q' (pm_ty P A) (pm_ty_ext P B)))))
    : cat_comp (pi_tm_map N Q' (pm_ty_ext P B') s
                  (tm_along N W (ty_subst_hom N s (iso_mor pm_pi_cmp_iso)) t')).1
        (pm_pi_cmp P v A B)
      = cat_comp (ty_subst_hom N s θAi).1
          (cat_comp (ext_along N (ty_subst_comp TyN s (fmor F v) (pm_ty P A)))
             (pi_tm_map N Q' (pm_ty_ext P B) (cat_comp s (fmor F v))
                (transport (fun T => cwf_tm N (W; T))
                   (ty_subst_comp TyN s (fmor F v) (pi_ty Q' (pm_ty P A) (pm_ty_ext P B)))^
                   t')).1).
  Proof.
    change (iso_mor pm_pi_cmp_iso)
      with (ty_comp N (F Δ)
              (iso_mor (idtoiso (C := ty_precategory N (F Δ))
                          (pi_ty_subst N Q' _ _ (fmor F v) (pm_ty P A) (pm_ty_ext P B))))
              (iso_mor (pi_iso N Q' θA (pm_pi_j P v A B)))).
    rewrite (ty_subst_hom_comp N), (tm_along_comp N), (pi_iso_map N Q').
    refine (assoc' _ _ _ @ _). apply ap.
    refine (assoc' _ _ _ @ _).
    rewrite (pm_pi_j_cmp P v A B).
    exact (pi_tm_map_wk N Q' (fmor F v) (pm_ty_ext P B) s t').
  Qed.

End CmpIso.

Arguments pm_pi_cmp_iso {_ C D M N} P {_} Q' {Γ Δ} v A B : rename.
