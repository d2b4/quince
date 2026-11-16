(** A section of the glued cwf gives a pseudo cwf-transformation. For a
    pseudo cwf-morphism [Q : N -> M] and a strict morphism
    [R : N -> Gl(Q)] with [pr_N · R = id] ([e]), where the contexts of
    [N] form a set, the glued context [R X] is [(Γ, Y, φ : Γ -> QY)]
    with [Y = X], so [φ] moved along that path is a map
    [φ_X : (pr_M · R)X -> QX] ([sect_phi]), natural by the squares of
    the glued maps [R s]; the glued type [R A] carries an isomorphism
    [ψ_A : (R A)_M ≅ Q(A)[φ_X]] ([sect_psi]); and [R] on comprehension,
    [R(X.A) = R X . R A], with the glued comprehension
    [φ⁺ = ⟨p · φ, ψ[p](q)⟩ · ρ⁻¹ = ψ · φ_w · ρ⁻¹], gives the coherence of a
    pseudo cwf-transformation ([sect_trans]) from [pr_M · R] to [Q].

    Each part is first proved for a glued context, type or map moved
    along any path of its part in [N] ([glue_phi_along],
    [glue_psi_along], [glue_phi_along_nat], [glue_coh_along]), by path
    induction; the paths of [R] come from [e] by [cm_ty_along] and
    [cm_fmor_along].

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules:
    there [(φ, ψ)] from the interpretation to [F] is built by induction
    on the inference rules, with [φ_{Γ.A}] in its context-extension
    case (page 12) the composite of [ψ_A], [⟨φ_Γ ∘ p, q⟩] and
    [ρ⁻¹_{Γ,A}], the same law as [TransCoh]; here [(φ, ψ)] is read off
    [R].

    Contents:
    1. Parts of glued contexts and types moved along paths
    2. The paths of a strict morphism equal to another
    3. The pseudo cwf-transformation of a section

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso Comma NaturalTransformation.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFTypeCat CwFTySubst CwFMorphism CwFPseudoMor
  CwFMorPseudo CwFPseudoPreserves CwFPseudoTrans CwFGlueTy CwFGlueTm CwFGlueLift CwFGlueExt
  CwFGlue CwFGluePiTy.

(** * 1. Parts of glued contexts and types moved along paths *)

Section Along.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (Q : PseudoCwFMor N M).

  Local Notation F := (pm_fun Q).
  Local Notation TyM := (cwf_ty M).
  Local Notation TyN := (cwf_ty N).

  (** The map [φ : Γ -> QY] of a glued context, moved along [Y = X]. *)
  Definition glue_phi_along (x : glue_ctx Q) {X : D} (p : x.2.1 = X) : hom x.1 (F X)
    := transport (fun Y => hom x.1 (F Y)) p x.2.2.

  Example glue_phi_along_idpath (x : glue_ctx Q) : glue_phi_along x idpath = x.2.2 := idpath.

  (** The square of a glued map [(u, v)], with [v] moved to [s]. *)
  Lemma glue_phi_along_nat {x y : glue_ctx Q} (m : hom y x) {X Y : D} (px : x.2.1 = X)
    (py : y.2.1 = Y) (s : hom Y X)
    (es : transport (fun Z => hom Z X) py (transport (fun Z => hom y.2.1 Z) px (snd m.1)) = s)
    : cat_comp (fst m.1) (glue_phi_along x px) = cat_comp (glue_phi_along y py) (fmor F s).
  Proof. destruct px, py, es. exact m.2. Qed.

  (** The isomorphism [A ≅ Q(B)[φ]] of a glued type, moved along [Y = X]. *)
  Definition glue_psi_along {x : glue_ctx Q} (z : GlueTy Q x) {X : D} (p : x.2.1 = X)
    {B : TyN X} (eB : transport (fun Y => TyN Y) p z.2.1 = B)
    : Iso (C := ty_precategory M x.1) z.1 (ty_subst TyM (glue_phi_along x p) (pm_ty Q B)).
  Proof. destruct p, eB. exact z.2.2. Defined. (* data: the isomorphism of z *)

  Example glue_psi_along_idpath {x : glue_ctx Q} (z : GlueTy Q x)
    : glue_psi_along z idpath idpath = z.2.2 := idpath.

  (** [φ⁺ = ψ · φ_w · ρ⁻¹] for the glued comprehension, moved along paths. *)
  Lemma glue_coh_along `{IsHSet (cat_ob D)} {x : glue_ctx Q} (z : GlueTy Q x) {x' : glue_ctx Q}
    (c : x' = cwf_glue_ext Q x z) {X : D} (px : x.2.1 = X) {B : TyN X}
    (eB : transport (fun Y => TyN Y) px z.2.1 = B) (px' : x'.2.1 = cwf_ext N X B)
    : glue_phi_along x' px'
      = cat_comp (cat_comp (cat_comp (idtomor (ap pr1 c)) (iso_mor (glue_psi_along z px eB)).1)
                   (cwf_weaken M (glue_phi_along x px) (pm_ty Q B)))
          (pm_rho_inv Q X B).
  Proof.
    revert px'. rewrite <- (inv_V c). generalize (c^). clear c. intros c px'.
    destruct c, px, eB. rewrite (path_ishprop px' idpath). cbn.
    unfold glue_plus. rewrite (cwf_glue_pair_iso Q x.2.2 z.1 z.2.1 z.2.2),
      (glue_pair_id_weaken Q x.2.2 z.2.1), id_left. reflexivity.
  Qed.

End Along.

(** * 2. The paths of a strict morphism equal to another *)

Section MorPath.

  Context `{Funext} {D : PreCategory} {N : CwF D}.

  (** A type of [N] goes to the same type under equal morphisms. *)
  Definition cm_ty_along {G G' : CwFMor N N} (p : G = G') (X : D) (A : cwf_ty N X)
    : transport (fun Y => cwf_ty N Y) (ap (fun K => cm_fun K X) p) (cm_ty G A) = cm_ty G' A.
  Proof. destruct p. reflexivity. Defined. (* data: a path of types, used by transport *)

  Example cm_ty_along_idpath (G : CwFMor N N) (X : D) (A : cwf_ty N X)
    : cm_ty_along (idpath G) X A = idpath := idpath.

  (** A map of [N] goes to the same map under equal morphisms. *)
  Definition cm_fmor_along {G G' : CwFMor N N} (p : G = G') {Y X : D} (s : hom Y X)
    : transport (fun Z => hom Z (cm_fun G' X)) (ap (fun K => cm_fun K Y) p)
        (transport (fun Z => hom (cm_fun G Y) Z) (ap (fun K => cm_fun K X) p)
           (fmor (cm_fun G) s))
      = fmor (cm_fun G') s.
  Proof. destruct p. reflexivity. Defined. (* data: a path of maps, used by transport *)

  Example cm_fmor_along_idpath (G : CwFMor N N) {Y X : D} (s : hom Y X)
    : cm_fmor_along (idpath G) s = idpath := idpath.

End MorPath.

(** * 3. The pseudo cwf-transformation of a section *)

Section SectTrans.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} `{IsHSet (cat_ob D)}
    (Q : PseudoCwFMor N M) (R : CwFMor N (cwf_glue Q))
    (e : cwfmor_compose R (cwf_glue_pr_n Q) = cwfmor_id N).

  Local Notation RM := (cwfmor_pseudo (cwfmor_compose R (cwf_glue_pr_m Q))).

  (** [(R X)_N = X]. *)
  Definition sect_ob (X : D) : (cm_fun R X).2.1 = X := ap (fun K => cm_fun K X) e.

  Example sect_ob_def (X : D) : sect_ob X = ap (fun K => cm_fun K X) e := idpath.

  (** [φ_X : (R X)_M -> QX]. *)
  Definition sect_phi : NatTrans (pm_fun RM) (pm_fun Q)
    := Build_NatTrans _ _ (pm_fun RM) (pm_fun Q)
         (fun X => glue_phi_along Q (cm_fun R X) (sect_ob X))
         (fun Y X s => glue_phi_along_nat Q (fmor (cm_fun R) s) (sect_ob X) (sect_ob Y) s
                         (cm_fmor_along e s)).

  Example sect_phi_app (X : D) : sect_phi X = glue_phi_along Q (cm_fun R X) (sect_ob X)
    := idpath.

  (** [ψ_A : (R A)_M ≅ Q(A)[φ_X]]. *)
  Definition sect_psi : TransPsi RM Q sect_phi
    := fun X A => glue_psi_along Q (cm_ty R A) (sect_ob X) (cm_ty_along e X A).

  Example sect_psi_app (X : D) (A : cwf_ty N X)
    : sect_psi X A = glue_psi_along Q (cm_ty R A) (sect_ob X) (cm_ty_along e X A) := idpath.

  (** [φ_{X.A} = ρ · ψ_A · φ_X⁺ · ρ⁻¹]: [R(X.A) = R X . R A] and [glue_coh_along]. *)
  Lemma sect_coh : TransCoh RM Q sect_phi sect_psi.
  Proof.
    intros X A. unfold sect_psi.
    refine (@glue_coh_along _ _ _ _ _ Q _ _ (cm_ty R A) _ (cm_ext R X A) X (sect_ob X) A
              (cm_ty_along e X A) (sect_ob _) @ _).
    apply (ap (fun w => cat_comp (cat_comp (cat_comp w _) _) _)).
    exact (ap idtomor (concat_p1 _)^
           @ (cm_pseudo_rho (cwfmor_compose R (cwf_glue_pr_m Q)) X A)^).
  Qed.

  (** The pseudo cwf-transformation from [pr_M · R] to [Q]. *)
  Definition sect_trans : PseudoCwFTrans RM Q
    := {| pt_phi := sect_phi; pt_psi := sect_psi; pt_coh := sect_coh |}.

  Example sect_trans_phi : pt_phi sect_trans = sect_phi := idpath.

End SectTrans.
