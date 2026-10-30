(** Theorem 9's fill and glued element, along a substitution. For
    [σ : Δ → Γ], the fill [UnglueEquivFill.uf_fill], its path
    [uf_path] and base [uf_base], and the glued element
    [UnglueEquivGlue.ug_glue] of [w[σ]], [kan_subst σ A K] and
    [glue_eqv_subst σ w E], from inputs over a line [x] of [Δ], have the
    values of those of [w], [K] and [E] from inputs with the same values
    over a line equal to [σ ∘ x]: the fill's tube is a join of [ue_tube]
    and [ω] ([UnglueEquivFamSubst.ue_tube_subst]), [K]'s fill along [σ]
    is [K]'s fill of the pushed problem ([KanFillSubst.kan_fill_subst]),
    and the glued element is compared across [glue_ty_subst] by its
    [unglue] and its values where [φ] holds, as
    [GlueWeakSubst.weak_glue_subst] compares weak glueing.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    7.2, proof of Theorem 9, page 16: its [α̃], [ã] and
    [b̃ = glue [φ ↦ t] ã] are judgements in [Γ], so stable under
    substitution.

    Contents:
    1. The fill, its path and its base
    2. The glued element

    Layer: TypeTheory.
    Dependencies: UnglueEquivFamSubst, UnglueEquivGlue, UnglueEquivFill,
    UnglueEquivFam, GlueWeakSubst, GlueValueSubst, KanFillSubst, KanFillValue,
    KanAdjustSubst, KanCapRead, KanFill, GlueInMor, GlueFamPartial,
    PresheafGlueSubst, PresheafPartialMapSubst, PresheafPartialSubst, GlueDataSubst,
    GlueEquivSubst, GlueEquivStr, GlueUnglueNat, PresheafGlueAction,
    PresheafGlueFibre, PresheafPartialMap, PresheafCofType, KanSubst,
    KanPiApp, KanStructure, KanFamily, CubeCofibration, CubeSieve,
    CartesianCube, PresheafPiData, PresheafCwF, PresheafTypes, CwF;
    Categories Category, Functor, NaturalTransformation, Presheaf,
    Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData CartesianCube
  CubeSieve CubeCofibration KanFamily KanStructure KanSubst KanPiApp KanFill KanFillValue
  KanCapRead KanAdjustSubst KanFillSubst PresheafCofType PresheafPartialMap PresheafGlueFibre
  PresheafGlueAction GlueUnglueNat GlueEquivStr GlueEquivSubst PresheafPartialSubst
  PresheafPartialMapSubst PresheafGlueSubst GlueDataSubst GlueFamPartial GlueInMor GlueWeakSubst
  GlueValueSubst UnglueEquivFam UnglueEquivFill UnglueEquivGlue UnglueEquivFamSubst.

Section UnglueEquivFillSubst.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (cofc : Bool -> U) (El_cofc : forall b : Bool, El (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U El cart_cube (yoneda_obj cart_cube I) -> U)
    (El_pshpic : forall (I : cart_cube) (W : PiData U El cart_cube (yoneda_obj cart_cube I)),
        El (pshpic I W) <~> PiTm U El cart_cube W)
    (sigc : forall u : U, (El u -> U) -> U)
    (El_sigc : forall (u : U) (b : El u -> U), El (sigc u b) <~> {x : El u & El (b x)})
    (idc : forall u : U, El u -> El u -> U)
    (El_idc : forall (u : U) (x y : El u), El (idc u x y) <~> x = y).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation M := (psh_cwf U El cart_cube).
  Local Notation Ty := (cwf_ty M).
  Local Notation Restr := (psh_restrict U El cofc El_cofc).
  Local Notation incl := (psh_restrict_incl U El cofc El_cofc).
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation partial_map_subst := (partial_map_subst U El cofc El_cofc).
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation glue_ty_subst :=
    (glue_ty_subst U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation ungl := (unglue_map (pshpic := pshpic) (El_pshpic := El_pshpic) (sigc := sigc)
    (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  #[local] Instance ishprop_El_cofc_ugsubst (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  Section Fill.

    (* One [Context] command (pitfalls, "Universes"). *)
    Context {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)}
      {A : Ty Γ} (w : PshPartialMap φ T A) (K : KanStr A)
      (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
      {n : nat} {x : GenEl (Γ := Δ) (cube n)} (xn : IsNaturalEl x)
      (b : PFam (psh_ty_mor U El cart_cube σ A) x (ds_top (cube n))) (ψ : DSieve (cube n))
      (g : PFam (glue_ty (partial_map_subst σ w)) x ψ)
      (ω : Tube (psh_ty_mor U El cart_cube σ A) (wk x) ψ)
      (e : IsFibrePath (ungl (partial_map_subst σ w)) b g ω)
      {x' : GenEl (Γ := Γ) (cube n)} (Q : genel_push σ x = x') (xn' : IsNaturalEl x')
      (b' : PFam A x' (ds_top (cube n))) (g' : PFam (glue_ty w) x' ψ)
      (ω' : Tube A (wk x') ψ) (e' : IsFibrePath (ungl w) b' g' ω')
      (hb : forall m f p p', elv (b.1 m f p) = elv (b'.1 m f p'))
      (hg : forall m f p p', elv (g.1 m f p) = elv (g'.1 m f p'))
      (hω : forall m f p p', elv (ω.1 m f p) = elv (ω'.1 m f p')).

    Local Notation Kσ := (kan_subst σ A K).
    Local Notation Eσ := (glue_eqv_subst σ w E).
    Local Notation wσ := (partial_map_subst σ w).

    (** * 1. The fill, its path and its base *)

    (** [K]'s fill along [σ] is [K]'s fill of the pushed problem, whose
        tube and cap have the values of [w]'s. *)
    Lemma uf_fill_subst (m : cart_cube) (f1 : hom m (cube (S n)))
      (u u' : ds_holds (ds_top (cube (S n))) f1)
      : elv ((uf_fill wσ Kσ Eσ xn b ψ g ω e).1 m f1 u)
        = elv ((uf_fill w K E xn' b' ψ g' ω' e').1 m f1 u').
    Proof.
      pose proof (ue_tube_subst σ w E xn b ψ g ω e Q xn' b' g' ω' e' hb hg hω) as Pβ.
      destruct Q. unfold uf_fill.
      refine (kan_fill_subst σ A K _ _ _ _ _ _ _ m f1 u @ _).
      unshelve refine (kan_fill_elv K _ _ (fun _ _ => idpath) idpath _ _ _ _ _ _ _ _ _ m f1 u' u).
      - apply path_dsieve. intros d f2. reflexivity.
      - (* the tube: [β] where [φ] holds, [ω] on [ψ] *)
        intros m0 f0 h h'. cbn [pfam_push uf_tube pfam_mono pr1].
        refine (pfam_join_elv_ty
                  (ue_tube wσ Eσ xn b ψ g ω e
                   : PFam (psh_ty_mor U El cart_cube σ A) (wk x)
                       (ds_pull (cof_sieve (nattrans_comp σ φ) xn) (cube_wk n)))
                  (ω : PFam (psh_ty_mor U El cart_cube σ A) (wk x) (ds_pull ψ (cube_wk n))) _
                  (ue_tube w E xn' b' ψ g' ω' e'
                   : PFam A (wk (genel_push σ x)) (ds_pull (cof_sieve φ xn') (cube_wk n)))
                  (ω' : PFam A (wk (genel_push σ x)) (ds_pull ψ (cube_wk n))) _
                  f0 f0 (fun q => q) (fun q => q) _ _ h' h).
        + intros q q'. exact (Pβ _ _ q q').
        + intros q q'. exact (hω _ _ q q').
      - (* the cap: [b] *)
        intros m0 f0 h h'. exact (hb _ _ _ _).
    Qed.

    Lemma uf_path_subst (m : cart_cube) (f1 : hom m (cube (S n)))
      (p p' : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) f1)
      : elv ((uf_path wσ Kσ Eσ xn b ψ g ω e).1 m f1 p)
        = elv ((uf_path w K E xn' b' ψ g' ω' e').1 m f1 p').
    Proof. exact (uf_fill_subst m f1 idpath idpath). Qed.

    Lemma uf_base_subst (m : cart_cube) (f : hom m (cube n))
      (u u' : ds_holds (ds_top (cube n)) f)
      : elv ((uf_base wσ Kσ Eσ xn b ψ g ω e).1 m f u)
        = elv ((uf_base w K E xn' b' ψ g' ω' e').1 m f u').
    Proof.
      cbn [uf_base cap_read pfam_repoint pfam_mono pfam_restrict pr1].
      refine (elv_transport (fun r => cpsh_ob (psh_ty_mor U El cart_cube σ A) (m; r)) _ _ @ _
              @ (elv_transport (fun r => cpsh_ob A (m; r)) _ _)^).
      exact (uf_fill_subst m _ idpath idpath).
    Qed.

    (** * 2. The glued element *)

    (** [b̃ = glue [φ ↦ t] ã], along [σ]: equal [unglue] and equal values
        where [φ] holds, across [glue_ty_subst]. *)
    Lemma ug_glue_subst (m : cart_cube) (f : hom m (cube n))
      (u u' : ds_holds (ds_top (cube n)) f)
      : elv ((ug_glue wσ Kσ Eσ xn b ψ g ω e).1 m f u)
        = elv ((ug_glue w K E xn' b' ψ g' ω' e').1 m f u').
    Proof.
      pose proof (uf_base_subst m f idpath idpath) as Pa.
      pose proof (ue_t_subst σ w E xn b ψ g ω e Q xn' b' g' ω' e' hb hg hω) as Pt.
      destruct Q.
      pose (G := ug_glue wσ Kσ Eσ xn b ψ g ω e).
      pose (G' := ug_glue w K E xn' b' ψ g' ω' e').
      refine (_ @ elv_transport (fun B : Ty Δ => cpsh_ob B (m; x m f)) (glue_ty_subst σ w)
                                (G'.1 m f u')).
      apply ap. apply (glue_ext wσ (m; x m f)).
      - (* [unglue]: the bases [ã] *)
        refine (_ @ (unglue_glue_ty_subst σ w (m; x m f) (G'.1 m f u'))^).
        refine (unglue_glue U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                  wσ (m; x m f) _ _ _ @ _
                @ (unglue_glue U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                     w (elements_on_nattrans σ (m; x m f)) _ _ _)^).
        apply elv_inj. exact Pa.
      - (* where [φ] holds: [t] *)
        intros [L δ] g0 pa. apply elv_inj.
        refine (_ @ (elv_cpsh_mor_transport (glue_ty_subst σ w) g0 (G'.1 m f u'))^).
        refine (elv_pfam_mor _ xn G f u g0 idpath @ _
                @ (elv_pfam_mor (glue_ty w) xn' G' f u' _ idpath)^).
        pose (pt := transport (fun r => cof_at (nattrans_comp σ φ) (L; r) = true)
                      (g0.2^ @ xn m L g0.1 f) pa).
        exact ((ap elv (ug_glue_t wσ Kσ Eσ xn b ψ g ω e L _ pt idpath))^
               @ Pt _ _ pt pt
               @ ap elv (ug_glue_t w K E xn' b' ψ g' ω' e' L _ pt idpath)).
    Qed.

  End Fill.

End UnglueEquivFillSubst.

Arguments uf_fill_subst {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ
  {φ T A} w K E {n x} xn b ψ g ω e {x'} Q xn' b' g' ω' e' hb hg hω m f1 u u'.
Arguments uf_path_subst {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ
  {φ T A} w K E {n x} xn b ψ g ω e {x'} Q xn' b' g' ω' e' hb hg hω m f1 p p'.
Arguments uf_base_subst {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ
  {φ T A} w K E {n x} xn b ψ g ω e {x'} Q xn' b' g' ω' e' hb hg hω m f u u'.
Arguments ug_glue_subst {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ
  {φ T A} w K E {n x} xn b ψ g ω e {x'} Q xn' b' g' ω' e' hb hg hω m f u u'.
