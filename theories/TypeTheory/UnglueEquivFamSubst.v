(** Theorem 9's family where [φ] holds, along a substitution. For
    [σ : Δ → Γ], the Glue family [UnglueEquivFam.ue_t] and the tube
    [ue_tube] of [w[σ]] and [glue_eqv_subst σ w E], from inputs over a
    line [x] of [Δ], have the values of those of [w] and [E] from inputs
    with the same values over any line equal to [σ ∘ x]: both read the
    equivalence structure along the lift of the line where [φ] holds,
    and [w[σ]]'s structure there is [E]'s
    ([GlueDataSubst.elv_glue_eqv_subst_el],
    [GlueValueSubst.elv_glue_eqv_subst_path]).

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    7.2, proof of Theorem 9, page 16: its [t] and [β] are judgements in
    [Γ], so stable under substitution.

    Contents:
    1. The family and the tube along the substitution

    Layer: TypeTheory.
    Dependencies: UnglueEquivFam, UnglueEquivSieve, GlueValueSubst,
    GlueDataSubst, GlueEquivFam, GlueEquivSieve, GlueEquivLift,
    PresheafGlueSubst, PresheafPartialMapSubst, PresheafPartialSubst,
    GlueEquivSubst, GlueEquivStr, GlueUnglueNat, PresheafGlueAction,
    PresheafGlueFibre, PresheafPartialMap, PresheafCofType, KanSubst,
    KanPiApp, KanStructure, KanFamily, CubeCofibration, CubeSieve,
    CartesianCube, PresheafPiData, PresheafCwF, PresheafTypes, CwF;
    Categories Category, Functor, NaturalTransformation, Presheaf,
    Elements, RelativeKleisli, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData CartesianCube
  CubeSieve CubeCofibration KanFamily KanStructure KanSubst KanPiApp PresheafCofType
  PresheafPartialMap PresheafGlueFibre PresheafGlueAction GlueUnglueNat GlueEquivStr GlueEquivSubst
  PresheafPartialSubst PresheafPartialMapSubst PresheafGlueSubst GlueDataSubst GlueEquivLift
  GlueEquivSieve GlueEquivFam GlueValueSubst UnglueEquivSieve UnglueEquivFam.

Section UnglueEquivFamSubst.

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
  Local Notation ungl := (unglue_map (pshpic := pshpic) (El_pshpic := El_pshpic) (sigc := sigc)
    (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  #[local] Instance ishprop_El_cofc_ufsubst (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (** * 1. The family and the tube along the substitution *)

  Section Fam.

    (* One [Context] command (pitfalls, "Universes"). *)
    Context {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)}
      {A : Ty Γ} (w : PshPartialMap φ T A)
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

    Local Notation Eσ := (glue_eqv_subst σ w E).
    Local Notation wσ := (partial_map_subst σ w).

    (** [ω] and [ω'] read along the lift of [f] have the same values. *)
    Lemma tube_lift_subst {m : cart_cube} (f : hom m (cube n))
      (p : ds_holds (cof_sieve (nattrans_comp σ φ) xn) f) (p' : ds_holds (cof_sieve φ xn') f)
      (l : cart_cube) (f1 : hom l (cube (S (rkl_ob m))))
      (h : ds_holds (ds_pull (ds_pull ψ f) (cube_wk _)) f1)
      : elv ((tube_lift U El cofc El_cofc xn ψ ω f p).1 l f1 h)
        = elv ((tube_lift U El cofc El_cofc xn' ψ ω' f p').1 l f1 h).
    Proof.
      pose (h1 := transport (fun k => ds_holds ψ k) (lift_wk_path f f1)^ h).
      exact (elv_tube_lift U El cofc El_cofc xn ψ ω f p l f1 h h1 @ hω _ _ h1 h1
             @ (elv_tube_lift U El cofc El_cofc xn' ψ ω' f p' l f1 h h1)^).
    Qed.

    (** Cohen et al.'s [t], along [σ]. *)
    Lemma ue_t_subst (m : cart_cube) (f : hom m (cube n))
      (p : ds_holds (cof_sieve (nattrans_comp σ φ) xn) f) (p' : ds_holds (cof_sieve φ xn') f)
      : elv ((ue_t wσ Eσ xn b ψ g ω e).1 m f p) = elv ((ue_t w E xn' b' ψ g' ω' e').1 m f p').
    Proof.
      refine (elv_ue_t_val wσ Eσ xn b ψ g ω e f p @ _
              @ (elv_ue_t_val w E xn' b' ψ g' ω' e' f p')^).
      pose proof (tube_lift_subst f p p') as P. destruct Q.
      unshelve refine (elv_glue_eqv_subst_el σ w E _ _ (ds_pull ψ f) _ _ _ _ _ _ _ _ _ _ _ _ _ _
                         m (cat_id m) idpath).
      - apply path_forall; intro l; apply path_forall; intro g0.
        apply path_sigma_hprop. reflexivity.
      - intros m0 f0 h. exact (hb _ _ _ _)^.
      - intros m0 f0 h. exact (elv_transport_El _ _ @ (hg _ _ _ _)^ @ (elv_transport_El _ _)^).
      - intros m0 f0 h. exact (P m0 f0 h)^.
    Qed.

    (** Cohen et al.'s [β], along [σ]. *)
    Lemma ue_tube_subst (m : cart_cube) (f1 : hom m (cube (S n)))
      (p : ds_holds (ds_pull (cof_sieve (nattrans_comp σ φ) xn) (cube_wk n)) f1)
      (p' : ds_holds (ds_pull (cof_sieve φ xn') (cube_wk n)) f1)
      : elv ((ue_tube wσ Eσ xn b ψ g ω e).1 m f1 p)
        = elv ((ue_tube w E xn' b' ψ g' ω' e').1 m f1 p').
    Proof.
      refine (ue_tube_val_value U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc wσ Eσ xn
                b ψ g ω e f1 p @ _
              @ (ue_tube_val_value U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc w E
                   xn' b' ψ g' ω' e' f1 p')^).
      pose proof (tube_lift_subst _ p p') as P. destruct Q.
      unshelve refine (elv_glue_eqv_subst_path σ w E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m
                         (line_at_name f1) idpath).
      - apply path_forall; intro l; apply path_forall; intro g0.
        apply path_sigma_hprop. reflexivity.
      - intros m0 f0 h. exact (hb _ _ _ _)^.
      - intros m0 f0 h. exact (elv_transport_El _ _ @ (hg _ _ _ _)^ @ (elv_transport_El _ _)^).
      - intros m0 f0 h. exact (P m0 f0 h)^.
    Qed.

  End Fam.

End UnglueEquivFamSubst.

Arguments tube_lift_subst {_ U El cofc El_cofc Γ Δ} σ {φ A n x} xn ψ ω {x'} xn' ω' hω {m} f p
  p' l f1 h.
Arguments ue_t_subst {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ
  {φ T A} w E {n x} xn b ψ g ω e {x'} Q xn' b' g' ω' e' hb hg hω m f p p'.
Arguments ue_tube_subst {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ
  {φ T A} w E {n x} xn b ψ g ω e {x'} Q xn' b' g' ω' e' hb hg hω m f1 p p'.
