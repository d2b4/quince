(** The outputs of [UnglueEquivFill] and [UnglueEquivGlue] stable under
    restriction. Inputs [b'], [g'], [ω'] at [x h] whose values are
    those of [b], [g], [ω] at [x] at the composed maps have, at each
    map, the fill, its end [ã] and the glued element [b̃] of the inputs
    at [x] at the composed map. The fill's problem over [x h ∘ wk] has
    the values of the problem over [x ∘ wk] along [h↑], by
    [ue_tube_uniform] on [φ] and [ω]'s on [ψ], so [kan_fill_restrict_elv]
    applies; [ã] follows by [cap_read_uniform], and [b̃] as in
    [GlueWeak.weak_glue_uniform], with [ue_t_uniform] for [t].

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical
    type theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1,
    section 7.2, proof of Theorem 9, page 16: [b̃] and [α̃] are given
    by judgements in the context [Γ], so stable under substitution;
    here that is their uniformity in [[n]].

    Contents:
    1. The fill
    2. The path and its end
    3. The glued element

    Layer: TypeTheory.
    Dependencies: UnglueEquivGlue, UnglueEquivFill, UnglueEquivLaws,
    UnglueEquivFam, GlueWeakBase, KanFillValue, KanCapRead, KanFill,
    KanJoin, GlueInMor, GlueFamPartial, GlueEquivStr, GlueUnglueNat,
    PresheafGlueAction, PresheafGlueFibre, PresheafPartialMap,
    PresheafCofType, KanPiApp, KanStructure, KanFamily,
    CubeCofibration, CubeSieve, CartesianCube, PresheafPiData,
    PresheafCwF, PresheafTerms, PresheafTypes, CwF; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements, Yoneda; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafTerms PresheafCwF PresheafPiData
  CartesianCube CubeSieve CubeCofibration KanFamily KanStructure KanPiApp KanJoin KanFill
  KanFillValue KanCapRead PresheafCofType PresheafPartialMap PresheafGlueFibre
  PresheafGlueAction GlueUnglueNat GlueFamPartial GlueEquivStr GlueInMor GlueWeakBase
  UnglueEquivFam UnglueEquivLaws UnglueEquivFill UnglueEquivGlue.

Section UnglueEquivUniform.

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
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation ungl := (unglue_map (pshpic := pshpic) (El_pshpic := El_pshpic) (sigc := sigc)
    (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  Section Uniform.

    (* One [Context] command (pitfalls, "Universes"). *)
    Context {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
      (w : PshPartialMap φ T A) (K : KanStr A)
      (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
      {j n : nat} (h : hom (cube j) (cube n)) {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
      (b : PFam A x (ds_top (cube n))) (ψ : DSieve (cube n)) (g : PFam (glue_ty w) x ψ)
      (ω : Tube A (wk x) ψ) (e : IsFibrePath (ungl w) b g ω)
      (b' : PFam A (genel_restrict h x) (ds_top (cube j)))
      (g' : PFam (glue_ty w) (genel_restrict h x) (ds_pull ψ h))
      (ω' : Tube A (wk (genel_restrict h x)) (ds_pull ψ h))
      (e' : IsFibrePath (ungl w) b' g' ω')
      (hb : forall m f p p', b'.1 m f p' = b.1 m (cat_comp f h) p)
      (hg : forall m f p p', g'.1 m f p' = g.1 m (cat_comp f h) p)
      (hω : forall m f1 p p', elv (ω'.1 m f1 p') = elv (ω.1 m (cat_comp f1 (cube_lift h)) p)).

    Local Notation xn' := (isnaturalel_restrict h xn).

    (** * 1. The fill *)

    Lemma uf_fill_uniform (m : cart_cube) (f1 : hom m (cube (S j)))
      (u : ds_holds (ds_top (cube (S j))) f1)
      (u' : ds_holds (ds_top (cube (S n))) (cat_comp f1 (cube_lift h)))
      : elv ((uf_fill w K E xn' b' (ds_pull ψ h) g' ω' e').1 m f1 u)
        = elv ((uf_fill w K E xn b ψ g ω e).1 m (cat_comp f1 (cube_lift h)) u').
    Proof.
      pose (Q := fun (k : cart_cube) (f2 : hom k (cube (S j)))
                   => (assoc f2 _ _)^ @ ap (cat_comp f2) (cube_lift_wk h) @ assoc f2 _ _
                 : cat_comp (cat_comp f2 (cube_lift h)) (cube_wk n)
                   = cat_comp (cat_comp f2 (cube_wk j)) h).
      unfold uf_fill.
      refine (kan_fill_restrict_elv K h (x := wk x) (x' := wk (genel_restrict h x))
                (r := inr true) (r' := inr true) _ _ _ _ _ _ _ _ (fun k f2 => ap (x k) (Q k f2)^)
                idpath _ _ _ m f1 u u').
      - apply path_dsieve. intros d f2. reflexivity.
      - intros k f2 hh hh'.
        cbn [tube_restrict pfam_mono pfam_restrict pr1 uf_tube].
        refine (pfam_join_elv (A := A)
                  (ue_tube w E xn' b' (ds_pull ψ h) g' ω' e'
                   : PFam A (wk (genel_restrict h x)) (ds_pull (cof_sieve φ xn') (cube_wk j)))
                  (ω' : PFam A (wk (genel_restrict h x)) (ds_pull (ds_pull ψ h) (cube_wk j)))
                  (pagree_sym (A := A) (ue_tube_ω w E xn' b' (ds_pull ψ h) g' ω' e'))
                  (ue_tube w E xn b ψ g ω e
                   : PFam A (wk x) (ds_pull (cof_sieve φ xn) (cube_wk n)))
                  (ω : PFam A (wk x) (ds_pull ψ (cube_wk n)))
                  (pagree_sym (A := A) (ue_tube_ω w E xn b ψ g ω e))
                  f2 (cat_comp f2 (cube_lift h)) _ _ _ _ hh' _).
        + intro q. exact (transport (fun z => ds_holds (cof_sieve φ xn) z) (Q k f2)^ q).
        + intro q. exact (transport (fun z => ds_holds ψ z) (Q k f2)^ q).
        + intros q q'.
          exact (ue_tube_uniform w E h xn b ψ g ω e b' g' ω' e' hb hg hω k f2 q' q).
        + intros q q'. exact (hω k f2 q' q).
      - intros k f2 hh hh'.
        refine (ap elv (hb k _ idpath idpath) @ _).
        exact (elv_pfam (C := A) b (Q k f2)^ _ _).
    Qed.

    (** * 2. The path and its end *)

    Lemma uf_path_uniform (m : cart_cube) (f1 : hom m (cube (S j)))
      (p : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) (cat_comp f1 (cube_lift h)))
      (p' : ds_holds (ds_pull (ds_top (cube j)) (cube_wk j)) f1)
      : elv ((uf_path w K E xn' b' (ds_pull ψ h) g' ω' e').1 m f1 p')
        = elv ((uf_path w K E xn b ψ g ω e).1 m (cat_comp f1 (cube_lift h)) p).
    Proof. exact (uf_fill_uniform m f1 idpath idpath). Qed.

    Lemma uf_base_uniform (m : cart_cube) (f : hom m (cube j))
      (u : ds_holds (ds_top (cube n)) (cat_comp f h)) (u' : ds_holds (ds_top (cube j)) f)
      : elv ((uf_base w K E xn' b' (ds_pull ψ h) g' ω' e').1 m f u')
        = elv ((uf_base w K E xn b ψ g ω e).1 m (cat_comp f h) u).
    Proof.
      apply (cap_read_uniform h x (inr false)). intros m0 f0 p p'.
      exact (uf_fill_uniform m0 f0 idpath idpath).
    Qed.

    (** * 3. The glued element *)

    Lemma ug_glue_uniform (m : cart_cube) (f : hom m (cube j))
      (u : ds_holds (ds_top (cube n)) (cat_comp f h)) (u' : ds_holds (ds_top (cube j)) f)
      : (ug_glue w K E xn' b' (ds_pull ψ h) g' ω' e').1 m f u'
        = (ug_glue w K E xn b ψ g ω e).1 m (cat_comp f h) u.
    Proof.
      apply path_glue_in.
      - apply (equiv_inj (El_pshpic _ _)).
        refine (glue_fam_partial_tm U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                  w _ _ f @ _ @ (glue_fam_partial_tm U El cofc El_cofc pshpic El_pshpic sigc
                                    El_sigc idc El_idc w xn _ (cat_comp f h))^).
        apply path_pshtm. intros [L [g0 y]]. apply elv_inj.
        refine (elv_transport (fun r => cpsh_ob T (L; r)) _ _ @ _
                @ (elv_transport (fun r => cpsh_ob T (L; r)) _ _)^).
        refine (elv_transport_El _ _ @ _ @ (elv_transport_El _ _)^).
        match goal with |- elv ((ue_t _ _ _ _ _ _ _ _).1 _ _ ?p) = _ =>
          exact (ap elv (ue_t_uniform w E h xn b ψ g ω e b' g' ω' e' hb hg hω L (cat_comp g0 f)
                           p p)
                 @ elv_pfam (C := glue_ty w) (ue_t w E xn b ψ g ω e) (assoc g0 f h)^ _ _)
        end.
      - exact (elv_inj (uf_base_uniform m f idpath idpath)).
    Qed.

  End Uniform.

End UnglueEquivUniform.

Arguments uf_fill_uniform {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {j n} h {x} xn b ψ g ω e b' g' ω' e' hb hg hω m f1 u u'.
Arguments uf_path_uniform {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {j n} h {x} xn b ψ g ω e b' g' ω' e' hb hg hω m f1 p p'.
Arguments uf_base_uniform {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {j n} h {x} xn b ψ g ω e b' g' ω' e' hb hg hω m f u u'.
Arguments ug_glue_uniform {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {j n} h {x} xn b ψ g ω e b' g' ω' e' hb hg hω m f u u'.
