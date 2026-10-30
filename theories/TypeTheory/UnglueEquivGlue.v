(** The glued element for the equivalence structure of [unglue]. At a
    natural generalised element [x] of [[n]], from an element [b] of
    [A], a family [g] of Glue elements on [ψ] and a fibre path [ω] on
    [ψ] from [unglue g] to [b]: [b̃] is [glue_in] of [UnglueEquivFam]'s
    [t] where [φ] holds and of [UnglueEquivFill]'s [ã]. It is [t] where
    [φ] holds and [g] on [ψ], and [unglue b̃] is [ã], so the fill [α̃]
    is a fibre path from [unglue b̃] to [b], equal to [ω] on [ψ]. These
    are the outputs of the equivalence structure at [x]. [GlueWeak] is
    the same glueing with [GlueWeakBase]'s composite in place of [ã].

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical
    type theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1,
    section 7.2, proof of Theorem 9, page 16 ("we conclude by letting
    b̃ = glue [φ ↦ t] ã and α̃ = Comp^i A [φ ↦ β i, ψ ↦ α i] u"):
    [ug_glue] is [b̃]; the fibre path [ug_fibre_path] runs from
    [unglue b̃] at [z = 0] to [b] at [z = 1].

    Contents:
    1. The glued pair's equation
    2. The glued element
    3. The fibre path

    Layer: TypeTheory.
    Dependencies: UnglueEquivFill, UnglueEquivLaws, UnglueEquivFam,
    GlueInMor, GlueFamPartial, GlueEquivStr, GlueUnglueNat,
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
  CartesianCube CubeSieve CubeCofibration KanFamily KanStructure KanPiApp
  PresheafCofType PresheafPartialMap PresheafGlueFibre PresheafGlueAction GlueUnglueNat
  GlueFamPartial GlueEquivStr GlueInMor UnglueEquivFam UnglueEquivLaws UnglueEquivFill.

Section UnglueEquivGlue.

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
  Local Notation partial_map_at := (partial_map_at U El cofc El_cofc pshpic El_pshpic).
  Local Notation partial_of_el := (partial_of_el U El cofc El_cofc pshpic El_pshpic).
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation glue_in := (glue_in U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation ungl := (unglue_map (pshpic := pshpic) (El_pshpic := El_pshpic) (sigc := sigc)
    (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  Section Problem.

    (* One [Context] command (pitfalls, "Universes"). *)
    Context {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
      (w : PshPartialMap φ T A) (K : KanStr A)
      (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
      {n : nat} {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
      (b : PFam A x (ds_top (cube n))) (ψ : DSieve (cube n)) (g : PFam (glue_ty w) x ψ)
      (ω : Tube A (wk x) ψ) (e : IsFibrePath (ungl w) b g ω).

    Local Notation t := (ue_t w E xn b ψ g ω e).
    Local Notation ã := (uf_base w K E xn b ψ g ω e).

    (** * 1. The glued pair's equation *)

    (** [w] of [t]'s partial element is [ã], restricted. *)
    Lemma ug_eq {m : cart_cube} (f : hom m (cube n))
      : partial_map_at w (m; x m f) (glue_fam_partial w xn t f)
        = partial_of_el φ (m; x m f) (ã.1 m f idpath).
    Proof.
      apply (equiv_inj (El_pshpic _ _)).
      refine (eisretr _ _ @ _ @ (eisretr _ _)^).
      apply path_pshtm. intros [L [g0 y]]. apply elv_inj.
      refine (ap (fun Z => elv (w.1 _ (Z.1 (L; (g0; y)))))
                (glue_fam_partial_tm U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                   w xn t f) @ _).
      refine (elv_cpshmap U El w (ap (fun r => ((L; r) : elements (Restr Γ φ)))
                                    (fam_pt xn f g0 y))^
                (elv_transport (fun r => cpsh_ob T (L; r)) _ _) @ _).
      refine ((unglue_at_true w (L; x L (cat_comp g0 f)) _ idpath (fam_cof xn f g0 y)
                 (t.1 L (cat_comp g0 f) (fam_cof xn f g0 y)))^ @ _).
      refine (ap elv (uf_base_t w K E xn b ψ g ω e L (cat_comp g0 f) (fam_cof xn f g0 y)
                        idpath) @ _).
      exact (ap elv (ã.2 m L g0 f _ idpath idpath (xn m L g0 f) idpath)^
             @ (elv_cpsh_mor A idpath (xn m L g0 f) (g0; idpath) (g0; xn m L g0 f) idpath
                  idpath)^).
    Qed.

    (** * 2. The glued element *)

    (** [b̃ = glue [φ ↦ t] ã]. *)
    Definition ug_glue : PFam (glue_ty w) x (ds_top (cube n)).
    Proof.
      exists (fun m f _ => glue_in w (m; x m f) (glue_fam_partial w xn t f) (ã.1 m f idpath)
                             (ug_eq f)).
      intros m k g0 f f' h h' e0 q0.
      pose (pv := glue_fam_partial_mor w xn t g0 f f' e0 q0).
      pose (py := ã.2 m k g0 f f' idpath idpath e0 q0).
      refine (glue_in_mor w ((g0; e0) : hom (A := elements Γ) (m; x m f) (k; x k f')) _ _ _
                (ap (partial_map_at w _) pv @ ug_eq f' @ ap (partial_of_el φ _) py^) @ _).
      exact (path_glue_in w _ pv py _ _).
    Defined. (* data: the glued element is computed with *)

    Example ug_glue_value (m : cart_cube) (f : hom m (cube n)) (u : ds_holds (ds_top (cube n)) f)
      : ug_glue.1 m f u
        = glue_in w (m; x m f) (glue_fam_partial w xn t f) (ã.1 m f idpath) (ug_eq f)
      := idpath.

    (** [unglue b̃] is [ã]. *)
    Lemma ug_unglue : PAgree (A := A) ã (pfam_map (ungl w) ug_glue).
    Proof.
      intros m f u u'.
      exact (unglue_glue U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
               w _ _ _ _)^.
    Qed.

    (** Where [φ] holds it is [t]. *)
    Lemma ug_glue_t : PAgree (A := glue_ty w) t ug_glue.
    Proof.
      intros m f h u. apply elv_inj.
      exact ((elv_transport_El _ _)^
             @ (glue_fam_partial_eval w xn t f ((El_cofc _)^-1 h) h)^
             @ (glue_in_at_true w (m; x m f) _ idpath h _ _ _)^).
    Qed.

    (** On [ψ] it is [g]. *)
    Lemma ug_glue_g : PAgree (A := glue_ty w) g ug_glue.
    Proof.
      intros m f p u. apply (glue_ext w (m; x m f)).
      - exact (uf_base_g w K E xn b ψ g ω e m f p idpath
               @ (unglue_glue U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                    w _ _ _ _)^).
      - intros [L δ] [h0 e1] pa. apply elv_inj.
        pose (h1 := h0 : hom (A := cart_cube) L m).
        pose (Q := e1^ @ xn m L h1 f : δ = x L (cat_comp h1 f)).
        pose (p' := ds_closed ψ h1 f p : ds_holds ψ (cat_comp h1 f)).
        pose (pt := transport (fun r => cof_at φ (L; r) = true) Q pa
                    : ds_holds (cof_sieve φ xn) (cat_comp h1 f)).
        refine (elv_cpsh_mor (glue_ty w) idpath Q (h0; e1) (h1; xn m L h1 f) idpath idpath @ _).
        refine (ap elv (g.2 m L h1 f _ p p' (xn m L h1 f) idpath) @ _).
        refine (ap elv (ue_t_g w E xn b ψ g ω e L _ p' pt @ ug_glue_t L _ pt idpath) @ _).
        refine (ap elv (ug_glue.2 m L h1 f _ u idpath (xn m L h1 f) idpath)^ @ _).
        exact (elv_cpsh_mor (glue_ty w) idpath Q^ (h1; xn m L h1 f) (h0; e1) idpath idpath).
    Qed.

    (** * 3. The fibre path *)

    (** [α̃] runs from [unglue b̃] to [b]. *)
    Lemma ug_fibre_path : IsFibrePath (ungl w) b ug_glue (uf_path w K E xn b ψ g ω e).
    Proof.
      split.
      - intros m f h p.
        exact (uf_path_base w K E xn b ψ g ω e m f h p @ ug_unglue m _ idpath h).
      - exact (uf_path_end w K E xn b ψ g ω e).
    Qed.

  End Problem.

End UnglueEquivGlue.

Arguments ug_eq {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn b ψ g ω e {m} f.
Arguments ug_glue {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn b ψ g ω e.
Arguments ug_unglue {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn b ψ g ω e _ _ _ _.
Arguments ug_glue_t {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn b ψ g ω e _ _ _ _.
Arguments ug_glue_g {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn b ψ g ω e _ _ _ _.
Arguments ug_fibre_path {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn b ψ g ω e.
