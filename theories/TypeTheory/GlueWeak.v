(** Weak glueing. At a natural generalised element [x] of [[n]], from
    an element [b] of [A], a family [g] of Glue elements on [ψ] whose
    [unglue] is [b], and a Glue family [t] on [cof_sieve φ] with a path
    [ω] from [unglue t] to [b] that is constant on [ψ], and [g] equal to
    [t] where both are defined: the total family
    [glue(φ, t, com^{1→0}_A [φ ↦ ω, ψ ↦ unglue g] (b))] of Glue
    elements, equal to [t] where [φ] holds and to [g] on [ψ], and
    uniform in [[n]].

    The glued element at [f] is [glue_in] of [t]'s partial element at
    [x f] ([glue_fam_partial]) and [GlueWeakBase]'s composite, so no
    case on [φ] is made: where [φ] holds, [glue_in] is the partial
    element at the identity, which is [t]. It agrees with [g] by
    [glue_ext]: both have [unglue] [b], and their restrictions to points
    where [φ] holds are [t]'s.

    Original, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), section 2.11, page 448 (weak glue introduction:
    [wglue (α ↦ h)(b)(β ↦ g) := glue (α ↦ fst(h))
    (com^{1→0}_B [α ↦ x.snd(h)x, β ↦ _.unglue(g)] (b))
    : Glue (α ↦ (T, f)) (B)[β ↦ g]]).

    Contents:
    1. The glued pair's equation
    2. Weak glueing
    3. Uniformity

    Layer: TypeTheory.
    Dependencies: GlueWeakBase, GlueInMor, GlueFamPartial, GlueEquivStr,
    GlueUnglueNat, PresheafGlueAction, PresheafGlueFibre,
    PresheafPartialMap, PresheafCofType, KanPiApp, KanStructure,
    KanFamily, CubeCofibration, CubeSieve, CartesianCube, PresheafPiData,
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
  GlueFamPartial GlueEquivStr GlueInMor GlueWeakBase.

Section GlueWeak.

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
  Local Notation PartTy := (psh_partial_ty U El cofc El_cofc pshpic El_pshpic).
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation partial_map_at := (partial_map_at U El cofc El_cofc pshpic El_pshpic).
  Local Notation partial_of_el := (partial_of_el U El cofc El_cofc pshpic El_pshpic).
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation glue_in := (glue_in U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation ungl := (unglue_map (pshpic := pshpic) (El_pshpic := El_pshpic) (sigc := sigc)
    (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  Section Weak.

    Context {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
      (w : PshPartialMap φ T A) (K : KanStr A)
      {n : nat} {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
      (b : PFam A x (ds_top (cube n))) (ψ : DSieve (cube n)) (g : PFam (glue_ty w) x ψ)
      (gb : PAgree (A := A) (pfam_map (ungl w) g) b) (t : PFam (glue_ty w) x (cof_sieve φ xn))
      (ω : Tube A (wk x) (cof_sieve φ xn)) (e : IsFibrePath (ungl w) b t ω)
      (gω : PAgree (A := A) (tube_const (pfam_map (ungl w) g)) ω)
      (gt : PAgree (A := glue_ty w) g t).

    Local Notation wb := (wg_base w K xn b ψ g gb t ω e gω).

    (** * 1. The glued pair's equation *)

    (** [w] of the partial element is the composite, restricted. *)
    Lemma wg_eq {m : cart_cube} (f : hom m (cube n))
      : partial_map_at w (m; x m f) (glue_fam_partial w xn t f)
        = partial_of_el φ (m; x m f) (wb.1 m f idpath).
    Proof.
      apply (equiv_inj (El_pshpic _ _)).
      refine (eisretr _ _ @ _ @ (eisretr _ _)^).
      apply path_pshtm. intros [L [g0 y]]. apply elv_inj.
      (* the partial element at [(g0, y)] is [w] of [t] at [g0 f] *)
      refine (ap (fun Z => elv (w.1 _ (Z.1 (L; (g0; y)))))
                (glue_fam_partial_tm U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                   w xn t f) @ _).
      refine (elv_cpshmap U El w (ap (fun r => ((L; r) : elements (Restr Γ φ)))
                                    (fam_pt xn f g0 y))^
                (elv_transport (fun r => cpsh_ob T (L; r)) _ _) @ _).
      refine ((unglue_at_true w (L; x L (cat_comp g0 f)) _ idpath (fam_cof xn f g0 y)
                 (t.1 L (cat_comp g0 f) (fam_cof xn f g0 y)))^ @ _).
      (* which is the composite at [g0 f], the restriction of its value at [f] *)
      refine (ap elv (wg_base_t w K xn b ψ g gb t ω e gω L (cat_comp g0 f) (fam_cof xn f g0 y)
                        idpath) @ _).
      exact (ap elv (wb.2 m L g0 f _ idpath idpath (xn m L g0 f) idpath)^
             @ (elv_cpsh_mor A idpath (xn m L g0 f) (g0; idpath) (g0; xn m L g0 f) idpath
                  idpath)^).
    Qed.

    (** * 2. Weak glueing *)

    Definition weak_glue : PFam (glue_ty w) x (ds_top (cube n)).
    Proof.
      exists (fun m f _ => glue_in w (m; x m f) (glue_fam_partial w xn t f) (wb.1 m f idpath)
                             (wg_eq f)).
      intros m k g0 f f' h h' e0 q0.
      pose (pv := glue_fam_partial_mor w xn t g0 f f' e0 q0).
      pose (py := wb.2 m k g0 f f' idpath idpath e0 q0).
      refine (glue_in_mor w ((g0; e0) : hom (A := elements Γ) (m; x m f) (k; x k f')) _ _ _
                (ap (partial_map_at w _) pv @ wg_eq f' @ ap (partial_of_el φ _) py^) @ _).
      exact (path_glue_in w _ pv py _ _).
    Defined. (* data: the glued element is computed with *)

    Example weak_glue_value (m : cart_cube) (f : hom m (cube n)) (u : ds_holds (ds_top (cube n)) f)
      : weak_glue.1 m f u
        = glue_in w (m; x m f) (glue_fam_partial w xn t f) (wb.1 m f idpath) (wg_eq f)
      := idpath.

    (** Where [φ] holds it is [t]. *)
    Lemma weak_glue_t : PAgree (A := glue_ty w) t weak_glue.
    Proof.
      intros m f h u. apply elv_inj.
      exact ((elv_transport_El _ _)^
             @ (glue_fam_partial_eval w xn t f ((El_cofc _)^-1 h) h)^
             @ (glue_in_at_true w (m; x m f) _ idpath h _ _ _)^).
    Qed.

    (** On [ψ] it is [g]. *)
    Lemma weak_glue_g : PAgree (A := glue_ty w) g weak_glue.
    Proof.
      intros m f p u. apply (glue_ext w (m; x m f)).
      - exact (wg_base_g w K xn b ψ g gb t ω e gω m f p idpath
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
        refine (ap elv (gt L _ p' pt @ weak_glue_t L _ pt idpath) @ _).
        refine (ap elv (weak_glue.2 m L h1 f _ u idpath (xn m L h1 f) idpath)^ @ _).
        exact (elv_cpsh_mor (glue_ty w) idpath Q^ (h1; xn m L h1 f) (h0; e1) idpath idpath).
    Qed.

  End Weak.

  (** * 3. Uniformity *)

  (** Inputs at [x h] whose values are those of inputs at [x] at the
      composed maps glue to the value at the composed maps. *)
  Lemma weak_glue_uniform {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (K : KanStr A) {j n : nat} (h : hom (cube j) (cube n))
    {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
    (b : PFam A x (ds_top (cube n))) (ψ : DSieve (cube n)) (g : PFam (glue_ty w) x ψ)
    (gb : PAgree (A := A) (pfam_map (ungl w) g) b) (t : PFam (glue_ty w) x (cof_sieve φ xn))
    (ω : Tube A (wk x) (cof_sieve φ xn)) (e : IsFibrePath (ungl w) b t ω)
    (gω : PAgree (A := A) (tube_const (pfam_map (ungl w) g)) ω)
    (b' : PFam A (genel_restrict h x) (ds_top (cube j)))
    (g' : PFam (glue_ty w) (genel_restrict h x) (ds_pull ψ h))
    (gb' : PAgree (A := A) (pfam_map (ungl w) g') b')
    (t' : PFam (glue_ty w) (genel_restrict h x) (cof_sieve φ (isnaturalel_restrict h xn)))
    (ω' : Tube A (wk (genel_restrict h x)) (cof_sieve φ (isnaturalel_restrict h xn)))
    (e' : IsFibrePath (ungl w) b' t' ω')
    (gω' : PAgree (A := A) (tube_const (pfam_map (ungl w) g')) ω')
    (hb : forall m f p p', b'.1 m f p' = b.1 m (cat_comp f h) p)
    (hg : forall m f p p', g'.1 m f p' = g.1 m (cat_comp f h) p)
    (ht : forall m f p p', t'.1 m f p' = t.1 m (cat_comp f h) p)
    (hω : forall m f p p', elv (ω'.1 m f p') = elv (ω.1 m (cat_comp f (cube_lift h)) p))
    (m : cart_cube) (f : hom m (cube j)) (u : ds_holds (ds_top (cube n)) (cat_comp f h))
    (u' : ds_holds (ds_top (cube j)) f)
    : (weak_glue w K (isnaturalel_restrict h xn) b' (ds_pull ψ h) g' gb' t' ω' e' gω').1 m f u'
      = (weak_glue w K xn b ψ g gb t ω e gω).1 m (cat_comp f h) u.
  Proof.
    apply path_glue_in.
    - apply (equiv_inj (El_pshpic _ _)).
      refine (glue_fam_partial_tm U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                w _ t' f @ _ @ (glue_fam_partial_tm U El cofc El_cofc pshpic El_pshpic sigc
                                  El_sigc idc El_idc w xn t (cat_comp f h))^).
      apply path_pshtm. intros [L [g0 y]]. apply elv_inj.
      refine (elv_transport (fun r => cpsh_ob T (L; r)) _ _ @ _
              @ (elv_transport (fun r => cpsh_ob T (L; r)) _ _)^).
      refine (elv_transport_El _ _ @ _ @ (elv_transport_El _ _)^).
      match goal with |- elv (t'.1 _ _ ?p) = _ =>
        exact (ap elv (ht L (cat_comp g0 f) p p) @ elv_pfam (C := glue_ty w) t (assoc g0 f h)^ _ _)
      end.
    - exact (elv_inj (wg_base_uniform w K h xn b ψ g gb t ω e gω b' g' gb' t' ω' e' gω'
                        hb hg hω m f idpath idpath)).
  Qed.

End GlueWeak.

Arguments wg_eq {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K
  {n x} xn b ψ g gb t ω e gω {m} f.
Arguments weak_glue {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K
  {n x} xn b ψ g gb t ω e gω.
Arguments weak_glue_t {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K
  {n x} xn b ψ g gb t ω e gω _ _ _ _.
Arguments weak_glue_g {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K
  {n x} xn b ψ g gb t ω e gω gt _ _ _ _.
Arguments weak_glue_uniform {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w K {j n} h {x} xn b ψ g gb t ω e gω b' g' gb' t' ω' e' gω' hb hg ht hω m f u u'.
