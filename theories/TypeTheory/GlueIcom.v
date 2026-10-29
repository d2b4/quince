(** The incoherent composite of a Glue type. For a composition problem
    in Glue over a line [x] from [r] to [r'], with tube [u] on [β] and
    cap [v], weak glueing at the end [x ∘ ⟨r'/z⟩] of the composite of
    [unglue] in [A], with the extension [GlueEquivFam] gives on
    [β ∨ (r = r')] for the join of [u] and [v], is a family of Glue
    elements; read back on the face [z = r'] it is a cap [icom] there,
    equal to [u] on [β] and to [v] where [r = r']. Where [φ] holds it
    need not be [T]'s composite, hence incoherent.

    Original, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), section 2.11, page 449 ([icom^{z:s→s'}_G (β ↦ z.u) v
    := wglue (α⟨s'/z⟩ ↦ c) (b') [β ↦ u⟨s'/z⟩, s = s' ↦ v]
    : G⟨s'/z⟩ [β ↦ u⟨s'/z⟩, s = s' ↦ v]]).

    Contents:
    1. The glued element at the end
    2. The composite on the face z = r'
    3. Tube and cap

    Layer: TypeTheory.
    Dependencies: GlueIcomProblem, GlueEquivLaws, GlueEquivFam,
    GlueWeak, GlueEquivStr, GlueUnglueNat, PresheafGlueAction,
    PresheafPartialMap, PresheafCofType, KanCoe, KanJoin, KanPiApp,
    KanStructure, KanFamily, CubeCofibration, CubeSieve, CartesianCube,
    PresheafPiData, PresheafCwF, PresheafTypes, CwF; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements, Yoneda;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve CubeCofibration KanFamily KanStructure KanPiApp KanJoin KanCoe
  PresheafCofType PresheafPartialMap PresheafGlueAction GlueUnglueNat GlueEquivStr GlueWeak
  GlueEquivFam GlueEquivLaws GlueIcomProblem.

Section GlueIcom.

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

  Section Problem.

    (* One [Context] command (pitfalls, "Universes"). *)
    Context {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
      (w : PshPartialMap φ T A) (K : KanStr A)
      (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
      {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
      (r r' : dim_term n) (β : DSieve (cube n)) (u : Tube (glue_ty w) x β)
      (v : Cap (glue_ty w) x r) (a : PAgree (A := glue_ty w) u v).

    Local Notation xe := (genel_restrict (dim_inst n r') x).
    Local Notation xen := (isnaturalel_restrict (dim_inst n r') xn).
    Local Notation ψ := (ds_or β (ds_eq r r')).
    Local Notation b' := (ic_b w K xn r r' β u v a).
    Local Notation g := (ic_g w r r' β u v a).
    Local Notation gb := (ic_gb w K xn r r' β u v a).

    (** * 1. The glued element at the end *)

    (** [wglue (α⟨r'/z⟩ ↦ c) (b') [β ↦ u⟨r'/z⟩, r = r' ↦ v]]. *)
    Definition ic_wg : PFam (glue_ty w) xe (ds_top (cube n))
      := weak_glue w K xen b' ψ g gb (ge_t w E xen b' ψ g gb) (ge_tube w E xen b' ψ g gb)
           (ge_fibre_path w E xen b' ψ g gb) (ge_tube_g w E xen b' ψ g gb).

    (** On [β ∨ (r = r')] it is the join of [u] and [v]. *)
    Lemma ic_wg_g : PAgree (A := glue_ty w) g ic_wg.
    Proof.
      exact (weak_glue_g w K xen b' ψ g gb (ge_t w E xen b' ψ g gb) (ge_tube w E xen b' ψ g gb)
               (ge_fibre_path w E xen b' ψ g gb) (ge_tube_g w E xen b' ψ g gb)
               (ge_t_g w E xen b' ψ g gb)).
    Qed.

    (** * 2. The composite on the face z = r' *)

    Definition icom_val {m : cart_cube} (f1 : hom m (cube (S n)))
      (p : ds_holds (cap_sieve n r') f1) : El (cpsh_ob (glue_ty w) (m; x m f1))
      := transport (fun z => El (cpsh_ob (glue_ty w) (m; z))) (ap (x m) (cap_face_factor r' f1 p))
           (ic_wg.1 m (cat_comp f1 (cube_wk n)) idpath).

    Lemma icom_mor {m k : cart_cube} (g0 : hom k m) (f1 : hom m (cube (S n)))
      (f1' : hom k (cube (S n))) (p : ds_holds (cap_sieve n r') f1)
      (p' : ds_holds (cap_sieve n r') f1') (e0 : fmor Γ g0 (x m f1) = x k f1')
      (q : cat_comp g0 f1 = f1')
      : cpsh_mor (glue_ty w) (a := (m; x m f1)) (b := (k; x k f1')) (g0; e0) (icom_val f1 p)
        = icom_val f1' p'.
    Proof.
      apply elv_inj.
      pose (F := cat_comp f1 (cube_wk n)).
      pose (QQ := q^ @ ap (cat_comp g0) (cap_face_factor r' f1 p)^ @ assoc g0 F (dim_inst n r')
                  : f1' = cat_comp (cat_comp g0 F) (dim_inst n r')).
      refine (elv_cpsh_mor (glue_ty w) (ap (x m) (cap_face_factor r' f1 p))^ (ap (x k) QQ)
                (g0; e0) (g0; xen m k g0 F) _
                (elv_transport (fun z => cpsh_ob (glue_ty w) (m; z)) _ _) @ _).
      1: reflexivity.
      refine (ap elv (ic_wg.2 m k g0 F (cat_comp g0 F) idpath idpath (xen m k g0 F) idpath) @ _).
      refine (elv_pfam ic_wg (assoc g0 f1 (cube_wk n) @ ap (fun z => cat_comp z (cube_wk n)) q)
                idpath idpath @ _).
      exact (elv_transport (fun z => cpsh_ob (glue_ty w) (k; z)) _ _)^.
    Qed.

    (** [icom^{r→r'} (β ↦ u) v]. *)
    Definition icom : Cap (glue_ty w) x r'.
    Proof.
      exists (fun m f1 p => icom_val f1 p).
      intros m k g0 f1 f1' p p' e0 q. exact (icom_mor g0 f1 f1' p p' e0 q).
    Defined. (* data: the composite is computed with *)

    Example icom_value {m : cart_cube} (f1 : hom m (cube (S n)))
      (p : ds_holds (cap_sieve n r') f1)
      : elv (icom.1 m f1 p) = elv (ic_wg.1 m (cat_comp f1 (cube_wk n)) idpath)
      := elv_transport (fun z => cpsh_ob (glue_ty w) (m; z)) _ _.

    (** * 3. Tube and cap *)

    Lemma icom_tube : PAgree (A := glue_ty w) u icom.
    Proof.
      intros m f1 h p. apply elv_inj.
      pose (F := cat_comp f1 (cube_wk n)).
      pose (hg := snd (ds_holds_or β (ds_eq r r') F) (inl h) : ds_holds ψ F).
      refine (_ @ (elv_transport (fun z => cpsh_ob (glue_ty w) (m; z)) _ _)^).
      refine (_ @ ap elv (ic_wg_g m F hg idpath)).
      refine (_ @ ap elv (pagree_join_l (A := glue_ty w) (ic_u w r' β u) (ic_v w r r' v)
                            (fun m0 f0 h0 h0' => a m0 _ _ _) m F h hg)).
      exact (elv_pfam (C := glue_ty w) u (cap_face_factor r' f1 p)^ _ _).
    Qed.

    Lemma icom_cap : PAgree (A := glue_ty w) v icom.
    Proof.
      intros m f1 hr p. apply elv_inj.
      pose (F := cat_comp f1 (cube_wk n)).
      pose (er := dim_subst_comp r f1 (cube_wk n) @ (fst (ds_holds_eq _ _ f1) hr)^
                  @ fst (ds_holds_eq _ _ f1) p @ (dim_subst_comp r' f1 (cube_wk n))^
                  : dim_subst r F = dim_subst r' F).
      pose (he := snd (ds_holds_eq r r' F) er).
      pose (hg := snd (ds_holds_or β (ds_eq r r') F) (inr he) : ds_holds ψ F).
      refine (_ @ (elv_transport (fun z => cpsh_ob (glue_ty w) (m; z)) _ _)^).
      refine (_ @ ap elv (ic_wg_g m F hg idpath)).
      refine (_ @ ap elv (pagree_join_r (A := glue_ty w) (ic_u w r' β u) (ic_v w r r' v)
                            (fun m0 f0 h0 h0' => a m0 _ _ _) m F he hg)).
      exact (elv_pfam (C := glue_ty w) v (cap_face_factor r' f1 p)^ _ _).
    Qed.

  End Problem.

End GlueIcom.

Arguments ic_wg {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn r r' β u v a.
Arguments ic_wg_g {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn r r' β u v a _ _ _ _.
Arguments icom_val {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn r r' β u v a {m} f1 p.
Arguments icom_mor {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn r r' β u v a {m k} g0 f1 f1' p p' e0 q.
Arguments icom {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn r r' β u v a.
Arguments icom_tube {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn r r' β u v a _ _ _ _.
Arguments icom_cap {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn r r' β u v a _ _ _ _.
