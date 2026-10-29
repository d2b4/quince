(** A Kan structure on a Glue type. The incoherent composite [icom] of
    [GlueIcom] is uniform: restricted along [h], the problem's end
    [x ∘ lift h ∘ ⟨r'h/z⟩] is the restriction along [h] of the end
    [x ∘ ⟨r'/z⟩], the composite in [A] read there is the restricted one
    ([kan_comp_uniform]), the join of tube and cap is the restricted
    join, and weak glueing with the extension of [GlueEquivFam] is
    uniform at such a line ([GlueWeakAt]). With [icom_tube] and
    [icom_cap] this gives [KanStr (glue_ty w)] from a Kan structure on
    [A] and an equivalence structure on [w].

    Original, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), section 2.11, page 449 ("For the total composition
    structure, we choose icom_G", before the aligning step).
    Uniformity, implicit there in the internal language, is proved here.

    Contents:
    1. The restricted problem's inputs
    2. Uniformity of icom
    3. The Kan structure

    Layer: TypeTheory.
    Dependencies: GlueIcom, GlueIcomProblem, GlueWeakAt, GlueEquivStr,
    GlueUnglueNat, PresheafGlueAction, PresheafPartialMap,
    PresheafCofType, KanPathRead, KanCapRead, KanPiApp, KanFill,
    KanStructure, KanFamily, CubeCofibration, CubeSieve, CartesianCube,
    PresheafPiData, PresheafCwF, PresheafTypes, CwF; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements, Yoneda;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve CubeCofibration KanFamily KanStructure KanFill KanPiApp
  KanCapRead KanPathRead PresheafCofType PresheafPartialMap PresheafGlueAction GlueUnglueNat
  GlueEquivStr GlueWeakAt GlueIcomProblem GlueIcom.

Section GlueKan.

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

  Section Problem.

    (* One [Context] command (pitfalls, "Universes"). *)
    Context {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
      (w : PshPartialMap φ T A) (K : KanStr A)
      (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
      {j n : nat} (h : hom (cube j) (cube n))
      {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
      (r r' : dim_term n) (β : DSieve (cube n)) (u : Tube (glue_ty w) x β)
      (v : Cap (glue_ty w) x r) (a : PAgree (A := glue_ty w) u v).

    Local Notation xh := (genel_restrict (cube_lift h) x).
    Local Notation xhn := (isnaturalel_restrict (cube_lift h) xn).
    Local Notation uh := (tube_restrict (A := glue_ty w) h u).
    Local Notation vh := (cap_restrict (A := glue_ty w) h v).
    Local Notation ah := (pagree_tube_cap (A := glue_ty w) h a).

    (** * 1. The restricted problem's inputs *)

    (** The restricted end [x ∘ lift h ∘ ⟨r'h/z⟩] is [x ∘ ⟨r'/z⟩] after [h]. *)
    Lemma end_lift_path {m : cart_cube} (f : hom m (cube j))
      : cat_comp (cat_comp f (dim_inst j (dim_subst r' h))) (cube_lift h)
        = cat_comp (cat_comp f h) (dim_inst n r').
    Proof. exact ((assoc _ _ _)^ @ ap (cat_comp f) (dim_inst_lift_subst h r') @ assoc _ _ _). Qed.

    (** [β ∨ (r = r')] restricted along [h] is the restricted problem's. *)
    Lemma ic_psi_pull
      : ds_pull (ds_or β (ds_eq r r')) h = ds_or (ds_pull β h) (ds_eq (dim_subst r h) (dim_subst r' h)).
    Proof.
      apply path_dsieve. intros d f.
      exact (ap (orb (ds_mem β (cat_comp f h)))
               (ap011 dim_eqb (dim_subst_comp r f h) (dim_subst_comp r' f h))).
    Qed.

    (** The composite in [A] read at the restricted end. *)
    Lemma ic_b_uniform (m : cart_cube) (f : hom m (cube j)) p p'
      : elv ((ic_b w K xhn (dim_subst r h) (dim_subst r' h) (ds_pull β h) uh vh ah).1 m f p')
        = elv ((ic_b w K xn r r' β u v a).1 m (cat_comp f h) p).
    Proof.
      pose (U1 := kan_comp_uniform K h x xn r r' β (pfam_map (ungl w) u) (pfam_map (ungl w) v)
                    (ic_agree w r β u v a)).
      refine (_ @ ap elv (pfam_ap_value (A := A) U1 m (cat_comp f (dim_inst j (dim_subst r' h)))
                            (cap_read_holds _ f)) @ _).
      2: exact (elv_pfam (ic_comp w K xn r r' β u v a : PFam A x (cap_sieve n r'))
                  (end_lift_path f) _ _).
      refine (kan_comp_elv K xhn xhn (fun _ _ => idpath) idpath idpath idpath _ _ _ _ _ _ _ _ m
                _ _ _).
      - intros m0 f0 q q'.
        exact (elv_pfam (pfam_map (ungl w) (u : PFam (glue_ty w) x (ds_pull β (cube_wk n))))
                 idpath _ _).
      - intros m0 f0 q q'.
        exact (elv_pfam (pfam_map (ungl w) (v : PFam (glue_ty w) x (cap_sieve n r))) idpath _ _).
    Qed.

    (** The join of tube and cap at the restricted end. *)
    Lemma ic_g_uniform (m : cart_cube) (f : hom m (cube j)) p p'
      : elv ((ic_g w (dim_subst r h) (dim_subst r' h) (ds_pull β h) uh vh ah).1 m f p')
        = elv ((ic_g w r r' β u v a).1 m (cat_comp f h) p).
    Proof.
      unfold ic_g.
      refine (pfam_join_elv (A := glue_ty w) _ _ _ _ _ _ f (cat_comp f h) _ _ _ _ p' p).
      - exact (fun q => q).
      - intro q. apply (snd (ds_holds_eq _ _ _)).
        exact (dim_subst_comp r f h @ fst (ds_holds_eq _ _ _) q @ (dim_subst_comp r' f h)^).
      - intros q q'.
        exact (elv_pfam (C := glue_ty w) u (end_lift_path f) _ _).
      - intros q q'.
        exact (elv_pfam (C := glue_ty w) v (end_lift_path f) _ _).
    Qed.

    (** * 2. Uniformity of icom *)

    Lemma icom_uniform
      : icom w K E xhn (dim_subst r h) (dim_subst r' h) (ds_pull β h) uh vh ah
        = cap_restrict (A := glue_ty w) h (icom w K E xn r r' β u v a).
    Proof.
      apply path_pfam. intros m f1 p. apply elv_inj.
      refine (elv_transport (fun z => cpsh_ob (glue_ty w) (m; z)) _ _ @ _
              @ (elv_transport (fun z => cpsh_ob (glue_ty w) (m; z)) _ _)^).
      (* Elaborating the inputs explicitly takes 23 s; unification finds them at once. *)
      refine (weak_glue_ge_uniform w K E h _ _ _ _ _ _ (fun m0 f0 => ap (x m0) (end_lift_path f0)^)
                _ ic_psi_pull _ _ ic_b_uniform ic_g_uniform m _ idpath idpath @ _).
      exact (elv_pfam (ic_wg w K E xn r r' β u v a)
               ((assoc _ _ _)^ @ ap (cat_comp f1) (cube_lift_wk h)^ @ assoc _ _ _) idpath idpath).
    Qed.

  End Problem.

  (** * 3. The Kan structure *)

  Definition glue_kan {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    : KanStr (glue_ty w).
  Proof.
    snapply Build_KanStr.
    - intros n x xn r r' β u v a. exact (icom w K E xn r r' β u v a).
    - intros n x xn r r' β u v a. exact (icom_tube w K E xn r r' β u v a).
    - intros n x xn r r' β u v a. exact (icom_cap w K E xn r r' β u v a).
    - intros j n h x xn r r' β u v a. exact (icom_uniform w K E h xn r r' β u v a).
  Defined. (* data: the composite is computed with *)

  Example glue_kan_comp {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x) (r r' : dim_term n)
    (β : DSieve (cube n)) (u : Tube (glue_ty w) x β) (v : Cap (glue_ty w) x r)
    (a : PAgree (A := glue_ty w) u v)
    : kan_comp (glue_kan w K E) x xn r r' β u v a = icom w K E xn r r' β u v a
    := idpath.

End GlueKan.

Arguments end_lift_path {_ j n} h r' {m} f.
Arguments ic_psi_pull {_ j n} h r r' β.
Arguments icom_uniform {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w K E {j n} h {x} xn r r' β u v a.
Arguments glue_kan {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E.
