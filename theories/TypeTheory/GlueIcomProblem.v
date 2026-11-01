(** The problem that the incoherent composite of a Glue type solves by
    weak glueing. A composition problem in Glue over a line [x], from
    [r] to [r'] with tube [u] on [β] and cap [v], is ungleued to one in
    [A] and composed there; the composite, the tube and the cap are read
    over [x ∘ ⟨r'/z⟩], the end of the line. There [u] and [v] join to a
    family [ic_g] of Glue elements on [β ∨ (r = r')] whose [unglue] is
    the composite [ic_b].

    Original, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), section 2.11, pages 448-449 ([b' := bfill⟨s'/w⟩] for
    [bfill := fill^{z:s→w}_B (β ↦ z.unglue(u)) (unglue(v))], and the
    partial element [[β ↦ u⟨s'/z⟩, s = s' ↦ v]] of [G⟨s'/z⟩], with
    [β ⊢ b' ≡ unglue(u⟨s'/z⟩)] and [s = s' ⊢ b' ≡ unglue(v)]).

    Contents:
    1. The face z = r' along the end
    2. The composite in A
    3. Tube and cap at the end

    Layer: TypeTheory.
    Dependencies: KanCapRead, KanCoe, KanJoin, KanStructure, KanFamily,
    GlueEquivStr, GlueUnglueNat, PresheafGlueAction, PresheafPartialMap,
    PresheafCofType, CubeCofibration, CubeSieve, CartesianCube,
    PresheafPiData, PresheafCwF, PresheafTypes, CwF; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements, Yoneda;
    Hierarchy Lattice; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Lattice.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve CubeCofibration KanFamily KanStructure KanJoin KanCoe KanCapRead
  PresheafCofType PresheafPartialMap PresheafGlueAction GlueUnglueNat GlueEquivStr.

Section GlueIcomProblem.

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
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation ungl := (unglue_map (pshpic := pshpic) (El_pshpic := El_pshpic) (sigc := sigc)
    (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).

  (** * 1. The face z = r' along the end *)

  (** Where [r = r'], the end [⟨r'/z⟩] lies in the face [z = r]. *)
  Lemma eq_face_holds {n : nat} (r r' : dim_term n) {m : cart_cube} (f : hom m (cube n))
    (h : ds_holds (ds_eq r r') f)
    : ds_holds (cap_sieve n r) (cat_comp f (dim_inst n r')).
  Proof.
    apply (snd (ds_holds_eq _ _ _)).
    refine (dim_subst_comp _ f _ @ _ @ (dim_subst_comp _ f _)^).
    refine ((fst (ds_holds_eq _ _ _) h)^ @ _).
    apply (ap (fun s => dim_subst s f)). destruct r; reflexivity.
  Qed.

  (** Where [β] holds, it holds along the end. *)
  Lemma end_tube_holds {n : nat} (β : DSieve (cube n)) (r' : dim_term n) {m : cart_cube}
    (f : hom m (cube n)) (h : ds_holds β f)
    : ds_holds (ds_pull (ds_pull β (cube_wk n)) (dim_inst n r')) f.
  Proof. exact (transport (fun z => ds_holds β z) (cap_read_map r' f)^ h). Qed.

  Section Problem.

    (* One [Context] command (pitfalls, "Universes"). *)
    Context {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
      (w : PshPartialMap φ T A) (K : KanStr A)
      {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
      (r r' : dim_term n) (β : DSieve (cube n)) (u : Tube (glue_ty w) x β)
      (v : Cap (glue_ty w) x r) (a : PAgree (A := glue_ty w) u v).

    (** [x ∘ ⟨r'/z⟩], the end of the line. *)
    Local Notation xe := (genel_restrict (dim_inst n r') x).

    (** * 2. The composite in A *)

    Lemma ic_agree : PAgree (A := A) (pfam_map (ungl w) u) (pfam_map (ungl w) v).
    Proof. intros m f h h'. exact (ap ((ungl w).1 _) (a m f h h')). Qed.

    (** [com^{r→r'}_A (β ↦ unglue u) (unglue v)]. *)
    Definition ic_comp : Cap A x r'
      := kan_comp K x xn r r' β (pfam_map (ungl w) u) (pfam_map (ungl w) v) ic_agree.

    (** The composite read at the end, [b']. *)
    Definition ic_b : PFam A xe (ds_top (cube n))
      := pfam_mono (A := A) (S := ds_top (cube n))
           (fun m f _ => cap_read_holds r' f
              : ds_holds (ds_pull (cap_sieve n r') (dim_inst n r')) f)
           (pfam_restrict (A := A) (dim_inst n r') (pfam_mono (A := A) (fun _ _ p => p) ic_comp)).

    Example ic_b_value (m : cart_cube) (f : hom m (cube n)) (q : ds_holds (ds_top (cube n)) f)
      : ic_b.1 m f q = ic_comp.1 m (cat_comp f (dim_inst n r')) (cap_read_holds r' f)
      := idpath.

    (** * 3. Tube and cap at the end *)

    Definition ic_u : PFam (glue_ty w) xe β
      := pfam_mono (A := glue_ty w) (fun m f h => end_tube_holds β r' f h)
           (pfam_restrict (A := glue_ty w) (dim_inst n r') u).

    Definition ic_v : PFam (glue_ty w) xe (ds_eq r r')
      := pfam_mono (A := glue_ty w) (S' := ds_pull (cap_sieve n r) (dim_inst n r'))
           (fun m f h => eq_face_holds r r' f h)
           (pfam_restrict (A := glue_ty w) (dim_inst n r') v).

    Example ic_v_value (m : cart_cube) (f : hom m (cube n)) (h : ds_holds (ds_eq r r') f)
      : ic_v.1 m f h = v.1 m (cat_comp f (dim_inst n r')) (eq_face_holds r r' f h)
      := idpath.

    (** [[β ↦ u⟨r'/z⟩, r = r' ↦ v]]. *)
    Definition ic_g : PFam (glue_ty w) xe (ds_or β (ds_eq r r'))
      := pfam_join (A := glue_ty w) ic_u ic_v (fun m f h h' => a m _ _ _).

    (** Its [unglue] is the composite. *)
    Lemma ic_gb : PAgree (A := A) (pfam_map (ungl w) ic_g) ic_b.
    Proof.
      intros m f h h'.
      change ((ungl w).1 _ (pfam_join_value U El (glue_ty w) ic_u ic_v m f h) = ic_b.1 m f h').
      unfold pfam_join_value. destruct (orb_case _ _ h) as [p|p].
      - exact (kan_comp_tube K x xn r r' β _ _ ic_agree m _ _ _).
      - exact (kan_comp_cap K x xn r r' β _ _ ic_agree m _ _ _).
    Qed.

  End Problem.

End GlueIcomProblem.

Arguments eq_face_holds {_ n} r r' {m} f h.
Arguments end_tube_holds {_ n} β r' {m} f h.
Arguments ic_agree {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w {n x} r β u v a _ _ _ _.
Arguments ic_comp {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K {n x} xn r r' β u v a.
Arguments ic_b {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K {n x} xn r r' β u v a.
Arguments ic_u {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w {n x} r' β u.
Arguments ic_v {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w {n x} r r' v.
Arguments ic_g {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w {n x} r r' β u v a.
Arguments ic_gb {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K {n x} xn r r' β u v a _ _ _ _.
