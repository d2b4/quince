(** The composite in [A] for the equivalence structure of [unglue]. At a
    natural generalised element [x] of [[n]], take an element [b] of
    [A], a family [g] of Glue elements on [ψ] and a fibre path [ω] on
    [ψ] from [unglue g] to [b]. With [UnglueEquivFam]'s [t] and [β]
    where [φ] holds, the problem [[φ ↦ β, ψ ↦ ω]] with cap [b] at
    [z = 1], over the degenerate line [x ∘ wk], is filled by [KanFill]
    to a total path [α̃]; its end at [z = 0], read over [x], is [ã],
    equal to [unglue t] where [φ] holds and to [unglue g] on [ψ]. [α̃]
    is [ω] on [ψ] and ends at [b] and at [ã]. [GlueWeakBase] is the
    composite for a path constant on [ψ]; this one reads the fill's end
    in place of the composite, so [α̃] ends at [ã] by definition.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical
    type theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1,
    section 7.2, proof of Theorem 9, page 16 ("We then define
    ã = comp^i A [φ ↦ β i, ψ ↦ α i] u ... and α̃ = Comp^i A
    [φ ↦ β i, ψ ↦ α i] u"): [uf_base] is [ã] and [uf_path] is [α̃],
    with the line running from [b] at [z = 1] to [ã] at [z = 0].

    Contents:
    1. The composition problem in A
    2. The fill and its end
    3. The fill's faces

    Layer: TypeTheory.
    Dependencies: UnglueEquivLaws, UnglueEquivFam, GlueWeakBase,
    KanCapRead, KanCoe, KanFill, KanJoin, GlueEquivStr, GlueUnglueNat,
    PresheafGlueAction, PresheafPartialMap, PresheafCofType, KanPiApp,
    KanStructure, KanFamily, CubeCofibration, CubeSieve, CartesianCube,
    PresheafPiData, PresheafCwF, PresheafTypes, CwF; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements, Yoneda;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve CubeCofibration KanFamily KanStructure KanFill KanPiApp KanJoin
  KanCoe PresheafCofType PresheafPartialMap PresheafGlueAction GlueUnglueNat GlueEquivStr
  KanCapRead GlueWeakBase UnglueEquivFam UnglueEquivLaws.

Section UnglueEquivFill.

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

  Section Problem.

    (* One [Context] command (pitfalls, "Universes"). *)
    Context {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
      (w : PshPartialMap φ T A) (K : KanStr A)
      (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
      {n : nat} {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
      (b : PFam A x (ds_top (cube n))) (ψ : DSieve (cube n)) (g : PFam (glue_ty w) x ψ)
      (ω : Tube A (wk x) ψ) (e : IsFibrePath (ungl w) b g ω).

    Local Notation t := (ue_t w E xn b ψ g ω e).
    Local Notation β := (ue_tube w E xn b ψ g ω e).
    Local Notation βω := (ue_tube_ω w E xn b ψ g ω e).
    Local Notation fib := (ue_fibre_path w E xn b ψ g ω e).
    Local Notation χ := (ds_or (cof_sieve φ xn) ψ).

    (** * 1. The composition problem in A *)

    (** The tube: [β] where [φ] holds, [ω] on [ψ]. *)
    Definition uf_tube : Tube A (wk x) χ
      := pfam_mono (A := A) (fun m f h => h)
           (pfam_join (A := A) (β : PFam A (wk x) (ds_pull (cof_sieve φ xn) (cube_wk n)))
              (ω : PFam A (wk x) (ds_pull ψ (cube_wk n))) (pagree_sym (A := A) βω)).

    Example uf_tube_left (m : cart_cube) (f : hom m (cube (S n)))
      (p : ds_holds (ds_pull (cof_sieve φ xn) (cube_wk n)) f)
      : uf_tube.1 m f (snd (ds_holds_or _ (ds_pull ψ (cube_wk n)) f) (inl p)) = β.1 m f p.
    Proof.
      exact (pagree_join_l (A := A) (β : PFam A (wk x) (ds_pull (cof_sieve φ xn) (cube_wk n)))
               _ (pagree_sym (A := A) βω) m f p _)^.
    Qed.

    (** Both sides end at [b] at [z = 1]. *)
    Lemma uf_agree : PAgree (A := A) uf_tube (wg_cap b).
    Proof.
      intros m f h h'.
      refine (pagree_join (A := A)
                (β : PFam A (wk x) (ds_pull (cof_sieve φ xn) (cube_wk n)))
                (ω : PFam A (wk x) (ds_pull ψ (cube_wk n))) (pagree_sym (A := A) βω)
                (u := wg_cap b) _ _ m f h h').
      - intros m0 f0 p q. exact (snd fib m0 f0 p q).
      - intros m0 f0 p q. exact (snd e m0 f0 p q).
    Qed.

    (** * 2. The fill and its end *)

    (** [fill^{1→z}_A [φ ↦ β, ψ ↦ ω] (b)]. *)
    Definition uf_fill : PFam A (wk x) (ds_top (cube (S n)))
      := kan_fill K (wk x) (isnaturalel_restrict _ xn) (inr true) χ uf_tube (wg_cap b) uf_agree.

    (** [α̃], the fill as a total path. *)
    Definition uf_path : Tube A (wk x) (ds_top (cube n))
      := pfam_mono (A := A) (S' := ds_top (cube (S n))) (fun _ _ _ => idpath) uf_fill.

    Example uf_path_value (m : cart_cube) (f : hom m (cube (S n)))
      (h : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) f)
      : uf_path.1 m f h = uf_fill.1 m f idpath
      := idpath.

    (** [ã], the fill at [z = 0], read over [x]. *)
    Definition uf_base : PFam A x (ds_top (cube n))
      := cap_read (A := A) x (inr false)
           (pfam_mono (A := A) (S' := ds_top (cube (S n))) (fun _ _ _ => idpath) uf_fill).

    Example uf_base_value (m : cart_cube) (f : hom m (cube n))
      (u : ds_holds (ds_top (cube n)) f)
      : uf_base.1 m f u
        = transport (fun r => El (cpsh_ob A (m; r))) (ap (x m) (cap_read_map (inr false) f))
            (uf_fill.1 m (cat_comp f (dim_inst n (inr false))) idpath)
      := idpath.

    (** [α̃] at [z = 0] is [ã]. *)
    Lemma uf_path_base (m : cart_cube) (f : hom m (cube (S n)))
      (h : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) f)
      (p : ds_holds (cap_sieve n (inr false)) f)
      : uf_path.1 m f h = uf_base.1 m (cat_comp f (cube_wk n)) idpath.
    Proof.
      apply elv_inj.
      refine (_ @ (elv_transport (fun r => cpsh_ob A (m; r)) _ _)^).
      exact (elv_pfam (C := A) uf_fill (cap_face_factor (inr false) f p)^ _ _).
    Qed.

    (** [α̃] at [z = 1] is [b]. *)
    Lemma uf_path_end : TubeEnd uf_path (tube_const (pfam_sub (ds_top (cube n)) b)) (inr true).
    Proof.
      intros m f h p.
      exact (kan_fill_cap K _ _ _ _ uf_tube (wg_cap b) uf_agree m f p idpath)^.
    Qed.

    (** * 3. The fill's faces *)

    (** Where [φ] holds, [α̃] is [β]. *)
    Lemma uf_path_β : PAgree (A := A) β uf_path.
    Proof.
      intros m f h u.
      pose (hor := snd (ds_holds_or _ (ds_pull ψ (cube_wk n)) f) (inl h)
                   : ds_holds (ds_pull χ (cube_wk n)) f).
      refine (pagree_join_l (A := A)
                (β : PFam A (wk x) (ds_pull (cof_sieve φ xn) (cube_wk n)))
                _ (pagree_sym (A := A) βω) m f h hor @ _).
      exact (kan_fill_tube K _ _ _ _ uf_tube (wg_cap b) uf_agree m f hor idpath).
    Qed.

    (** On [ψ], [α̃] is [ω]. *)
    Lemma uf_path_ω : PAgree (A := A) ω uf_path.
    Proof.
      intros m f h u.
      pose (hor := snd (ds_holds_or (ds_pull (cof_sieve φ xn) (cube_wk n))
                          (ds_pull ψ (cube_wk n)) f) (inr h)
                   : ds_holds (ds_pull χ (cube_wk n)) f).
      refine (pagree_join_r (A := A)
                (β : PFam A (wk x) (ds_pull (cof_sieve φ xn) (cube_wk n)))
                _ (pagree_sym (A := A) βω) m f h hor @ _).
      exact (kan_fill_tube K _ _ _ _ uf_tube (wg_cap b) uf_agree m f hor idpath).
    Qed.

    (** Where [φ] holds, [ã] is [unglue t]. *)
    Lemma uf_base_t : PAgree (A := A) (pfam_map (ungl w) t) uf_base.
    Proof.
      apply cap_read_agree. intros m f h h'.
      exact ((fst fib m f h h')^ @ uf_path_β m f h idpath).
    Qed.

    (** On [ψ], [ã] is [unglue g]. *)
    Lemma uf_base_g : PAgree (A := A) (pfam_map (ungl w) g) uf_base.
    Proof.
      apply cap_read_agree. intros m f h h'.
      exact ((fst e m f h h')^ @ uf_path_ω m f h idpath).
    Qed.

  End Problem.

End UnglueEquivFill.

Arguments uf_tube {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g ω e.
Arguments uf_agree {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g ω e _ _ _ _.
Arguments uf_fill {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn b ψ g ω e.
Arguments uf_path {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn b ψ g ω e.
Arguments uf_base {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn b ψ g ω e.
Arguments uf_path_base {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn b ψ g ω e m f h p.
Arguments uf_path_end {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn b ψ g ω e _ _ _ _.
Arguments uf_path_β {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn b ψ g ω e _ _ _ _.
Arguments uf_path_ω {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn b ψ g ω e _ _ _ _.
Arguments uf_base_t {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn b ψ g ω e _ _ _ _.
Arguments uf_base_g {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E {n x} xn b ψ g ω e _ _ _ _.
