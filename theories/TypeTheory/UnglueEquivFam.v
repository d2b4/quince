(** The outputs of the equivalence structure of a Glue type over the
    sieve where [φ] holds, gathered, for a fibre path [ω] of [unglue] on
    [ψ] that need not be constant: at each map [f] of the sieve, the
    extension [UnglueEquivSieve.ue_el]'s value at the identity is a Glue
    element [ue_t] at [x f], and at each map [f1] of the line [x ∘ wk]
    the path [ue_path] at [f1 ∘ wk], read at [f1]'s last name, is a
    value [ue_tube] of [A]. They are natural, by [ue_el_shift] and
    [ue_path_shift]. [GlueEquivFam] is the case where [ω] is constant;
    its [line_at_name] and [elv_glue_fibre_inv] are used here.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical
    type theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1,
    section 7.2, proof of Theorem 9, page 16 ("we get, using Lemma 7,
    Γ, φ ⊢ t : T [ψ ↦ b], Γ, φ ⊢ β : Path A u (f t) [ψ ↦ α]"): [ue_t]
    is [t] and [ue_tube] is [β], as families over [x].

    Contents:
    1. The family of Glue elements
    2. The tube

    Layer: TypeTheory.
    Dependencies: UnglueEquivSieve, GlueEquivFam, GlueEquivSieve,
    GlueEquivLift, GlueEquivStr, GlueFamPartial, GlueUnglueNat,
    PresheafGlueAction, PresheafGlueFibre, PresheafPartialMap,
    PresheafCofType, KanPiApp, KanStructure, KanFamily,
    CubeCofibration, CubeSieve, CartesianCube, PresheafPiData,
    PresheafCwF, PresheafTypes, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, RelativeKleisli, Yoneda;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve CubeCofibration KanFamily KanStructure KanPiApp
  PresheafCofType PresheafPartialMap PresheafGlueFibre PresheafGlueAction GlueUnglueNat
  GlueFamPartial GlueEquivStr GlueEquivLift GlueEquivSieve GlueEquivFam UnglueEquivSieve.

Section UnglueEquivFam.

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
  Local Notation glue_fibre_true := (glue_fibre_true U El cofc El_cofc pshpic El_pshpic sigc idc).
  Local Notation cof_lift := (cof_lift U El cofc El_cofc).
  Local Notation lift_id_path := (lift_id_path U El cofc El_cofc).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  #[local] Instance ishprop_El_cofc_ufam (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  Section Problem.

    (* One [Context] command (pitfalls, "Universes"). *)
    Context {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
      (w : PshPartialMap φ T A)
      (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
      {n : nat} {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
      (b : PFam A x (ds_top (cube n))) (ψ : DSieve (cube n)) (g : PFam (glue_ty w) x ψ)
      (ω : Tube A (wk x) ψ) (e : IsFibrePath (ungl w) b g ω).

    Local Notation ue_el := (ue_el w E xn b ψ g ω e).
    Local Notation ue_path := (ue_path w E xn b ψ g ω e).
    Local Notation ue_el_shift := (ue_el_shift w E xn b ψ g ω e).
    Local Notation ue_path_shift := (ue_path_shift w E xn b ψ g ω e).

    (** * 1. The family of Glue elements *)

    (** At [f], the output at the identity, as a Glue element. *)
    Definition ue_t_val {m : cart_cube} (f : hom m (cube n))
      (p : ds_holds (cof_sieve φ xn) f) : El (cpsh_ob (glue_ty w) (m; x m f))
      := (glue_fibre_true w (m; x m f) p)^-1
           (transport (fun r => El (cpsh_ob T (m; r))) (lift_id_path φ xn f p)
              ((ue_el f p).1 m (cat_id m) idpath)).

    (** Read in [T], it is the output at the identity. *)
    Example ue_t_val_true {m : cart_cube} (f : hom m (cube n))
      (p : ds_holds (cof_sieve φ xn) f)
      : glue_fibre_true w (m; x m f) p (ue_t_val f p)
        = transport (fun r => El (cpsh_ob T (m; r))) (lift_id_path φ xn f p)
            ((ue_el f p).1 m (cat_id m) idpath)
      := eisretr _ _.

    Lemma elv_ue_t_val {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      : elv (ue_t_val f p) = elv ((ue_el f p).1 m (cat_id m) idpath).
    Proof.
      exact (elv_glue_fibre_inv U El cofc El_cofc pshpic El_pshpic sigc idc w _ p _ @ elv_transport (fun r => cpsh_ob T (m; r)) _ _).
    Qed.

    Lemma ue_t_mor {m k : cart_cube} (g0 : hom k m) (f : hom m (cube n))
      (f' : hom k (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      (p' : ds_holds (cof_sieve φ xn) f') (e0 : fmor Γ g0 (x m f) = x k f')
      (q : cat_comp g0 f = f')
      : cpsh_mor (glue_ty w) (a := (m; x m f)) (b := (k; x k f')) (g0; e0) (ue_t_val f p)
        = ue_t_val f' p'.
    Proof.
      apply elv_inj.
      refine (glue_mor_at_true w ((g0; e0) : hom (A := elements Γ) (m; x m f) (k; x k f')) _
                idpath _ idpath p p' (ue_t_val f p) @ _).
      refine (ap (fun z => elv (U := U) (El := El) (cpsh_mor T _ z))
                (eisretr (glue_fibre_true w (m; x m f) p) _) @ _).
      assert (e1 : fmor (Restr Γ φ) g0 (cof_lift φ xn f p m (cat_id m)) = cof_lift φ xn f p k g0).
      { exact (isnaturalel_cof_lift U El cofc El_cofc φ xn f p m k g0 (cat_id m)
               @ ap (cof_lift φ xn f p k) (id_right g0)). }
      assert (Q : ((x k f'; (El_cofc _)^-1 p') : Restr Γ φ k) = cof_lift φ xn f p k g0).
      { exact (path_sigma' _ (ap (x k) q^) (path_ishprop _ _)). }
      (* the arrows' first components agree by [reflexivity], not [idpath] *)
      refine (elv_cpsh_mor T (lift_id_path φ xn f p)^ Q _ (g0; e1) _
                (elv_transport (fun r => cpsh_ob T (m; r)) _ _) @ _).
      1: reflexivity.
      refine (ap elv ((ue_el f p).2 m k g0 (cat_id m) g0 idpath idpath e1 (id_right g0)) @ _).
      refine (elv_pfam (ue_el f p) (id_left g0)^ _ _ @ _).
      refine ((ue_el_shift g0 f p f' p' q k (cat_id k))^ @ _).
      exact (elv_ue_t_val f' p')^.
    Qed.

    Definition ue_t : PFam (glue_ty w) x (cof_sieve φ xn).
    Proof.
      exists (fun m f p => ue_t_val f p).
      intros m k g0 f f' p p' e0 q. exact (ue_t_mor g0 f f' p p' e0 q).
    Defined. (* data: the Glue elements are computed with *)

    Example ue_t_value {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      : ue_t.1 m f p = ue_t_val f p
      := idpath.

    (** * 2. The tube *)

    (** At [f1], the path at [f1 ∘ wk] read at the name of [f1]. *)
    Definition ue_tube_val {m : cart_cube} (f1 : hom m (cube (S n)))
      (p : ds_holds (ds_pull (cof_sieve φ xn) (cube_wk n)) f1)
      : El (cpsh_ob A (m; x m (cat_comp f1 (cube_wk n))))
      := transport (fun r => El (cpsh_ob A (m; r))) (ap (x m) (line_at_name_wk f1))
           ((ue_path (cat_comp f1 (cube_wk n)) p).1 m (line_at_name f1) idpath).

    Example ue_tube_val_value {m : cart_cube} (f1 : hom m (cube (S n)))
      (p : ds_holds (ds_pull (cof_sieve φ xn) (cube_wk n)) f1)
      : elv (ue_tube_val f1 p)
        = elv ((ue_path (cat_comp f1 (cube_wk n)) p).1 m (line_at_name f1) idpath)
      := elv_transport (fun r => cpsh_ob A (m; r)) _ _.

    Lemma ue_tube_mor {m k : cart_cube} (g0 : hom k m) (f1 : hom m (cube (S n)))
      (f1' : hom k (cube (S n))) (p : ds_holds (ds_pull (cof_sieve φ xn) (cube_wk n)) f1)
      (p' : ds_holds (ds_pull (cof_sieve φ xn) (cube_wk n)) f1')
      (e0 : fmor Γ g0 (x m (cat_comp f1 (cube_wk n))) = x k (cat_comp f1' (cube_wk n)))
      (q : cat_comp g0 f1 = f1')
      : cpsh_mor A (a := (m; x m (cat_comp f1 (cube_wk n))))
          (b := (k; x k (cat_comp f1' (cube_wk n)))) (g0; e0) (ue_tube_val f1 p)
        = ue_tube_val f1' p'.
    Proof.
      apply elv_inj.
      pose (F := cat_comp f1 (cube_wk n)).
      pose (yn := isnaturalel_restrict (cube_wk _)
                    (isnaturalel_cof_lift U El cofc El_cofc φ xn F p)).
      pose (eR := yn m k g0 (line_at_name f1)).
      pose (Q := (ap (fun z => cat_comp z F) (assoc g0 (line_at_name f1) (cube_wk _))^
                  @ (assoc g0 _ F)^ @ ap (cat_comp g0) (line_at_name_wk f1)
                  @ assoc g0 f1 (cube_wk n) @ ap (fun z => cat_comp z (cube_wk n)) q)
                 : cat_comp (cat_comp (cat_comp g0 (line_at_name f1)) (cube_wk _)) F
                   = cat_comp f1' (cube_wk n)).
      refine ((elv_cpsh_mor_incl U El cofc El_cofc A (g0; eR) (ap (x m) (line_at_name_wk f1))
                 (ap (x k) Q) (g0; e0) _ (elv_transport (fun r => cpsh_ob A (m; r)) _ _)^)^ @ _).
      1: reflexivity.
      refine (ap elv ((ue_path F p).2 m k g0 (line_at_name f1) _ idpath idpath eR idpath) @ _).
      refine (elv_pfam (C := psh_ty_mor U El cart_cube (incl Γ φ) A) (ue_path F p)
                (line_at_name_mor g0 f1 f1' q)^ _ _ @ _).
      refine ((ue_path_shift g0 F p _ p' (assoc g0 f1 (cube_wk n) @ ap (fun z => cat_comp z _) q)
                 k (line_at_name f1'))^ @ _).
      exact (elv_transport (fun r => cpsh_ob A (k; r)) _ _)^.
    Qed.

    Definition ue_tube : Tube A (wk x) (cof_sieve φ xn).
    Proof.
      exists (fun m f1 p => ue_tube_val f1 p).
      intros m k g0 f1 f1' p p' e0 q. exact (ue_tube_mor g0 f1 f1' p p' e0 q).
    Defined. (* data: the paths are computed with *)

    Example ue_tube_value {m : cart_cube} (f1 : hom m (cube (S n)))
      (p : ds_holds (ds_pull (cof_sieve φ xn) (cube_wk n)) f1)
      : ue_tube.1 m f1 p = ue_tube_val f1 p
      := idpath.

  End Problem.

End UnglueEquivFam.

Arguments ue_t_val {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g ω e {m} f p.
Arguments elv_ue_t_val {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g ω e {m} f p.
Arguments ue_t_mor {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g ω e {m k} g0 f f' p p' e0 q.
Arguments ue_t {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g ω e.
Arguments ue_tube_val {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g ω e {m} f1 p.
Arguments ue_tube_mor {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g ω e {m k} g0 f1 f1' p p' e0 q.
Arguments ue_tube {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g ω e.
