(** The outputs of the equivalence structure of a Glue type over the
    sieve where [φ] holds, gathered: at each map [f] of the sieve, the
    extension's value at the identity is a Glue element [ge_t] at
    [x f], and at each map [f1] of the constant line [x ∘ wk] the path
    at [f1 ∘ wk], read at [f1]'s last name, is a value [ge_tube] of [A].
    They are natural: the outputs at [g0 f] are those at [f] along
    [g0], and the name of [g0 f1] is that of [f1] along [g0].

    Original, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), section 2.11, page 449 ([c], an element of
    [HFiber(f⟨s'/z⟩, b')] under [α⟨s'/z⟩]: its first component an
    element of [G⟨s'/z⟩], its second a path in [B⟨s'/z⟩]); Cohen,
    Coquand, Huber and Mörtberg, "Cubical type theory", TYPES 2015
    (LIPIcs 69, 2018), arXiv 1611.02108v1, section 8.2, Definition 16,
    pages 20-21.

    Contents:
    1. The family of Glue elements
    2. The tube

    Layer: TypeTheory.
    Dependencies: GlueEquivSieve, GlueEquivLift, GlueEquivStr,
    GlueFamPartial, GlueUnglueNat, PresheafGlueAction, PresheafGlueFibre,
    PresheafPartialMap, PresheafCofType, KanPathRead, KanPiApp,
    KanStructure, KanFamily, CubeCofibration, CubeSieve, CartesianCube,
    PresheafPiData, PresheafCwF, PresheafTypes, CwF; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements,
    RelativeKleisli, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve CubeCofibration KanFamily KanStructure KanPiApp KanPathRead
  PresheafCofType PresheafPartialMap PresheafGlueFibre PresheafGlueAction GlueUnglueNat
  GlueFamPartial GlueEquivStr GlueEquivLift GlueEquivSieve.

Section GlueEquivFam.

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

  #[local] Instance ishprop_El_cofc_fam (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (** The point of a map [f1] of the line along its last name. *)
  Definition line_at_name {n : nat} {m : cart_cube} (f1 : hom m (cube (S n)))
    : hom m (cube (S (rkl_ob m)))
    := dim_inst (rkl_ob m) (dim_subst (dim_last n) f1).

  (** Its last name is [f1]'s. *)
  Example line_at_name_last {n : nat} {m : cart_cube} (f1 : hom m (cube (S n)))
    : dim_subst (dim_last (rkl_ob m)) (line_at_name f1) = dim_subst (dim_last n) f1
    := idpath.

  Lemma line_at_name_wk {n : nat} {m : cart_cube} (f1 : hom m (cube (S n)))
    : cat_comp (cat_comp (line_at_name f1) (cube_wk (rkl_ob m))) (cat_comp f1 (cube_wk n))
      = cat_comp f1 (cube_wk n).
  Proof. exact (ap (fun z => cat_comp z _) (dim_inst_wk _ _) @ id_left _). Qed.

  Lemma line_at_name_mor {n : nat} {m k : cart_cube} (g0 : hom k m) (f1 : hom m (cube (S n)))
    (f1' : hom k (cube (S n))) (q : cat_comp g0 f1 = f1')
    : cat_comp (line_at_name f1') (cube_lift g0) = cat_comp g0 (line_at_name f1).
  Proof.
    refine (ap (fun r => cat_comp (dim_inst (rkl_ob k) r) (cube_lift g0))
              ((ap (dim_subst (dim_last n)) q)^ @ dim_subst_comp (dim_last n) g0 f1) @ _).
    exact (dim_inst_lift_subst g0 _).
  Qed.

  Section Problem.

    (* One [Context] command (pitfalls, "Universes"). *)
    Context {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
      (w : PshPartialMap φ T A)
      (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
      {n : nat} {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
      (b : PFam A x (ds_top (cube n))) (ψ : DSieve (cube n)) (g : PFam (glue_ty w) x ψ)
      (gb : PAgree (A := A) (pfam_map (ungl w) g) b).

    Local Notation ge_el := (ge_el w E xn b ψ g gb).
    Local Notation ge_path := (ge_path w E xn b ψ g gb).
    Local Notation ge_el_shift := (ge_el_shift w E xn b ψ g gb).
    Local Notation ge_path_shift := (ge_path_shift w E xn b ψ g gb).

    (** * 1. The family of Glue elements *)

    (** At [f], the output at the identity, as a Glue element. *)
    Definition ge_t_val {m : cart_cube} (f : hom m (cube n))
      (p : ds_holds (cof_sieve φ xn) f) : El (cpsh_ob (glue_ty w) (m; x m f))
      := (glue_fibre_true w (m; x m f) p)^-1
           (transport (fun r => El (cpsh_ob T (m; r))) (lift_id_path φ xn f p)
              ((ge_el f p).1 m (cat_id m) idpath)).

    (** Read in [T], it is the output at the identity. *)
    Example ge_t_val_true {m : cart_cube} (f : hom m (cube n))
      (p : ds_holds (cof_sieve φ xn) f)
      : glue_fibre_true w (m; x m f) p (ge_t_val f p)
        = transport (fun r => El (cpsh_ob T (m; r))) (lift_id_path φ xn f p)
            ((ge_el f p).1 m (cat_id m) idpath)
      := eisretr _ _.

    (** An element of [T] read back as a Glue element has the same value. *)
    Lemma elv_glue_fibre_inv (a : elements Γ) (q : cof_at φ a = true)
      (v : El (cpsh_ob T (a.1; (a.2; (El_cofc _)^-1 q))))
      : elv ((glue_fibre_true w a q)^-1 v) = elv v.
    Proof.
      refine (_ @ ap (elv (U := U) (El := El) (u := cpsh_ob T _))
                    (eisretr (glue_fibre_true w a q) v)).
      exact (elv_transport_El (glue_code_at_true U El cofc El_cofc pshpic El_pshpic sigc idc w a
                                 _ idpath q) _)^.
    Qed.

    Lemma elv_ge_t_val {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      : elv (ge_t_val f p) = elv ((ge_el f p).1 m (cat_id m) idpath).
    Proof.
      exact (elv_glue_fibre_inv _ p _ @ elv_transport (fun r => cpsh_ob T (m; r)) _ _).
    Qed.

    Lemma ge_t_mor {m k : cart_cube} (g0 : hom k m) (f : hom m (cube n))
      (f' : hom k (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      (p' : ds_holds (cof_sieve φ xn) f') (e0 : fmor Γ g0 (x m f) = x k f')
      (q : cat_comp g0 f = f')
      : cpsh_mor (glue_ty w) (a := (m; x m f)) (b := (k; x k f')) (g0; e0) (ge_t_val f p)
        = ge_t_val f' p'.
    Proof.
      apply elv_inj.
      refine (glue_mor_at_true w ((g0; e0) : hom (A := elements Γ) (m; x m f) (k; x k f')) _
                idpath _ idpath p p' (ge_t_val f p) @ _).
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
      refine (ap elv ((ge_el f p).2 m k g0 (cat_id m) g0 idpath idpath e1 (id_right g0)) @ _).
      refine (elv_pfam (ge_el f p) (id_left g0)^ _ _ @ _).
      refine ((ge_el_shift g0 f p f' p' q k (cat_id k))^ @ _).
      exact (elv_ge_t_val f' p')^.
    Qed.

    Definition ge_t : PFam (glue_ty w) x (cof_sieve φ xn).
    Proof.
      exists (fun m f p => ge_t_val f p).
      intros m k g0 f f' p p' e0 q. exact (ge_t_mor g0 f f' p p' e0 q).
    Defined. (* data: the Glue elements are computed with *)

    Example ge_t_value {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      : ge_t.1 m f p = ge_t_val f p
      := idpath.

    (** * 2. The tube *)

    (** At [f1], the path at [f1 ∘ wk] read at the name of [f1]. *)
    Definition ge_tube_val {m : cart_cube} (f1 : hom m (cube (S n)))
      (p : ds_holds (ds_pull (cof_sieve φ xn) (cube_wk n)) f1)
      : El (cpsh_ob A (m; x m (cat_comp f1 (cube_wk n))))
      := transport (fun r => El (cpsh_ob A (m; r))) (ap (x m) (line_at_name_wk f1))
           ((ge_path (cat_comp f1 (cube_wk n)) p).1 m (line_at_name f1) idpath).

    Example ge_tube_val_value {m : cart_cube} (f1 : hom m (cube (S n)))
      (p : ds_holds (ds_pull (cof_sieve φ xn) (cube_wk n)) f1)
      : elv (ge_tube_val f1 p)
        = elv ((ge_path (cat_comp f1 (cube_wk n)) p).1 m (line_at_name f1) idpath)
      := elv_transport (fun r => cpsh_ob A (m; r)) _ _.

    Lemma ge_tube_mor {m k : cart_cube} (g0 : hom k m) (f1 : hom m (cube (S n)))
      (f1' : hom k (cube (S n))) (p : ds_holds (ds_pull (cof_sieve φ xn) (cube_wk n)) f1)
      (p' : ds_holds (ds_pull (cof_sieve φ xn) (cube_wk n)) f1')
      (e0 : fmor Γ g0 (x m (cat_comp f1 (cube_wk n))) = x k (cat_comp f1' (cube_wk n)))
      (q : cat_comp g0 f1 = f1')
      : cpsh_mor A (a := (m; x m (cat_comp f1 (cube_wk n))))
          (b := (k; x k (cat_comp f1' (cube_wk n)))) (g0; e0) (ge_tube_val f1 p)
        = ge_tube_val f1' p'.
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
      refine (ap elv ((ge_path F p).2 m k g0 (line_at_name f1) _ idpath idpath eR idpath) @ _).
      refine (elv_pfam (C := psh_ty_mor U El cart_cube (incl Γ φ) A) (ge_path F p)
                (line_at_name_mor g0 f1 f1' q)^ _ _ @ _).
      refine ((ge_path_shift g0 F p _ p' (assoc g0 f1 (cube_wk n) @ ap (fun z => cat_comp z _) q)
                 k (line_at_name f1'))^ @ _).
      exact (elv_transport (fun r => cpsh_ob A (k; r)) _ _)^.
    Qed.

    Definition ge_tube : Tube A (wk x) (cof_sieve φ xn).
    Proof.
      exists (fun m f1 p => ge_tube_val f1 p).
      intros m k g0 f1 f1' p p' e0 q. exact (ge_tube_mor g0 f1 f1' p p' e0 q).
    Defined. (* data: the paths are computed with *)

    Example ge_tube_value {m : cart_cube} (f1 : hom m (cube (S n)))
      (p : ds_holds (ds_pull (cof_sieve φ xn) (cube_wk n)) f1)
      : ge_tube.1 m f1 p = ge_tube_val f1 p
      := idpath.

  End Problem.

End GlueEquivFam.

Arguments line_at_name {_ n m} f1.
Arguments line_at_name_wk {_ n m} f1.
Arguments line_at_name_mor {_ n m k} g0 f1 f1' q.
Arguments ge_t_val {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g gb {m} f p.
Arguments elv_ge_t_val {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g gb {m} f p.
Arguments ge_t_mor {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g gb {m k} g0 f f' p p' e0 q.
Arguments ge_t {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g gb.
Arguments ge_tube_val {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g gb {m} f1 p.
Arguments ge_tube_mor {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g gb {m k} g0 f1 f1' p p' e0 q.
Arguments ge_tube {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g gb.
