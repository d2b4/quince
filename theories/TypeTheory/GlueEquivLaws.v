(** The laws of the equivalence structure of a Glue type applied over
    the sieve where [φ] holds. The family [ge_t] of Glue elements is
    [g] where both are defined; the tube [ge_tube] runs from [unglue ge_t]
    at [z = 0] to [b] at [z = 1], and is constant at [unglue g] on [ψ].
    So [ge_t] and [ge_tube] are the inputs [t] and [ω] of weak glueing. Both
    are uniform: inputs at [x h] whose values are those of inputs at
    [x] at the composed maps give outputs with the values of [x]'s at
    the composed maps.

    Original, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), section 2.11, page 449 ([c : HFiber(f⟨s'/z⟩, b')
    [β ↦ glue_to_fiber(u⟨s'/z⟩), s = s' ↦ glue_to_fiber(v)]], where
    [glue_to_fiber(g) := (g, λ_.unglue(g))], p. 448); Cohen, Coquand,
    Huber and Mörtberg, "Cubical type theory", TYPES 2015 (LIPIcs 69,
    2018), arXiv 1611.02108v1, section 8.2, Definition 16, pages 20-21.

    Contents:
    1. Agreement with g
    2. The fibre path
    3. Uniformity

    Layer: TypeTheory.
    Dependencies: GlueEquivFam, GlueEquivSieve, GlueEquivLift,
    GlueEquivCongr,
    GlueEquivStr, GlueInMor, GlueUnglueNat, PresheafGlueAction,
    PresheafGlueFibre, PresheafPartialMap, PresheafCofType, KanPiApp,
    KanStructure, KanFamily, CubeCofibration, CubeSieve, CartesianCube,
    PresheafPiData, PresheafCwF, PresheafTypes, CwF; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements,
    Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve CubeCofibration KanFamily KanStructure KanPiApp
  PresheafCofType PresheafPartialMap PresheafGlueFibre PresheafGlueAction GlueUnglueNat
  GlueInMor GlueEquivStr GlueEquivCongr GlueEquivLift GlueEquivSieve
  GlueEquivFam.

Section GlueEquivLaws.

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
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  #[local] Instance ishprop_El_cofc_laws (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  Section Problem.

    (* One [Context] command (pitfalls, "Universes"). *)
    Context {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
      (w : PshPartialMap φ T A)
      (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
      {n : nat} {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
      (b : PFam A x (ds_top (cube n))) (ψ : DSieve (cube n)) (g : PFam (glue_ty w) x ψ)
      (gb : PAgree (A := A) (pfam_map (ungl w) g) b).

    Local Notation yn f p := (isnaturalel_cof_lift U El cofc El_cofc φ xn f p).
    Local Notation ge_b f p := (ge_b U El cofc El_cofc xn b f p).
    Local Notation ge_a := (ge_a w xn ψ g).
    Local Notation ge_path0 := (ge_path0 w xn ψ g).
    Local Notation ge_fibre := (ge_fibre w xn b ψ g gb).
    Local Notation ge_el := (ge_el w E xn b ψ g gb).
    Local Notation ge_path := (ge_path w E xn b ψ g gb).
    Local Notation ge_t := (ge_t w E xn b ψ g gb).
    Local Notation ge_tube := (ge_tube w E xn b ψ g gb).

    (** * 1. Agreement with g *)

    Lemma ge_t_g : PAgree (A := glue_ty w) g ge_t.
    Proof.
      intros m f h p. apply elv_inj.
      pose (ha := transport (fun z => ds_holds ψ z) (id_left f)^ h
                  : ds_holds (ds_pull ψ f) (cat_id m)).
      refine (_ @ (elv_ge_t_val w E xn b ψ g gb f p)^).
      refine (elv_pfam g (id_left f)^ h ha @ (elv_transport_El _ _)^ @ _).
      exact (ap elv (eqv_el_agree E (cof_lift φ xn f p) (yn f p) (ds_pull ψ f) (ge_b f p)
                       (ge_a f p) (ge_path0 f p) (ge_fibre f p) m (cat_id m) ha idpath)).
    Qed.

    (** * 2. The fibre path *)

    Lemma ge_tube_g : PAgree (A := A) (tube_const (pfam_map (ungl w) g)) ge_tube.
    Proof.
      intros m f1 h p. apply elv_inj.
      pose (F := cat_comp f1 (cube_wk n)).
      pose (hω := transport (fun z => ds_holds ψ z) (line_at_name_wk f1)^ h
                  : ds_holds (ds_pull (ds_pull ψ F) (cube_wk _)) (line_at_name f1)).
      refine (_ @ (elv_transport (fun r => cpsh_ob A (m; r)) _ _)^).
      refine (elv_pfam (pfam_map (ungl w) g) (line_at_name_wk f1)^ h hω @ _).
      exact (ap elv (eqv_path_agree E (cof_lift φ xn F p) (yn F p) (ds_pull ψ F) (ge_b F p)
                       (ge_a F p) (ge_path0 F p) (ge_fibre F p) m (line_at_name f1) hω idpath)).
    Qed.

    Lemma ge_fibre_path : IsFibrePath (ungl w) b ge_t ge_tube.
    Proof.
      pose (fib := fun (m : cart_cube) (F : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) F)
                   => eqv_path_fibre E (cof_lift φ xn F p) (yn F p) (ds_pull ψ F) (ge_b F p)
                        (ge_a F p) (ge_path0 F p) (ge_fibre F p)).
      split.
      - intros m f1 p hz. apply elv_inj.
        pose (F := cat_comp f1 (cube_wk n)).
        refine (elv_transport (fun r => cpsh_ob A (m; r)) _ _ @ _).
        refine (ap elv (fst (fib m F p) m (line_at_name f1) idpath hz) @ _).
        refine (_ @ (unglue_at_true w _ _ idpath p _)^).
        refine (_ @ ap (fun z => elv (U := U) (El := El) (w.1 _ z))
                      (eisretr (glue_fibre_true w (m; x m F) p) _)^).
        refine (elv_cpshmap U El w (ap (fun r => ((m; r) : elements (Restr Γ φ)))
                                      (ap (cof_lift φ xn F p m) (dim_inst_wk _ _)
                                       @ lift_id_path U El cofc El_cofc φ xn F p))
                  _ @ _).
        + exact (elv_pfam (ge_el F p) (dim_inst_wk _ _) idpath idpath
                 @ (elv_transport (fun r => cpsh_ob T (m; r))
                      (lift_id_path U El cofc El_cofc φ xn F p)
                      ((ge_el F p).1 m (cat_id m) idpath))^).
        + reflexivity.
      - intros m f1 p hz. apply elv_inj.
        pose (F := cat_comp f1 (cube_wk n)).
        refine (elv_transport (fun r => cpsh_ob A (m; r)) _ _ @ _).
        refine (ap elv (snd (fib m F p) m (line_at_name f1) idpath hz) @ _).
        exact (elv_pfam b (line_at_name_wk f1) _ _).
    Qed.

  End Problem.

  (** * 3. Uniformity *)

  Section Uniform.

    Context {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
      (w : PshPartialMap φ T A)
      (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
      {j n : nat} (h : hom (cube j) (cube n)) {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
      (b : PFam A x (ds_top (cube n))) (ψ : DSieve (cube n)) (g : PFam (glue_ty w) x ψ)
      (gb : PAgree (A := A) (pfam_map (ungl w) g) b)
      (b' : PFam A (genel_restrict h x) (ds_top (cube j)))
      (g' : PFam (glue_ty w) (genel_restrict h x) (ds_pull ψ h))
      (gb' : PAgree (A := A) (pfam_map (ungl w) g') b')
      (hb : forall m f p p', b'.1 m f p' = b.1 m (cat_comp f h) p)
      (hg : forall m f p p', g'.1 m f p' = g.1 m (cat_comp f h) p).

    Local Notation xn' := (isnaturalel_restrict h xn).
    Local Notation yn xn f p := (isnaturalel_cof_lift U El cofc El_cofc φ xn f p).

    (** The inputs over the lifts of [x h] along [f] and of [x] along
        [f'] have the same values where [f'] is [f] then [h]. *)
    Lemma ge_inputs_elv {m : cart_cube} (f : hom m (cube j)) (f' : hom m (cube n))
      (Q : forall (l : cart_cube) (g0 : hom l m),
           cat_comp (cat_comp g0 f) h = cat_comp g0 f')
      (p' : ds_holds (cof_sieve φ xn') f) (p : ds_holds (cof_sieve φ xn) f')
      : (forall l g0, cof_lift φ xn' f p' l g0 = cof_lift φ xn f' p l g0)
        * (ds_pull (ds_pull ψ h) f = ds_pull ψ f')
        * (forall l g0 q q', elv ((ge_b U El cofc El_cofc xn' b' f p').1 l g0 q)
                             = elv ((ge_b U El cofc El_cofc xn b f' p).1 l g0 q'))
        * (forall l g0 q q', elv ((ge_a w xn' (ds_pull ψ h) g' f p').1 l g0 q)
                             = elv ((ge_a w xn ψ g f' p).1 l g0 q'))
        * (forall l f3 q q', elv ((ge_path0 w xn' (ds_pull ψ h) g' f p').1 l f3 q)
                             = elv ((ge_path0 w xn ψ g f' p).1 l f3 q')).
    Proof.
      refine (_, _, _, _, _).
      - intros l g0. exact (path_sigma' _ (ap (x l) (Q l g0)) (path_ishprop _ _)).
      - apply path_dsieve. intros l g0. exact (ap (ds_mem ψ) (Q l g0)).
      - intros l g0 q q'.
        exact (ap elv (hb l (cat_comp g0 f) idpath idpath) @ elv_pfam b (Q l g0) idpath idpath).
      - intros l g0 q q'.
        refine (elv_transport_El _ _ @ _ @ (elv_transport_El _ _)^).
        refine (ap elv (hg l (cat_comp g0 f) (transport (fun z => ds_holds ψ z) (Q l g0)^ q') q)
                @ _).
        exact (elv_pfam g (Q l g0) _ _).
      - intros l f3 q q'.
        pose (Q3 := Q l (cat_comp f3 (cube_wk _))).
        refine (ap (fun z => elv ((ungl w).1 _ z))
                  (hg l _ (transport (fun z => ds_holds ψ z) Q3^ q') q) @ _).
        exact (elv_pfam (pfam_map (ungl w) g) Q3 _ _).
    Qed.

    Lemma ge_t_uniform (m : cart_cube) (f : hom m (cube j))
      (p : ds_holds (cof_sieve φ xn) (cat_comp f h)) (p' : ds_holds (cof_sieve φ xn') f)
      : (ge_t w E xn' b' (ds_pull ψ h) g' gb').1 m f p'
        = (ge_t w E xn b ψ g gb).1 m (cat_comp f h) p.
    Proof.
      apply elv_inj.
      refine (elv_ge_t_val w E xn' b' (ds_pull ψ h) g' gb' f p' @ _
              @ (elv_ge_t_val w E xn b ψ g gb (cat_comp f h) p)^).
      destruct (ge_inputs_elv f (cat_comp f h) (fun l g0 => (assoc g0 f h)^) p' p)
        as [[[[PX PS] HB] HA] HΩ].
      exact (eqv_el_elv E (yn xn' f p') (yn xn (cat_comp f h) p) PX PS _ _ _
               (ge_fibre w xn' b' (ds_pull ψ h) g' gb' f p') _ _ _ (ge_fibre w xn b ψ g gb _ p)
               HB HA HΩ m (cat_id m) idpath idpath).
    Qed.

    Lemma ge_tube_uniform (m : cart_cube) (f1 : hom m (cube (S j)))
      (p : ds_holds (ds_pull (cof_sieve φ xn) (cube_wk n)) (cat_comp f1 (cube_lift h)))
      (p' : ds_holds (ds_pull (cof_sieve φ xn') (cube_wk j)) f1)
      : elv ((ge_tube w E xn' b' (ds_pull ψ h) g' gb').1 m f1 p')
        = elv ((ge_tube w E xn b ψ g gb).1 m (cat_comp f1 (cube_lift h)) p).
    Proof.
      pose (Qh := (assoc f1 _ h)^ @ ap (cat_comp f1) (cube_lift_wk h)^ @ assoc f1 _ _
                  : cat_comp (cat_comp f1 (cube_wk j)) h
                    = cat_comp (cat_comp f1 (cube_lift h)) (cube_wk n)).
      refine (elv_transport (fun r => cpsh_ob A (m; r)) _ _ @ _
              @ (elv_transport (fun r => cpsh_ob A (m; r)) _ _)^).
      destruct (ge_inputs_elv (cat_comp f1 (cube_wk j)) (cat_comp (cat_comp f1 (cube_lift h))
                  (cube_wk n)) (fun l g0 => (assoc g0 _ h)^ @ ap (cat_comp g0) Qh) p' p)
        as [[[[PX PS] HB] HA] HΩ].
      refine (eqv_path_elv E (yn xn' _ p') (yn xn _ p) PX PS _ _ _
                (ge_fibre w xn' b' (ds_pull ψ h) g' gb' _ p') _ _ _ (ge_fibre w xn b ψ g gb _ p)
                HB HA HΩ m (line_at_name f1) idpath idpath @ _).
      exact (elv_pfam (C := psh_ty_mor U El cart_cube (incl Γ φ) A) (ge_path w E xn b ψ g gb _ p)
               (ap (dim_inst _) (dim_subst_comp (dim_last n) f1 (cube_lift h))^) idpath idpath).
    Qed.

  End Uniform.

End GlueEquivLaws.

Arguments ge_t_g {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g gb _ _ _ _.
Arguments ge_tube_g {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g gb _ _ _ _.
Arguments ge_fibre_path {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g gb.
Arguments ge_inputs_elv {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w {j n} h {x} xn b ψ g b' g' hb hg {m} f f' Q p' p.
Arguments ge_t_uniform {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {j n} h {x} xn b ψ g gb b' g' gb' hb hg m f p p'.
Arguments ge_tube_uniform {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {j n} h {x} xn b ψ g gb b' g' gb' hb hg m f1 p p'.
