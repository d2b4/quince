(** Partial elements and partial maps in the presheaf model over the
    Cartesian cubes. Where a cofibration [φ] holds at [ρ], a partial element
    of [T] of extent [φρ] is an element of [T] at [ρ]: evaluation at the
    identity is an equivalence, whose inverse restricts. A partial map
    [w : T → A] over [Γ, φ] is a natural map of presheaves of codes; it acts
    on partial elements, an element of [A] restricts to a partial element,
    and at the identity both are what they should be.

    Original over PresheafCofType, PresheafPi and KanPiApp, following
    Cohen, Coquand, Huber and Mörtberg, "Cubical type theory: a
    constructive interpretation of the univalence axiom", TYPES 2015,
    arXiv 1611.02108v1, section 8.2, "Semantic glueing", p. 20: for
    [w ∈ Ter(Γ, φ; T → Aι)], [t ∈ Ter(y I, φρ; Tρ)] and [a ∈ Ter(y I; Aρ)],
    the partial elements [app(wρ, t)] and [aι], and [t_id] where [φρ = 1].
    Here [w] is a natural map, not a term of the function type, and [a] is
    an element at [ρ], not a term over [y I].

    Contents:
    1. Partial elements where the cofibration holds
    2. Partial maps

    Layer: TypeTheory.
    Dependencies: CwF, PresheafTypes, PresheafTerms, PresheafCwF,
    PresheafLift, PresheafPiData, PresheafPi, PresheafPiLam, KanPiApp,
    CartesianCube, CubeSieve, PresheafCofType; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafTerms PresheafCwF PresheafLift
  PresheafPiData PresheafPi PresheafPiLam CartesianCube CubeSieve KanPiApp PresheafCofType.

Section PartialMap.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (cofc : Bool -> U) (El_cofc : forall b : Bool, El (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U El cart_cube (yoneda_obj cart_cube I) -> U)
    (El_pshpic : forall (I : cart_cube) (W : PiData U El cart_cube (yoneda_obj cart_cube I)),
        El (pshpic I W) <~> PiTm U El cart_cube W).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation M := (psh_cwf U El cart_cube).
  Local Notation Ty := (cwf_ty M).
  Local Notation CofTy := (psh_cof_ty U El cofc El_cofc).
  Local Notation Restr := (psh_restrict U El cofc El_cofc).
  Local Notation PartTy := (psh_partial_ty U El cofc El_cofc pshpic El_pshpic).

  #[local] Instance ishprop_El_cofc_glue (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (** * 1. Partial elements where the cofibration holds *)

  (** A partial element of [T] at [ρ], evaluated at the identity. *)
  Definition partial_eval {Γ : Psh} (φ : NatTrans Γ cof_psh) (T : Ty (Restr Γ φ))
    {c : cart_cube} {ρ : Γ c} (x : El (cpsh_ob (CofTy φ) (c; ρ)))
    (v : El (cpsh_ob (PartTy φ T) (c; ρ))) : El (cpsh_ob T (c; (ρ; x)))
    := psh_pi_app U El (CofTy φ) T pshpic El_pshpic v x.

  Example partial_eval_unfold {Γ : Psh} (φ : NatTrans Γ cof_psh) (T : Ty (Restr Γ φ))
    {c : cart_cube} {ρ : Γ c} (x : El (cpsh_ob (CofTy φ) (c; ρ)))
    (v : El (cpsh_ob (PartTy φ T) (c; ρ)))
    : partial_eval φ T x v = psh_pi_app U El (CofTy φ) T pshpic El_pshpic v x := idpath.

  (** [g : (c, (ρ, x)) → (L, (ρ g, y))] in the elements of [Γ, φ]. *)
  Definition cof_ext_mor {Γ : Psh} (φ : NatTrans Γ cof_psh) {c L : cart_cube} (g : hom L c)
    (ρ : Γ c) (x : El (cpsh_ob (CofTy φ) (c; ρ))) (y : El (cpsh_ob (CofTy φ) (L; fmor Γ g ρ)))
    : hom ((c; (ρ; x)) : elements (Restr Γ φ)) (L; (fmor Γ g ρ; y))
    := (g; path_sigma' _ idpath (path_ishprop _ _)).

  Example cof_ext_mor_arrow {Γ : Psh} (φ : NatTrans Γ cof_psh) {c L : cart_cube}
    (g : hom L c) (ρ : Γ c) (x : El (cpsh_ob (CofTy φ) (c; ρ)))
    (y : El (cpsh_ob (CofTy φ) (L; fmor Γ g ρ)))
    : (cof_ext_mor φ g ρ x y).1 = g := idpath.

  (** An element [t0] of [T] at [(ρ, x)], extended to a partial element by
      restriction. *)
  Definition partial_ext_tm {Γ : Psh} (φ : NatTrans Γ cof_psh) (T : Ty (Restr Γ φ))
    {c : cart_cube} {ρ : Γ c} (x : El (cpsh_ob (CofTy φ) (c; ρ)))
    (t0 : El (cpsh_ob T (c; (ρ; x))))
    : PiTm U El cart_cube (psh_pi_data U El cart_cube (CofTy φ) T (c; ρ)).
  Proof.
    unshelve eexists.
    - intros [L [g y]]. exact (cpsh_mor T (cof_ext_mor φ g ρ x y) t0).
    - intros [L1 [g1 y1]] [L2 [g2 y2]] [h e].
      refine ((cpsh_comp T _ _ t0)^ @ _).
      apply (ap (fun m => cpsh_mor T m t0)). apply path_elem_mor. exact (ap pr1 e).
  Defined. (* data: its values are computed with *)

  Example partial_ext_tm_value {Γ : Psh} (φ : NatTrans Γ cof_psh) (T : Ty (Restr Γ φ))
    {c : cart_cube} {ρ : Γ c} (x : El (cpsh_ob (CofTy φ) (c; ρ)))
    (t0 : El (cpsh_ob T (c; (ρ; x)))) (L : cart_cube) (g : hom L c)
    (y : El (cpsh_ob (CofTy φ) (L; fmor Γ g ρ)))
    : (partial_ext_tm φ T x t0).1 (L; (g; y)) = cpsh_mor T (cof_ext_mor φ g ρ x y) t0
    := idpath.

  Lemma elv_cof {b b' : Bool} (p : b = b') (x : El (cofc b)) (x' : El (cofc b'))
    : elv x = elv x'.
  Proof. destruct p. exact (ap elv (path_ishprop x x')). Qed.

  Lemma partial_eval_ext {Γ : Psh} (φ : NatTrans Γ cof_psh) (T : Ty (Restr Γ φ))
    {c : cart_cube} {ρ : Γ c} (x : El (cpsh_ob (CofTy φ) (c; ρ)))
    (t0 : El (cpsh_ob T (c; (ρ; x))))
    : partial_eval φ T x ((El_pshpic _ _)^-1 (partial_ext_tm φ T x t0)) = t0.
  Proof.
    apply elv_inj. unfold partial_eval, psh_pi_app. refine (elv_transport_El _ _ @ _).
    rewrite (eisretr (El_pshpic _ _)). cbn.
    refine (_ @ ap elv (cpsh_id T _ t0)).
    refine (elv_cpsh_mor T idpath ?[Q] _ _ ?[ef] idpath).
    [Q]: exact (path_ext_pt (CofTy φ) (ap10 (fmor_id Γ c) ρ)
                  (elv_cof (ap (fun r => cof_at φ (c; r)) (ap10 (fmor_id Γ c) ρ)) _ _)).
    reflexivity.
  Qed.

  Lemma partial_ext_eval {Γ : Psh} (φ : NatTrans Γ cof_psh) (T : Ty (Restr Γ φ))
    {c : cart_cube} {ρ : Γ c} (x : El (cpsh_ob (CofTy φ) (c; ρ)))
    (v : El (cpsh_ob (PartTy φ T) (c; ρ)))
    : (El_pshpic _ _)^-1 (partial_ext_tm φ T x (partial_eval φ T x v)) = v.
  Proof.
    apply (equiv_inj (El_pshpic _ _)). refine (eisretr _ _ @ _).
    apply path_pshtm; intros [L [g y]].
    apply elv_inj. unfold partial_eval, psh_pi_app.
    set (V := El_pshpic _ _ v).
    set (W := psh_pi_data U El cart_cube (CofTy φ) T (c; ρ)).
    set (x0 := transport El (psh_pi_lI U El cart_cube (CofTy φ) c ρ)^ x).
    assert (e : fmor (psh_ext U El cart_cube (yoneda_obj cart_cube c) W.1) g
                  (psh_ext_el U El cart_cube W.1 (c; cat_id c) x0).2
                = (psh_ext_el U El cart_cube W.1 (L; g) y).2).
    { snapply path_sigma; [exact (id_right g) | apply path_ishprop]. }
    refine (_ @ ap elv (V.2 (psh_ext_el U El cart_cube W.1 (c; cat_id c) x0)
                         (psh_ext_el U El cart_cube W.1 (L; g) y) (g; e))).
    pose (P := path_ext_pt (CofTy φ) (ap10 (fmor_id Γ c) ρ)^
                 (elv_cof (ap (fun r => cof_at φ (c; r)) (ap10 (fmor_id Γ c) ρ)^) x x0)).
    refine (elv_cpsh_mor T P idpath _ _ _ (elv_transport_El _ _)). reflexivity.
  Qed.

  (** Where [φ] holds, a partial element of [T] is an element of [T]. *)
  Definition partial_total {Γ : Psh} (φ : NatTrans Γ cof_psh) (T : Ty (Restr Γ φ))
    {c : cart_cube} {ρ : Γ c} (x : El (cpsh_ob (CofTy φ) (c; ρ)))
    : El (cpsh_ob (PartTy φ T) (c; ρ)) <~> El (cpsh_ob T (c; (ρ; x)))
    := equiv_adjointify (partial_eval φ T x)
         (fun t0 => (El_pshpic _ _)^-1 (partial_ext_tm φ T x t0))
         (partial_eval_ext φ T x) (partial_ext_eval φ T x).

  Example partial_total_map {Γ : Psh} (φ : NatTrans Γ cof_psh) (T : Ty (Restr Γ φ))
    {c : cart_cube} {ρ : Γ c} (x : El (cpsh_ob (CofTy φ) (c; ρ)))
    (v : El (cpsh_ob (PartTy φ T) (c; ρ)))
    : partial_total φ T x v = partial_eval φ T x v := idpath.

  (** * 2. Partial maps *)

  (** A natural map of presheaves of codes. *)
  Definition CpshMap {D : PreCategory} (X Y : CodePsh U El D) : Type
    := {w : forall a : D, El (cpsh_ob X a) -> El (cpsh_ob Y a)
        & forall (a b : D) (f : hom a b) (x : El (cpsh_ob X a)),
            w b (cpsh_mor X f x) = cpsh_mor Y f (w a x)}.

  Definition cpshmap_pre {D' D : PreCategory} (F : Functor D' D) {X Y : CodePsh U El D}
    (w : CpshMap X Y) : CpshMap (codepsh_pre U El F X) (codepsh_pre U El F Y)
    := (fun a => w.1 (F a); fun a b f x => w.2 _ _ (fmor F f) x).

  Example cpshmap_pre_component {D' D : PreCategory} (F : Functor D' D)
    {X Y : CodePsh U El D} (w : CpshMap X Y) (a : D') (x : El (cpsh_ob X (F a)))
    : (cpshmap_pre F w).1 a x = w.1 (F a) x := idpath.

  (** A term carried along a natural map. *)
  Definition pshtm_map {Θ : Psh} {X Y : Ty Θ} (w : CpshMap X Y) (t : PshTm U El cart_cube Θ X)
    : PshTm U El cart_cube Θ Y
    := (fun a => w.1 a (t.1 a); fun a b f => (w.2 a b f (t.1 a))^ @ ap (w.1 b) (t.2 a b f)).

  Example pshtm_map_value {Θ : Psh} {X Y : Ty Θ} (w : CpshMap X Y)
    (t : PshTm U El cart_cube Θ X) (a : elements Θ)
    : (pshtm_map w t).1 a = w.1 a (t.1 a) := idpath.

  Lemma elv_cpshmap {D : PreCategory} {X Y : CodePsh U El D} (w : CpshMap X Y) {z z' : D}
    (P : z = z') {u : El (cpsh_ob X z)} {u' : El (cpsh_ob X z')} (eu : elv u = elv u')
    : elv (w.1 z u) = elv (w.1 z' u').
  Proof. destruct P. destruct (elv_inj eu). reflexivity. Qed.

  Local Notation incl := (psh_restrict_incl U El cofc El_cofc).

  (** Cohen et al.'s [w : T → Aι] in [Γ, φ], as a natural map. *)
  Definition PshPartialMap {Γ : Psh} (φ : NatTrans Γ cof_psh) (T : Ty (Restr Γ φ)) (A : Ty Γ)
    : Type
    := CpshMap T (psh_ty_mor U El cart_cube (incl Γ φ) A).

  (** [app(wρ, t)]: a partial map applied to a partial element. *)
  Definition partial_map_at {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (v : El (cpsh_ob (PartTy φ T) a))
    : El (cpsh_ob (PartTy φ (psh_ty_mor U El cart_cube (incl Γ φ) A)) a)
    := (El_pshpic a.1 (psh_pi_data U El cart_cube (CofTy φ)
                         (psh_ty_mor U El cart_cube (incl Γ φ) A) a))^-1
         (pshtm_map (cpshmap_pre (elements_on_nattrans
                                    (psh_wk U El cart_cube (psh_yel cart_cube a) (CofTy φ))) w)
            (El_pshpic _ _ v)).

  (** [aι]: an element of [A] at [ρ], restricted to a partial element. *)
  Definition partial_of_el {Γ : Psh} (φ : NatTrans Γ cof_psh) {A : Ty Γ} (a : elements Γ)
    (y : El (cpsh_ob A a))
    : El (cpsh_ob (PartTy φ (psh_ty_mor U El cart_cube (incl Γ φ) A)) a).
  Proof.
    apply (El_pshpic a.1 (psh_pi_data U El cart_cube (CofTy φ)
                            (psh_ty_mor U El cart_cube (incl Γ φ) A) a))^-1.
    unshelve eexists.
    - intros [L [g x]]. exact (cpsh_mor A ((g; idpath) : hom a (L; fmor Γ g a.2)) y).
    - intros [L1 [g1 y1]] [L2 [g2 y2]] [h e].
      refine ((cpsh_comp A _ _ y)^ @ _).
      apply (ap (fun m => cpsh_mor A m y)). apply path_elem_mor. exact (ap pr1 e).
  Defined. (* data: the code of a partial element *)

  (** [app(wρ, t)] at the identity is [w] at the value of [t] there. *)
  Lemma partial_eval_map {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) {c : cart_cube} {ρ : Γ c} (x : El (cpsh_ob (CofTy φ) (c; ρ)))
    (t : El (cpsh_ob (PartTy φ T) (c; ρ)))
    : elv (partial_eval φ (psh_ty_mor U El cart_cube (incl Γ φ) A) x (partial_map_at w (c; ρ) t))
      = elv (w.1 (c; (ρ; x)) (partial_eval φ T x t)).
  Proof.
    unfold partial_eval, psh_pi_app, partial_map_at.
    refine (elv_transport_El _ _ @ _). rewrite (eisretr (El_pshpic _ _)).
    refine (elv_cpshmap w _ (elv_transport_El _ _)^).
    exact (ap (fun r => ((c; r) : elements (Restr Γ φ)))
             (path_ext_pt (CofTy φ) (ap10 (fmor_id Γ c) ρ)
                (elv_cof (ap (fun r => cof_at φ (c; r)) (ap10 (fmor_id Γ c) ρ)) _ _))).
  Qed.

  (** [aι] at the identity is [a]. *)
  Lemma partial_eval_of_el {Γ : Psh} (φ : NatTrans Γ cof_psh) {A : Ty Γ} {c : cart_cube}
    {ρ : Γ c} (x : El (cpsh_ob (CofTy φ) (c; ρ))) (y : El (cpsh_ob A (c; ρ)))
    : elv (partial_eval φ (psh_ty_mor U El cart_cube (incl Γ φ) A) x (partial_of_el φ (c; ρ) y))
      = elv y.
  Proof.
    unfold partial_eval, psh_pi_app, partial_of_el.
    refine (elv_transport_El _ _ @ _). rewrite (eisretr (El_pshpic _ _)). cbn.
    refine (_ @ ap elv (cpsh_id A _ y)).
    refine (elv_cpsh_mor A idpath (ap10 (fmor_id Γ c) ρ) _ _ _ idpath). reflexivity.
  Qed.

End PartialMap.
