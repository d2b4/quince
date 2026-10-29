(** Naturality of partial maps, in the presheaf model over the Cartesian
    cubes. A natural map [w : B → B'] over [Γ.X] carried to the Π-fibres
    commutes with their restriction, so a partial map [w : T → A] applied
    to a partial element commutes with restriction along [f], and so does
    the restriction of an element of [A] to a partial element:
    [app(wρ, t)f = app(wρf, tf)] and [(aι)f = (af)ι].

    Original over PresheafPartialMap and PresheafPi, following Cohen,
    Coquand, Huber and Mörtberg, "Cubical type theory: a constructive
    interpretation of the univalence axiom", TYPES 2015, arXiv
    1611.02108v1, section 8.2, "Semantic glueing", Definition 15, p. 20,
    where these equations make the restriction [glue(φρf, tf, af)] of a
    glued element well defined.

    Layer: TypeTheory.
    Dependencies: CwF, PresheafTypes, PresheafTerms, PresheafCwF,
    PresheafLift, PresheafPiData, PresheafPi, CartesianCube, CubeSieve,
    KanPiApp, PresheafCofType, PresheafPartialMap; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements, Yoneda; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafTerms PresheafCwF PresheafLift
  PresheafPiData PresheafPi CartesianCube CubeSieve KanPiApp PresheafCofType PresheafPartialMap.

Section PartialMapNat.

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
  Local Notation incl := (psh_restrict_incl U El cofc El_cofc).
  Local Notation PartTy := (psh_partial_ty U El cofc El_cofc pshpic El_pshpic).
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation partial_map_at := (partial_map_at U El cofc El_cofc pshpic El_pshpic).
  Local Notation partial_of_el := (partial_of_el U El cofc El_cofc pshpic El_pshpic).

  (** A natural map over [Γ.X], carried to the Π-fibres at [a]. *)
  Definition pi_map_at {Γ : Psh} (X : Ty Γ) {B B' : Ty (cwf_ext M Γ X)} (w : CpshMap U El B B')
    (a : elements Γ) (t : PiTm U El cart_cube (psh_pi_data U El cart_cube X B a))
    : PiTm U El cart_cube (psh_pi_data U El cart_cube X B' a)
    := pshtm_map U El (cpshmap_pre U El (elements_on_nattrans
                                         (psh_wk U El cart_cube (psh_yel cart_cube a) X)) w) t.

  Example pi_map_at_value {Γ : Psh} (X : Ty Γ) {B B' : Ty (cwf_ext M Γ X)}
    (w : CpshMap U El B B') (a : elements Γ)
    (t : PiTm U El cart_cube (psh_pi_data U El cart_cube X B a))
    (z : elements (psh_ext U El cart_cube _ (psh_pi_data U El cart_cube X B a).1))
    : (pi_map_at X w a t).1 z = w.1 _ (t.1 z) := idpath.

  Lemma pi_map_restr {Γ : Psh} (X : Ty Γ) {B B' : Ty (cwf_ext M Γ X)} (w : CpshMap U El B B')
    {a b : elements Γ} (f : hom a b) (t : PiTm U El cart_cube (psh_pi_data U El cart_cube X B a))
    : pi_map_at X w b (psh_pi_restr U El cart_cube X B f t)
      = psh_pi_restr U El cart_cube X B' f (pi_map_at X w a t).
  Proof.
    apply path_pshtm; intros [L [g x]].
    refine (_ @ (psh_pi_restr_value U El cart_cube X B' f (pi_map_at X w a t) L g x)^).
    apply elv_inj. refine (_ @ (elv_transport_El _ _)^).
    unfold pi_map_at. cbn [pshtm_map cpshmap_pre pr1].
    refine (ap (fun z => elv (w.1 _ z)) (psh_pi_restr_value U El cart_cube X B f t L g x) @ _).
    refine (elv_cpshmap U El w _ (elv_transport_El _ _)).
    exact (ap (fun r => ((L; r) : elements (cwf_ext M Γ X)))
             (path_ext_pt X (psh_yel_pt cart_cube f L g)^ (elv_transport_El _ _)^)).
  Qed.

  (** [app(wρ, t)f = app(wρf, tf)]. *)
  Lemma partial_map_at_mor {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) {a b : elements Γ} (f : hom a b)
    (v : El (cpsh_ob (PartTy φ T) a))
    : partial_map_at w b (cpsh_mor (PartTy φ T) f v)
      = cpsh_mor (PartTy φ (psh_ty_mor U El cart_cube (incl Γ φ) A)) f (partial_map_at w a v).
  Proof.
    change (partial_map_at w b (cpsh_mor (PartTy φ T) f v))
      with ((El_pshpic _ _)^-1 (pi_map_at (CofTy φ) w b
              (El_pshpic _ _ ((El_pshpic _ _)^-1 (psh_pi_restr U El cart_cube (CofTy φ) T f
                                                  (El_pshpic _ _ v)))))).
    refine (ap (fun s => (El_pshpic _ _)^-1 (pi_map_at (CofTy φ) w b s)) (eisretr _ _) @ _).
    refine (ap (El_pshpic _ _)^-1 (pi_map_restr (CofTy φ) w f _) @ _).
    exact (ap (fun s => (El_pshpic _ _)^-1 (psh_pi_restr U El cart_cube (CofTy φ) _ f s))
             (eisretr _ _)^).
  Qed.

  (** [(aι)f = (af)ι]. *)
  Lemma partial_of_el_mor {Γ : Psh} (φ : NatTrans Γ cof_psh) {A : Ty Γ} {a b : elements Γ}
    (f : hom a b) (y : El (cpsh_ob A a))
    : partial_of_el φ b (cpsh_mor A f y)
      = cpsh_mor (PartTy φ (psh_ty_mor U El cart_cube (incl Γ φ) A)) f (partial_of_el φ a y).
  Proof.
    apply (equiv_inj (El_pshpic _ _)).
    change (cpsh_mor (PartTy φ (psh_ty_mor U El cart_cube (incl Γ φ) A)) f (partial_of_el φ a y))
      with ((El_pshpic _ _)^-1 (psh_pi_restr U El cart_cube (CofTy φ) _ f
                                  (El_pshpic _ _ (partial_of_el φ a y)))).
    refine (_ @ (eisretr _ _)^).
    unfold partial_of_el. rewrite !eisretr.
    apply path_pshtm; intros [L [g x]].
    match goal with |- _ = (psh_pi_restr _ _ _ _ _ _ ?t).1 _ =>
      refine (_ @ (psh_pi_restr_value U El cart_cube (CofTy φ) _ f t L g x)^) end.
    apply elv_inj. refine (_ @ (elv_transport_El _ _)^).
    refine ((ap elv (cpsh_comp A f ((g; idpath) : hom b (L; fmor Γ g b.2)) y))^ @ _).
    refine (elv_cpsh_mor A idpath (psh_yel_pt cart_cube f L g)^ _ _ _ idpath). reflexivity.
  Qed.

End PartialMapNat.
