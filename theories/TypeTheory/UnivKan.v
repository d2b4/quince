(** A Kan structure on the fibrant universe. For a tube [t] on [φ] and
    a cap [b] at [r] in the universe [FibUniverse.fib_univ_ty], over a
    natural line [x] at [[n + 1]], the composite at [r'] is the Glue
    code [UnivCompCap.ucomp_cap]; it agrees with the tube
    ([ucomp_cap_tube]) and with the cap ([ucomp_cap_cap]), and the
    composite of a problem restricted along [h : [k] → [n]] is the
    composite restricted along [h]
    ([UnivCodeSubst.ucomp_cap_subst]). These are the four fields of
    [KanStructure.KanStr], so the universe is a fibrant type in every
    context ([univ_kan]), a type of the cwf of fibrant types
    ([univ_fib_ty]).

    Original over UnivCompCap and UnivCodeSubst, following Cohen,
    Coquand, Huber and Mörtberg, arXiv 1611.02108v1, p. 21, after
    Definition 18: one can "define a composition structure on U using
    semantic glueing, so that U ∈ FTy(Γ)"; and Angiuli, Brunerie,
    Coquand, Harper, Hou and Licata, "Syntax and models of Cartesian
    cubical type theory", MSCS 31(4) (2021), section 2.12, page 450,
    where the composite in the universe is that Glue type, equal to
    the tube on [α] and to the cap where [r = r'].

    Contents:
    1. The Kan structure
    2. The universe as a fibrant type

    Layer: TypeTheory.
    Dependencies: UnivCodeSubst, UnivCompCap, FibUniverse, KanCwF,
    CwF, KanStructure, KanFamily, PresheafPiData, CubeSieve,
    CartesianCube; Categories Category, Functor, Presheaf, Yoneda;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Presheaf Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve PresheafPiData KanFamily KanStructure
  CwF KanCwF FibUniverse UnivCompCap UnivCodeSubst.

Section UnivKan.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. The Kan structure *)

  (** The universe's composite, with its agreements and uniformity. *)
  Definition univ_kan (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U0 El0 cart_cube (y I) -> U0)
    (El_pshpic : forall (I : cart_cube) (W : PiData U0 El0 cart_cube (y I)),
        El0 (pshpic I W) <~> PiTm U0 El0 cart_cube W)
    (sigc : forall u : U0, (El0 u -> U0) -> U0)
    (El_sigc : forall (u : U0) (b : El0 u -> U0), El0 (sigc u b) <~> {x : El0 u & El0 (b x)})
    (idc : forall u : U0, El0 u -> El0 u -> U0)
    (El_idc : forall (u : U0) (x y : El0 u), El0 (idc u x y) <~> x = y)
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c) (Γ : Psh)
    : KanStr (fib_univ_ty U0 El0 U El uf e_uf Γ).
  Proof.
    snapply Build_KanStr.
    - exact (fun n x xn r r' φ t b a =>
               ucomp_cap U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                 U El uf e_uf xn r r' t b a).
    - exact (fun n x xn r r' φ t b a =>
               ucomp_cap_tube U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                 U El uf e_uf xn r r' t b a).
    - exact (fun n x xn r r' φ t b a =>
               ucomp_cap_cap U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                 U El uf e_uf xn r r' t b a).
    - exact (fun j n h x xn r r' φ t b a =>
               ucomp_cap_subst U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                 U El uf e_uf xn r r' t b a h).
  Defined. (* data: the universe's composite is computed with *)

  Example univ_kan_comp (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U0 El0 cart_cube (y I) -> U0)
    (El_pshpic : forall (I : cart_cube) (W : PiData U0 El0 cart_cube (y I)),
        El0 (pshpic I W) <~> PiTm U0 El0 cart_cube W)
    (sigc : forall u : U0, (El0 u -> U0) -> U0)
    (El_sigc : forall (u : U0) (b : El0 u -> U0), El0 (sigc u b) <~> {x : El0 u & El0 (b x)})
    (idc : forall u : U0, El0 u -> El0 u -> U0)
    (El_idc : forall (u : U0) (x y : El0 u), El0 (idc u x y) <~> x = y)
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c) (Γ : Psh)
    {n : nat} (x : GenEl (Γ := Γ) (cube (S n))) (xn : IsNaturalEl x)
    (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b)
    : kan_comp (univ_kan U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                  U El uf e_uf Γ) x xn r r' φ t b a
      = ucomp_cap U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
          U El uf e_uf xn r r' t b a
    := idpath.

  (** * 2. The universe as a fibrant type *)

  (** The universe as a type of the cwf of fibrant types. *)
  Definition univ_fib_ty (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U0 El0 cart_cube (y I) -> U0)
    (El_pshpic : forall (I : cart_cube) (W : PiData U0 El0 cart_cube (y I)),
        El0 (pshpic I W) <~> PiTm U0 El0 cart_cube W)
    (sigc : forall u : U0, (El0 u -> U0) -> U0)
    (El_sigc : forall (u : U0) (b : El0 u -> U0), El0 (sigc u b) <~> {x : El0 u & El0 (b x)})
    (idc : forall u : U0, El0 u -> El0 u -> U0)
    (El_idc : forall (u : U0) (x y : El0 u), El0 (idc u x y) <~> x = y)
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c) (Γ : Psh)
    : cwf_ty (fib_cwf U El) Γ
    := (fib_univ_ty U0 El0 U El uf e_uf Γ;
        univ_kan U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc U El uf e_uf Γ).

  Example univ_fib_ty_ty (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U0 El0 cart_cube (y I) -> U0)
    (El_pshpic : forall (I : cart_cube) (W : PiData U0 El0 cart_cube (y I)),
        El0 (pshpic I W) <~> PiTm U0 El0 cart_cube W)
    (sigc : forall u : U0, (El0 u -> U0) -> U0)
    (El_sigc : forall (u : U0) (b : El0 u -> U0), El0 (sigc u b) <~> {x : El0 u & El0 (b x)})
    (idc : forall u : U0, El0 u -> El0 u -> U0)
    (El_idc : forall (u : U0) (x y : El0 u), El0 (idc u x y) <~> x = y)
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c) (Γ : Psh)
    : (univ_fib_ty U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
         U El uf e_uf Γ).1
      = fib_univ_ty U0 El0 U El uf e_uf Γ
    := idpath.

End UnivKan.
