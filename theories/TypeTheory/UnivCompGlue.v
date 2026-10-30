(** The universe's composite as a Glue type. For a tube [t] on [φ]
    and a cap [b] at [r] in the universe, over a natural line [x] at
    [[n + 1]], the composite at the end [r'] is [Glue [φ ↦ (E(r'),
    coe^{r'→r}), r = r' ↦ (B, id)] B] over [y[n]]: the Glue type of
    [UnivCompMap.ucomp_map], from the type [ucomp_ty] on [φ ∨ (r = r')]
    to the cap [B] read at [r], with the equivalence structure
    [UnivCompEquiv.ucomp_equivstr]. Its Kan structure is the aligned
    one ([GlueAligned.glue_kan_aligned]), built from the cap's and
    restricting to [ucomp_kan] on [φ ∨ (r = r')]. Its code
    ([FibCode.fib_code]) is an element of the universe over [y[n]].
    Restricted to [φ ∨ (r = r')], the code is [ucomp_tm], since a code
    along a substitution is the substituted code
    ([FibCodeSubst.fib_code_subst]) and [⌜El T⌝ = T]; so on [φ] it is
    the tube read at [r'] and on [r = r'] the cap.

    Original over UnivCompEquiv, GlueAligned and FibCodeSubst, following
    Angiuli, Brunerie, Coquand, Harper, Hou and Licata, "Syntax and
    models of Cartesian cubical type theory", MSCS 31(4) (2021), section
    2.12, page 450 (the rendered page): [com^{z:r→r'}_U (α ↦ z.T)(B) ≡
    Glue [α ↦ (T⟨r'/z⟩, (λx.coe^{z:r'→r} T(x), e)), r = r' ↦ (B, (λx.x,
    e'))] (B)], which satisfies "the required boundary equations", [r =
    r' ⊢ Glue [...] (B) ≡ B] and [α ⊢ Glue [...] (B) ≡ T⟨r'/z⟩], which
    "both follow from the equation [α ⊢ Glue (α ↦ (T, f)) (B) ≡ T] we
    obtained by alignment in Section 2.11". The source's equations are strict; here
    they are paths of codes. Cohen, Coquand, Huber and Mörtberg, arXiv
    1611.02108v1, page 21, compose in the universe by Glue the same
    way.

    Contents:
    1. The Glue type and its aligned Kan structure
    2. Its code
    3. The code on [φ ∨ (r = r')], on [φ] and on [r = r']

    Layer: TypeTheory.
    Dependencies: UnivCompEquiv, UnivCompMap, UnivCompType, UnivPartial,
    CpshMapJoin, FibCodeSubst, FibCodeDecode, FibCode, FibDecode, FibUniverse,
    GlueAligned, GlueRestrict, PresheafGlueAction, GlueEquivStr, KanCwF,
    PresheafPartialMap, LineEnds, KanSubst, KanStructure, KanFamily,
    PresheafCofType, PresheafPiData, PresheafCwF, PresheafTypes, CwF,
    CubeCofibration, CubeSieve, CartesianCube; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements, Yoneda; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCwF PresheafPiData PresheafCofType KanFamily KanStructure KanSubst PresheafPartialMap
  LineEnds GlueEquivStr PresheafGlueAction GlueRestrict GlueAligned KanCwF FibUniverse FibDecode
  FibCode FibCodeDecode FibCodeSubst UnivPartial UnivCompType CpshMapJoin UnivCompMap
  UnivCompEquiv.

Section UnivCompGlue.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. The Glue type and its aligned Kan structure *)

  (** [Glue [φ ↦ (E(r'), coe^{r'→r}), r = r' ↦ (B, id)] B]. *)
  Definition ucomp_glue (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U0 El0 cart_cube (y I) -> U0)
    (El_pshpic : forall (I : cart_cube) (W : PiData U0 El0 cart_cube (y I)),
        El0 (pshpic I W) <~> PiTm U0 El0 cart_cube W)
    (sigc : forall u : U0, (El0 u -> U0) -> U0)
    (El_sigc : forall (u : U0) (b : El0 u -> U0), El0 (sigc u b) <~> {x : El0 u & El0 (b x)})
    (idc : forall u : U0, El0 u -> El0 u -> U0)
    (El_idc : forall (u : U0) (x y : El0 u), El0 (idc u x y) <~> x = y)
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b)
    : CodePsh U0 El0 (elements (y (cube n)))
    := glue_ty U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
         (ucomp_map U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a).

  (** Its aligned Kan structure: [glue_kan] from the cap's Kan
      structure and [ucomp_equivstr], adjusted to [ucomp_kan] on [φ ∨
      (r = r')]. *)
  Definition ucomp_glue_kan (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U0 El0 cart_cube (y I) -> U0)
    (El_pshpic : forall (I : cart_cube) (W : PiData U0 El0 cart_cube (y I)),
        El0 (pshpic I W) <~> PiTm U0 El0 cart_cube W)
    (sigc : forall u : U0, (El0 u -> U0) -> U0)
    (El_sigc : forall (u : U0) (b : El0 u -> U0), El0 (sigc u b) <~> {x : El0 u & El0 (b x)})
    (idc : forall u : U0, El0 u -> El0 u -> U0)
    (El_idc : forall (u : U0) (x y : El0 u), El0 (idc u x y) <~> x = y)
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b)
    : KanStr (ucomp_glue U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                U El uf e_uf xn r r' t b a)
    := glue_kan_aligned (pshpic := pshpic) (El_pshpic := El_pshpic) (sigc := sigc)
         (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)
         (ucomp_map U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
         (cap_end_kan U0 El0 U El uf e_uf xn r b)
         (ucomp_equivstr U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
         (ucomp_kan U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a).

  (** Restricted to [φ ∨ (r = r')] and read in [ucomp_ty], the aligned
      structure is [ucomp_kan]. *)
  Example ucomp_glue_kan_restrict (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U0 El0 cart_cube (y I) -> U0)
    (El_pshpic : forall (I : cart_cube) (W : PiData U0 El0 cart_cube (y I)),
        El0 (pshpic I W) <~> PiTm U0 El0 cart_cube W)
    (sigc : forall u : U0, (El0 u -> U0) -> U0)
    (El_sigc : forall (u : U0) (b : El0 u -> U0), El0 (sigc u b) <~> {x : El0 u & El0 (b x)})
    (idc : forall u : U0, El0 u -> El0 u -> U0)
    (El_idc : forall (u : U0) (x y : El0 u), El0 (idc u x y) <~> x = y)
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b)
    : transport KanStr (glue_restrict (pshpic := pshpic) (El_pshpic := El_pshpic)
                          (sigc := sigc) (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)
                          (ucomp_map U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a))
        (kan_subst (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n))
                      (ds_cof (ds_or φ (ds_eq r r'))))
           (ucomp_glue U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
              U El uf e_uf xn r r' t b a)
           (ucomp_glue_kan U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
              U El uf e_uf xn r r' t b a))
      = ucomp_kan U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a
    := glue_kan_aligned_restrict _ _ _ _.

  (** * 2. Its code *)

  (** The composite at the end [r'], an element of the universe over
      [y[n]]. *)
  Definition ucomp_code (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U0 El0 cart_cube (y I) -> U0)
    (El_pshpic : forall (I : cart_cube) (W : PiData U0 El0 cart_cube (y I)),
        El0 (pshpic I W) <~> PiTm U0 El0 cart_cube W)
    (sigc : forall u : U0, (El0 u -> U0) -> U0)
    (El_sigc : forall (u : U0) (b : El0 u -> U0), El0 (sigc u b) <~> {x : El0 u & El0 (b x)})
    (idc : forall u : U0, El0 u -> El0 u -> U0)
    (El_idc : forall (u : U0) (x y : El0 u), El0 (idc u x y) <~> x = y)
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b)
    : NatTrans (y (cube n)) (fib_presheaf U0 El0)
    := fib_code U0 El0
         (ucomp_glue U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
            U El uf e_uf xn r r' t b a)
         (ucomp_glue_kan U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
            U El uf e_uf xn r r' t b a).

  (** At [f : [m] → [n]] the code's type is the Glue type at [f]. *)
  Example ucomp_code_ob (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U0 El0 cart_cube (y I) -> U0)
    (El_pshpic : forall (I : cart_cube) (W : PiData U0 El0 cart_cube (y I)),
        El0 (pshpic I W) <~> PiTm U0 El0 cart_cube W)
    (sigc : forall u : U0, (El0 u -> U0) -> U0)
    (El_sigc : forall (u : U0) (b : El0 u -> U0), El0 (sigc u b) <~> {x : El0 u & El0 (b x)})
    (idc : forall u : U0, El0 u -> El0 u -> U0)
    (El_idc : forall (u : U0) (x y : El0 u), El0 (idc u x y) <~> x = y)
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b)
    (m k : cart_cube) (f : hom m (cube n)) (g : hom k m)
    : cpsh_ob (ucomp_code U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                 U El uf e_uf xn r r' t b a m f).1 (k; g)
      = cpsh_ob (ucomp_glue U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                   U El uf e_uf xn r r' t b a) (k; cat_comp g f)
    := fib_code_at_ob U0 El0 (Γ := y (cube n)) _ _ m f k g.

  (** * 3. The code on [φ ∨ (r = r')], on [φ] and on [r = r'] *)

  (** On [φ ∨ (r = r')] the code is [ucomp_tm], the tube and the cap
      read at [r'] and joined. *)
  Theorem ucomp_code_restrict (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U0 El0 cart_cube (y I) -> U0)
    (El_pshpic : forall (I : cart_cube) (W : PiData U0 El0 cart_cube (y I)),
        El0 (pshpic I W) <~> PiTm U0 El0 cart_cube W)
    (sigc : forall u : U0, (El0 u -> U0) -> U0)
    (El_sigc : forall (u : U0) (b : El0 u -> U0), El0 (sigc u b) <~> {x : El0 u & El0 (b x)})
    (idc : forall u : U0, El0 u -> El0 u -> U0)
    (El_idc : forall (u : U0) (x y : El0 u), El0 (idc u x y) <~> x = y)
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b)
    : nattrans_comp (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n))
                       (ds_cof (ds_or φ (ds_eq r r'))))
        (ucomp_code U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
           U El uf e_uf xn r r' t b a)
      = ucomp_tm U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a.
  Proof.
    refine ((fib_code_subst _ _ _)^ @ _
            @ fib_code_decode U0 El0 (ucomp_tm U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)).
    refine (ap (fun B : cwf_ty (fib_cwf U0 El0) _ => fib_code U0 El0 B.1 B.2)
              (x := (_; kan_subst _ _ (ucomp_glue_kan U0 El0 cofc El_cofc pshpic El_pshpic
                                         sigc El_sigc idc El_idc U El uf e_uf xn r r' t b a)))
              (y := fib_decode (ucomp_tm U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)) _).
    exact (path_sigma' _ _ (ucomp_glue_kan_restrict U0 El0 cofc El_cofc pshpic El_pshpic
                              sigc El_sigc idc El_idc U El uf e_uf xn r r' t b a)).
  Qed.

  (** On [φ] the code is [E(r')], the tube read at [r']. *)
  Theorem ucomp_code_tube (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U0 El0 cart_cube (y I) -> U0)
    (El_pshpic : forall (I : cart_cube) (W : PiData U0 El0 cart_cube (y I)),
        El0 (pshpic I W) <~> PiTm U0 El0 cart_cube W)
    (sigc : forall u : U0, (El0 u -> U0) -> U0)
    (El_sigc : forall (u : U0) (b : El0 u -> U0), El0 (sigc u b) <~> {x : El0 u & El0 (b x)})
    (idc : forall u : U0, El0 u -> El0 u -> U0)
    (El_idc : forall (u : U0) (x y : El0 u), El0 (idc u x y) <~> x = y)
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b)
    : nattrans_comp (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof φ))
        (ucomp_code U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
           U El uf e_uf xn r r' t b a)
      = nattrans_comp (cl_end (cube_line U0 El0 cofc El_cofc φ) (de_term U0 El0 cofc El_cofc φ r'))
          (upart U0 El0 cofc El_cofc U El uf e_uf xn t).
  Proof.
    refine (_ @ ap (nattrans_comp (restr_l U0 El0 cofc El_cofc (S := φ) (S' := ds_eq r r')))
                  (ucomp_code_restrict U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc
                     idc El_idc U El uf e_uf xn r r' t b a)
              @ ucomp_tm_tube U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a).
    apply path_nattrans; intro m. reflexivity.
  Qed.

  (** On [r = r'] the code is the cap read at [r]. *)
  Theorem ucomp_code_cap (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U0 El0 cart_cube (y I) -> U0)
    (El_pshpic : forall (I : cart_cube) (W : PiData U0 El0 cart_cube (y I)),
        El0 (pshpic I W) <~> PiTm U0 El0 cart_cube W)
    (sigc : forall u : U0, (El0 u -> U0) -> U0)
    (El_sigc : forall (u : U0) (b : El0 u -> U0), El0 (sigc u b) <~> {x : El0 u & El0 (b x)})
    (idc : forall u : U0, El0 u -> El0 u -> U0)
    (El_idc : forall (u : U0) (x y : El0 u), El0 (idc u x y) <~> x = y)
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b)
    : nattrans_comp (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof (ds_eq r r')))
        (ucomp_code U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
           U El uf e_uf xn r r' t b a)
      = nattrans_comp (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof (ds_eq r r')))
          (cap_end_tm U0 El0 U El uf e_uf xn r b).
  Proof.
    refine (_ @ ap (nattrans_comp (restr_r U0 El0 cofc El_cofc (S := φ) (S' := ds_eq r r')))
                  (ucomp_code_restrict U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc
                     idc El_idc U El uf e_uf xn r r' t b a)
              @ ucomp_tm_cap U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a).
    apply path_nattrans; intro m. reflexivity.
  Qed.

End UnivCompGlue.
