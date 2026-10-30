(** The universe's composite as a cap. The composite at the end [r']
    of a tube [t] on [φ] and a cap [b] at [r] in the universe, over a
    natural line [x] at [[n + 1]], is the code [UnivCompGlue.ucomp_code]
    over [y[n]]; read along the weakening [f ↦ f wk] it is a partial
    element of the universe on the face [z = r'], a cap at [r']. It
    agrees with the tube, since on [φ] the code is the tube read at
    [r'] ([ucomp_code_tube]) and a map on [z = r'] factors through that
    end ([KanCoe.cap_face_factor]); and with the cap [b], since a map
    on both faces [z = r] and [z = r'] has [r = r'] after weakening,
    where the code is [b] read at [r] ([ucomp_code_cap]).

    Original over UnivCompGlue, following Angiuli, Brunerie, Coquand,
    Harper, Hou and Licata, "Syntax and models of Cartesian cubical
    type theory", MSCS 31(4) (2021), section 2.12, page 450 (the
    rendered page): a composition structure on [U] needs, for [B : U]
    and [α ⊢ T : U] with [α ⊢ T⟨r/z⟩ ≡ B], a type [com^{z:r→r'}_U (α ↦
    z.T)(B)] with [r = r' ⊢ com^{z:r→r'}_U (α ↦ z.T)(B) ≡ B] and [α ⊢
    com^{z:r→r'}_U (α ↦ z.T)(B) ≡ T⟨r'/z⟩]; these are the two agreements
    here, as paths.

    Contents:
    1. Maps into the universe as partial elements
    2. The composite as a cap at [r']
    3. Its agreement with the tube and with the cap

    Layer: TypeTheory.
    Dependencies: UnivCompGlue, UnivCompType, UnivPartial, KanCoe,
    FibUniverse, KanStructure, KanFamily, PresheafPiData,
    PresheafCofType, PresheafTypes, CubeCofibration, CubeSieve,
    CartesianCube; Categories Category, Functor, NaturalTransformation,
    Presheaf, Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafPiData PresheafCofType KanFamily KanStructure KanCoe FibUniverse UnivPartial
  UnivCompType UnivCompGlue.

Section UnivCompCap.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).

  (** * 1. Maps into the universe as partial elements *)

  (** A map on both faces [z = r] and [z = r'] has [r = r'] after
      weakening. *)
  Lemma caps_eq_holds {n : nat} (r r' : dim_term n) {m : cart_cube} (f : hom m (cube (S n)))
    (h : ds_holds (cap_sieve n r) f) (h' : ds_holds (cap_sieve n r') f)
    : ds_holds (ds_eq r r') (cat_comp f (cube_wk n)).
  Proof.
    apply (snd (ds_holds_eq r r' _)).
    refine (dim_subst_comp r f (cube_wk n) @ _ @ (dim_subst_comp r' f (cube_wk n))^).
    exact ((fst (ds_holds_eq _ _ f) h)^ @ fst (ds_holds_eq _ _ f) h').
  Qed.

  Context (U0 : HSet) (El0 : U0 -> HSet) (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c).

  Local Notation UTy Γ := (fib_univ_ty U0 El0 U El uf e_uf Γ).

  (** A map [T : y[n] → U] read along the weakening, as a partial
      element of the universe over any line [x] and on any sieve. *)
  Definition code_pfam {Γ : Psh} {n : nat} (x : GenEl (Γ := Γ) (cube (S n)))
    (R : DSieve (cube (S n))) (T : NatTrans (y (cube n)) (fib_presheaf U0 El0))
    : PFam (UTy Γ) x R.
  Proof.
    exists (fun m f _ => (e_uf m)^-1 (T m (cat_comp f (cube_wk n)))).
    intros m k g f f' h h' e q. cbn. unfold fib_code_mor. apply (ap (e_uf k)^-1).
    refine (ap (fib_mor U0 El0 g) (eisretr _ _) @ (ap10 (nt_natural T g) _)^ @ _).
    exact (ap (T k) ((assoc g f (cube_wk n))^ @ ap (fun u => cat_comp u (cube_wk n)) q)).
  Defined. (* data: the composite's values are computed with *)

  Example code_pfam_value {Γ : Psh} {n : nat} (x : GenEl (Γ := Γ) (cube (S n)))
    (R : DSieve (cube (S n))) (T : NatTrans (y (cube n)) (fib_presheaf U0 El0))
    (m : cart_cube) (f : hom m (cube (S n))) (h : ds_holds R f)
    : e_uf m ((code_pfam x R T).1 m f h) = T m (cat_comp f (cube_wk n))
    := eisretr _ _.

End UnivCompCap.

Section UnivCompCapGlue.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 2. The composite as a cap at [r'] *)

  (** [ucomp_code] read along the weakening. *)
  Definition ucomp_cap (U0 : HSet) (El0 : U0 -> HSet)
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
    : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r'
    := code_pfam U0 El0 U El uf e_uf x (cap_sieve n r')
         (ucomp_code U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
            U El uf e_uf xn r r' t b a).

  Example ucomp_cap_value (U0 : HSet) (El0 : U0 -> HSet)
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
    (m : cart_cube) (f : hom m (cube (S n)))
    (h : ds_holds (cap_sieve n r') f)
    : e_uf m ((ucomp_cap U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                 U El uf e_uf xn r r' t b a).1 m f h)
      = ucomp_code U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
          U El uf e_uf xn r r' t b a m (cat_comp f (cube_wk n))
    := eisretr _ _.

  (** * 3. Its agreement with the tube and with the cap *)

  (** On [φ], the composite is the tube. *)
  Theorem ucomp_cap_tube (U0 : HSet) (El0 : U0 -> HSet)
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
    : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t
        (ucomp_cap U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
           U El uf e_uf xn r r' t b a).
  Proof.
    intros m f h h'. apply (equiv_inj (e_uf m)). refine (_ @ (eisretr _ _)^).
    (* The code at [f wk], read on [φ] through [ucomp_code_tube]. *)
    refine (_ @ (ap10 (apD10 (ap (@nt_component _ _ _ _)
                   (ucomp_code_tube U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                 U El uf e_uf xn r r' t b a)) m)
                   (cof_point U0 El0 cofc El_cofc φ (cat_comp f (cube_wk n)) h))^).
    unfold upart_at. apply (ap (e_uf m)).
    exact (pfam_ap U0 El0 U El uf e_uf t ((cap_face_factor r' f h')^ @ (inst_lift r' _)^) h _).
  Qed.

  (** Where [r = r'], the composite is the cap. *)
  Theorem ucomp_cap_cap (U0 : HSet) (El0 : U0 -> HSet)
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
    : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) b
        (ucomp_cap U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
           U El uf e_uf xn r r' t b a).
  Proof.
    intros m f h h'. apply (equiv_inj (e_uf m)). refine (_ @ (eisretr _ _)^).
    (* The code at [f wk], read on [r = r'] through [ucomp_code_cap]. *)
    refine (_ @ (ap10 (apD10 (ap (@nt_component _ _ _ _)
                   (ucomp_code_cap U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                 U El uf e_uf xn r r' t b a)) m)
                   (cof_point U0 El0 cofc El_cofc (ds_eq r r') (cat_comp f (cube_wk n))
                      (caps_eq_holds r r' f h h')))^).
    cbn. apply (ap (e_uf m)).
    exact (pfam_ap U0 El0 U El uf e_uf b (cap_face_factor r f h)^ h _).
  Qed.

End UnivCompCapGlue.
