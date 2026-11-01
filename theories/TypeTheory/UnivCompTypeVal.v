(** The universe's composite by values: its classifying maps. Take two
    problems in the universe over the same [n], [φ], [r] and [r'], one
    over a natural line [x1] in a context [Γ1], the other over [x2] in
    [Γ2]. Where their tubes have the same values, and their caps too,
    the partial elements read as maps into the small fibrant types
    ([UnivPartial.upart]) are equal ([upart_val]), and so are the
    classifying maps [UnivCompType.ucomp_tm] of the composite's type
    and [cap_end_tm] of the cap's ([ucomp_tm_val], [cap_end_tm_val]).
    Decoding gives the types with their Kan structures
    ([FibCodeSubst.fib_decode]). Along a substitution [σ : Δ → Γ] a
    problem over [Δ] at [x] and its image over [Γ] at [σ ∘ x] have the
    same values ([univ_push_val]), so the decoded data do not see the
    substitution.

    Original over UnivCompType, UnivPartial and FibCodeSubst,
    following Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1,
    p. 21, where the composition structure on the semantic universe is
    defined by semantic glueing and is to be a fibrant type in every
    context; and Angiuli, Brunerie, Coquand, Harper, Hou and Licata,
    "Syntax and models of Cartesian cubical type theory", MSCS 31(4)
    (2021), section 2.12, page 450, where the composite in the universe
    is the Glue type of these data.

    Contents:
    1. The partial elements by values
    2. The classifying maps by values
    3. The decoded types by values

    Layer: TypeTheory.
    Dependencies: UnivCompType, UnivPartial, KanJoin, FibCodeSubst,
    FibUniverse, KanCwF, CwF, KanSubst, KanStructure, KanFamily, PresheafCofType,
    PresheafTypes, CubeCofibration, CubeSieve, CartesianCube;
    Categories Category, Functor, NaturalTransformation, Presheaf,
    Elements, Yoneda; Hierarchy Lattice; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Lattice.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCofType KanFamily KanStructure KanSubst KanJoin CwF KanCwF FibUniverse FibCodeSubst
  UnivPartial UnivCompType.

Section UnivCompTypeVal.

  Context `{Funext} (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true)).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).

  (* The variables below are binders of each declaration, not a
     section [Context] (pitfalls, "Universes"). *)

  (** * 1. The partial elements by values *)

  (** Partial elements of the universe with the same values give the
      same map into the small fibrant types. *)
  Lemma upart_val (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ1 Γ2 : Psh} {c : cart_cube} {x1 : GenEl (Γ := Γ1) c} {x2 : GenEl (Γ := Γ2) c}
    (xn1 : IsNaturalEl x1) (xn2 : IsNaturalEl x2) {S : DSieve c}
    (t1 : PFam (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 S)
    (t2 : PFam (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 S)
    (pt : forall m f h, t1.1 m f h = t2.1 m f h)
    : upart U0 El0 cofc El_cofc U El uf e_uf xn1 t1
      = upart U0 El0 cofc El_cofc U El uf e_uf xn2 t2.
  Proof.
    apply path_nattrans; intro m. apply path_forall; intro z. cbn. apply (ap (e_uf m)).
    apply pt.
  Qed.

  (** A partial element moved along a path of types has the moved
      values. *)
  Lemma pfam_transport_value (U : HSet) (El : U -> HSet) {Γ : Psh}
    {B1 B2 : CodePsh U El (elements Γ)} (e : B1 = B2) {c : cart_cube} {x : GenEl (Γ := Γ) c}
    {S : DSieve c} (t : PFam B1 x S) (m : cart_cube) (f : hom m c) (h : ds_holds S f)
    : (transport (fun B => PFam B x S) e t).1 m f h
      = transport (fun B : CodePsh U El (elements Γ) => El (cpsh_ob B (m; x m f))) e
          (t.1 m f h).
  Proof. destruct e. reflexivity. Qed.

  (** Along [σ : Δ → Γ], a partial element of the universe over [Δ] at
      [x], read in [Γ] at [σ ∘ x] ([KanSubst.pfam_push]), has its
      values. *)
  Lemma univ_push_val (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ Δ : Psh} (σ : NatTrans Δ Γ) {c : cart_cube} {x : GenEl (Γ := Δ) c}
    (xn : IsNaturalEl x) {S : DSieve c} (t : PFam (fib_univ_ty U0 El0 U El uf e_uf Δ) x S)
    (m : cart_cube) (f : hom m c) (h : ds_holds S f)
    : (pfam_push σ (fib_univ_ty U0 El0 U El uf e_uf Γ) xn
         (transport (fun B => PFam B x S) (fib_univ_ty_subst U0 El0 U El uf e_uf σ)^ t)).1 m f h
      = t.1 m f h.
  Proof.
    refine (pfam_transport_value U El (fib_univ_ty_subst U0 El0 U El uf e_uf σ)^ t m f h @ _).
    exact (transport_El_code U El (fib_univ_ty_subst U0 El0 U El uf e_uf σ)^ (m; x m f) idpath
             (t.1 m f h)).
  Qed.

  (** * 2. The classifying maps by values *)

  (** The composite's type has the same classifying map. *)
  Theorem ucomp_tm_val (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ1 Γ2 : Psh} {n : nat} {x1 : GenEl (Γ := Γ1) (cube (S n))}
    {x2 : GenEl (Γ := Γ2) (cube (S n))} (xn1 : IsNaturalEl x1) (xn2 : IsNaturalEl x2)
    {φ : DSieve (cube n)} (r r' : dim_term n)
    (t1 : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 φ)
    (b1 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 r)
    (a1 : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ1) t1 b1)
    (t2 : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 φ)
    (b2 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 r)
    (a2 : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ2) t2 b2)
    (pt : forall m f h, t1.1 m f h = t2.1 m f h) (pb : forall m f h, b1.1 m f h = b2.1 m f h)
    : ucomp_tm U0 El0 cofc El_cofc U El uf e_uf xn1 r r' t1 b1 a1
      = ucomp_tm U0 El0 cofc El_cofc U El uf e_uf xn2 r r' t2 b2 a2.
  Proof.
    apply path_nattrans; intro m. apply path_forall; intro z. cbn. apply (ap (e_uf m)).
    unfold ucomp_fam, pfam_join, pfam_join_value. cbn.
    destruct (orb_case _ _ _); cbn; [apply pt | apply pb].
  Qed.

  (** The cap at the end [r] has the same classifying map. *)
  Theorem cap_end_tm_val (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ1 Γ2 : Psh} {n : nat} {x1 : GenEl (Γ := Γ1) (cube (S n))}
    {x2 : GenEl (Γ := Γ2) (cube (S n))} (xn1 : IsNaturalEl x1) (xn2 : IsNaturalEl x2)
    (r : dim_term n) (b1 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 r)
    (b2 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 r)
    (pb : forall m f h, b1.1 m f h = b2.1 m f h)
    : cap_end_tm U0 El0 U El uf e_uf xn1 r b1 = cap_end_tm U0 El0 U El uf e_uf xn2 r b2.
  Proof.
    apply path_nattrans; intro m. apply path_forall; intro f. cbn. apply (ap (e_uf m)).
    apply pb.
  Qed.

  (** * 3. The decoded types by values *)

  (** The decoded partial element and its Kan structure. *)
  Theorem upart_decode_val (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ1 Γ2 : Psh} {c : cart_cube} {x1 : GenEl (Γ := Γ1) c} {x2 : GenEl (Γ := Γ2) c}
    (xn1 : IsNaturalEl x1) (xn2 : IsNaturalEl x2) {S : DSieve c}
    (t1 : PFam (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 S)
    (t2 : PFam (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 S)
    (pt : forall m f h, t1.1 m f h = t2.1 m f h)
    : ((upart_ty U0 El0 cofc El_cofc U El uf e_uf xn1 t1;
        upart_kan U0 El0 cofc El_cofc U El uf e_uf xn1 t1) : cwf_ty (fib_cwf U0 El0) _)
      = (upart_ty U0 El0 cofc El_cofc U El uf e_uf xn2 t2;
         upart_kan U0 El0 cofc El_cofc U El uf e_uf xn2 t2).
  Proof. exact (ap fib_decode (upart_val U El uf e_uf xn1 xn2 t1 t2 pt)). Qed.

  (** The composite's type and its Kan structure. *)
  Theorem ucomp_decode_val (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ1 Γ2 : Psh} {n : nat} {x1 : GenEl (Γ := Γ1) (cube (S n))}
    {x2 : GenEl (Γ := Γ2) (cube (S n))} (xn1 : IsNaturalEl x1) (xn2 : IsNaturalEl x2)
    {φ : DSieve (cube n)} (r r' : dim_term n)
    (t1 : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 φ)
    (b1 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 r)
    (a1 : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ1) t1 b1)
    (t2 : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 φ)
    (b2 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 r)
    (a2 : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ2) t2 b2)
    (pt : forall m f h, t1.1 m f h = t2.1 m f h) (pb : forall m f h, b1.1 m f h = b2.1 m f h)
    : ((ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn1 r r' t1 b1 a1;
        ucomp_kan U0 El0 cofc El_cofc U El uf e_uf xn1 r r' t1 b1 a1)
       : cwf_ty (fib_cwf U0 El0) _)
      = (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn2 r r' t2 b2 a2;
         ucomp_kan U0 El0 cofc El_cofc U El uf e_uf xn2 r r' t2 b2 a2).
  Proof.
    exact (ap fib_decode (ucomp_tm_val U El uf e_uf xn1 xn2 r r' t1 b1 a1 t2 b2 a2 pt pb)).
  Qed.

  (** The cap's type and its Kan structure. *)
  Theorem cap_end_decode_val (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ1 Γ2 : Psh} {n : nat} {x1 : GenEl (Γ := Γ1) (cube (S n))}
    {x2 : GenEl (Γ := Γ2) (cube (S n))} (xn1 : IsNaturalEl x1) (xn2 : IsNaturalEl x2)
    (r : dim_term n) (b1 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 r)
    (b2 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 r)
    (pb : forall m f h, b1.1 m f h = b2.1 m f h)
    : ((cap_end_ty U0 El0 U El uf e_uf xn1 r b1; cap_end_kan U0 El0 U El uf e_uf xn1 r b1)
       : cwf_ty (fib_cwf U0 El0) _)
      = (cap_end_ty U0 El0 U El uf e_uf xn2 r b2; cap_end_kan U0 El0 U El uf e_uf xn2 r b2).
  Proof. exact (ap fib_decode (cap_end_tm_val U El uf e_uf xn1 xn2 r b1 b2 pb)). Qed.

End UnivCompTypeVal.
