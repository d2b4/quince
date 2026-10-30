(** The identity's filler and extension in two decoded types pushed
    along maps. For codes [c : Δ → F] and [c' : Δ' → F] and maps
    [σ : Θ → Δ], [σ' : Θ' → Δ'], at points [x], [x'] whose codes agree,
    [c (σ x) = c' (σ' x')], the filler [path_fill] and the extension
    [IdEquivStr.id_ext] in the types [σ*(c*El)] and [σ'*(c'*El)], from
    inputs with the same values, have the same values. Both are fills in
    [El] along [c ∘ σ] and [c' ∘ σ'] ([KanFillSubst.path_fill_subst]),
    compared by [KanFillSubst.path_fill_line].

    Original over KanFillSubst and FibDecode, following Angiuli,
    Brunerie, Coquand, Harper, Hou and Licata, "Syntax and models of
    Cartesian cubical type theory", MSCS 31(4) (2021), page 428, where
    a filling rule "is also implicitly closed under substitution for
    the 'shape' context".

    Contents:
    1. The identity in two decoded types

    Layer: TypeTheory.
    Dependencies: KanFillSubst, IdEquivStr, FibDecode, FibUniverse,
    CoeExtend, GlueEquivStr, KanPiApp, KanFillValue, KanFill, KanSubst,
    KanStructure, KanFamily, PresheafTypes,
    CubeCofibration, CubeSieve, CartesianCube; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanSubst KanFill KanFillValue KanPiApp GlueEquivStr CoeExtend
  IdEquivStr KanFillSubst FibUniverse FibDecode.

Section IdDecodePush.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. The identity in two decoded types *)

  (** In types decoded from [c] and [c'] and pushed along [σ] and [σ'],
      at points whose codes agree, the filler from inputs with the same
      values has the same values. *)
  Lemma path_fill_decode_push_elv (U0 : HSet) (El0 : U0 -> HSet) {Θ Δ Θ' Δ' : Psh}
    (σ : NatTrans Θ Δ) (σ' : NatTrans Θ' Δ') (c : NatTrans Δ (fib_presheaf U0 El0))
    (c' : NatTrans Δ' (fib_presheaf U0 El0)) {n : nat}
    {x : GenEl (Γ := Θ) (cube n)} (xn : IsNaturalEl x)
    {x' : GenEl (Γ := Θ') (cube n)} (xn' : IsNaturalEl x')
    (pc : forall (m : cart_cube) (g : hom m (cube n)), c m (σ m (x m g)) = c' m (σ' m (x' m g)))
    {ψ : DSieve (cube n)}
    (b : PFam (psh_ty_mor U0 El0 cart_cube σ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0))) x
           (ds_top (cube n)))
    (ω : Tube (psh_ty_mor U0 El0 cart_cube σ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)))
           (wk x) ψ)
    (e1 : TubeEnd ω (tube_const (pfam_sub ψ b)) (inr true))
    (b' : PFam (psh_ty_mor U0 El0 cart_cube σ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)))
            x' (ds_top (cube n)))
    (ω' : Tube (psh_ty_mor U0 El0 cart_cube σ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)))
            (wk x') ψ)
    (e1' : TubeEnd ω' (tube_const (pfam_sub ψ b')) (inr true))
    (pb : forall m f h h', elv (b'.1 m f h') = elv (b.1 m f h))
    (pω : forall m f h h', elv (ω'.1 m f h') = elv (ω.1 m f h))
    (m : cart_cube) (f : hom m (cube (S n))) (u u' : ds_holds (ds_top (cube (S n))) f)
    : elv ((path_fill (kan_subst σ' _ (fib_decode_kan U0 El0 c')) xn' b' ω' e1').1 m f u')
      = elv ((path_fill (kan_subst σ _ (fib_decode_kan U0 El0 c)) xn b ω e1).1 m f u).
  Proof.
    pose (E := psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)).
    pose (E' := psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)).
    refine (path_fill_subst σ' E' (fib_decode_kan U0 El0 c') xn' b' ω' e1' m f u'
            @ _ @ (path_fill_subst σ E (fib_decode_kan U0 El0 c) xn b ω e1 m f u)^).
    refine (path_fill_subst c' (fib_el U0 El0) (fib_el_kan U0 El0)
              (isnaturalel_push σ' xn') (pfam_push σ' E' xn' b')
              (pfam_push σ' E' (isnaturalel_restrict _ xn') ω') e1' m f u' @ _
            @ (path_fill_subst c (fib_el U0 El0) (fib_el_kan U0 El0)
                 (isnaturalel_push σ xn) (pfam_push σ E xn b)
                 (pfam_push σ E (isnaturalel_restrict _ xn) ω) e1 m f u)^).
    exact (path_fill_line (fib_el_kan U0 El0) _ _ pc
             (pfam_push c (fib_el U0 El0) (isnaturalel_push σ xn) (pfam_push σ E xn b))
             (pfam_push c (fib_el U0 El0) (isnaturalel_restrict (cube_wk n) (isnaturalel_push σ xn))
                (pfam_push σ E (isnaturalel_restrict _ xn) ω)) e1
             (pfam_push c' (fib_el U0 El0) (isnaturalel_push σ' xn') (pfam_push σ' E' xn' b'))
             (pfam_push c' (fib_el U0 El0)
                (isnaturalel_restrict (cube_wk n) (isnaturalel_push σ' xn'))
                (pfam_push σ' E' (isnaturalel_restrict _ xn') ω')) e1'
             pb pω m f u u').
  Qed.

  (** The same for the extension, the filler's face [0]. *)
  Lemma id_ext_decode_push_elv (U0 : HSet) (El0 : U0 -> HSet) {Θ Δ Θ' Δ' : Psh}
    (σ : NatTrans Θ Δ) (σ' : NatTrans Θ' Δ') (c : NatTrans Δ (fib_presheaf U0 El0))
    (c' : NatTrans Δ' (fib_presheaf U0 El0)) {n : nat}
    {x : GenEl (Γ := Θ) (cube n)} (xn : IsNaturalEl x)
    {x' : GenEl (Γ := Θ') (cube n)} (xn' : IsNaturalEl x')
    (pc : forall (m : cart_cube) (g : hom m (cube n)), c m (σ m (x m g)) = c' m (σ' m (x' m g)))
    {ψ : DSieve (cube n)}
    (b : PFam (psh_ty_mor U0 El0 cart_cube σ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0))) x
           (ds_top (cube n)))
    (ω : Tube (psh_ty_mor U0 El0 cart_cube σ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)))
           (wk x) ψ)
    (e1 : TubeEnd ω (tube_const (pfam_sub ψ b)) (inr true))
    (b' : PFam (psh_ty_mor U0 El0 cart_cube σ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)))
            x' (ds_top (cube n)))
    (ω' : Tube (psh_ty_mor U0 El0 cart_cube σ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)))
            (wk x') ψ)
    (e1' : TubeEnd ω' (tube_const (pfam_sub ψ b')) (inr true))
    (pb : forall m f h h', elv (b'.1 m f h') = elv (b.1 m f h))
    (pω : forall m f h h', elv (ω'.1 m f h') = elv (ω.1 m f h))
    (m : cart_cube) (g : hom m (cube n)) (u u' : ds_holds (ds_top (cube n)) g)
    : elv ((id_ext (kan_subst σ' _ (fib_decode_kan U0 El0 c')) xn' b' ω' e1').1 m g u')
      = elv ((id_ext (kan_subst σ _ (fib_decode_kan U0 El0 c)) xn b ω e1).1 m g u).
  Proof.
    refine (id_ext_value _ xn' b' ω' e1' m g u' @ _ @ (id_ext_value _ xn b ω e1 m g u)^).
    exact (path_fill_decode_push_elv U0 El0 σ σ' c c' xn xn' pc b ω e1 b' ω' e1' pb pω
             m _ idpath idpath).
  Qed.

End IdDecodePush.
