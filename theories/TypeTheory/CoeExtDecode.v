(** Coercion's extension in types decoded from the universe. For lines
    of contexts [ℓ] and [ℓ'] and maps [c], [c'] into the universe whose
    composites with the lines have the same points, the extension
    [CoeExtend.coe_ext] of a fibre of coercion in [c]'s decoded type
    has the values of that in [c']'s, from inputs with the same values
    ([coe_ext_decode_elv]). The extension is read from the square
    [coe_ext_square], whose tube is coercion and whose cap is a filler
    in the end of the line, and the squares have the same values
    ([coe_ext_square_decode_elv]); every one of the three is a filler
    of the universe's [fib_el] ([KanFillSubst]), along lines with the
    same points ([KanFillValue.kan_fill_elv]).

    Original over CoeExtend, CoeSquare, CoePartial and KanFillSubst,
    following Angiuli, Brunerie, Coquand, Harper, Hou and Licata,
    "Syntax and models of Cartesian cubical type theory", MSCS 31(4)
    (2021): page 428, where a filling rule "is also implicitly closed
    under substitution for the 'shape' context", and section 2.12,
    page 450, where the composite in the universe glues the
    equivalence of coercion on [α].

    Contents:
    1. The points of the lines
    2. The tube and the cap of the square
    3. The square and the extension

    Layer: TypeTheory.
    Dependencies: UnivCompMapSubst, CoeExtend, CoeSquare, CoePartial,
    CoeMap, LineGenElEnd, LineGenEl, LineEnds, KanFillSubst,
    KanFillValue, KanCoe, KanFill, KanSubst, KanPiApp, FibDecode,
    FibUniverse, GlueEquivStr, KanStructure, KanFamily, PresheafTypes,
    CubeCofibration, CubeSieve, CartesianCube; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements, RelativeKleisli;
    HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanSubst KanPiApp KanFill KanFillValue KanFillSubst KanCoe
  GlueEquivStr LineEnds LineGenEl LineGenElEnd CoeMap CoePartial CoeSquare CoeExtend
  FibUniverse FibDecode UnivCompMapSubst.

Section CoeExtDecode.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. The points of the lines *)

  (** Where the lines' points agree under [c] and [c'], so do the
      points of [cl_genel]. *)
  Lemma decode_cl_genel (U0 : HSet) (El0 : U0 -> HSet) {Γ Δ Γ' Δ' : Psh}
    (ℓ : CtxLine Γ Δ) (ℓ' : CtxLine Γ' Δ') (c : NatTrans Δ (fib_presheaf U0 El0))
    (c' : NatTrans Δ' (fib_presheaf U0 El0)) {j : nat} (y : GenEl (Γ := Γ) (cube j))
    (y' : GenEl (Γ := Γ') (cube j))
    (pc : forall (m : cart_cube) (g : hom m (cube j)),
        c _ (cl_at ℓ (rkl_ob m) (y m g)) = c' _ (cl_at ℓ' (rkl_ob m) (y' m g)))
    (m : cart_cube) (f : hom m (cube (S j)))
    : c m (cl_genel ℓ y m f) = c' m (cl_genel ℓ' y' m f).
  Proof.
    unfold cl_genel.
    refine (ap10 (nt_natural c _) _ @ _ @ (ap10 (nt_natural c' _) _)^).
    exact (ap (fmor (fib_presheaf U0 El0) _) (pc _ _)).
  Qed.

  (** Where also the ends agree, so do the points of the ends. *)
  Lemma decode_cl_end (U0 : HSet) (El0 : U0 -> HSet) {Γ Δ Γ' Δ' : Psh}
    (ℓ : CtxLine Γ Δ) (ℓ' : CtxLine Γ' Δ') (c : NatTrans Δ (fib_presheaf U0 El0))
    (c' : NatTrans Δ' (fib_presheaf U0 El0)) (ρ : DimEnd Γ) (ρ2 : DimEnd Γ') {j : nat}
    (y : GenEl (Γ := Γ) (cube j)) (y' : GenEl (Γ := Γ') (cube j))
    (pc : forall (m : cart_cube) (g : hom m (cube j)),
        c _ (cl_at ℓ (rkl_ob m) (y m g)) = c' _ (cl_at ℓ' (rkl_ob m) (y' m g)))
    (pr : forall (m : cart_cube) (g : hom m (cube j)),
        de_at ρ (rkl_ob m) (y m g) = de_at ρ2 (rkl_ob m) (y' m g))
    (m : cart_cube) (g : hom m (cube j))
    : c m (cl_end ℓ ρ m (y m g)) = c' m (cl_end ℓ' ρ2 m (y' m g)).
  Proof.
    change (c m (cl_end_at ℓ ρ (rkl_ob m) (y m g))
            = c' m (cl_end_at ℓ' ρ2 (rkl_ob m) (y' m g))).
    unfold cl_end_at.
    refine (ap10 (nt_natural c _) _ @ _ @ (ap10 (nt_natural c' _) _)^).
    rewrite (pr m g). exact (ap (fmor (fib_presheaf U0 El0) _) (pc _ _)).
  Qed.

  (** * 2. The tube and the cap of the square *)

  (** The tube of the square is coercion, so has the same values. *)
  Lemma sq_tube_decode_elv (U0 : HSet) (El0 : U0 -> HSet) {Γ Δ Γ' Δ' : Psh}
    (ℓ : CtxLine Γ Δ) (ℓ' : CtxLine Γ' Δ') (c : NatTrans Δ (fib_presheaf U0 El0))
    (c' : NatTrans Δ' (fib_presheaf U0 El0)) (ρ : DimEnd Γ) (ρ2 : DimEnd Γ') {j : nat}
    {y : GenEl (Γ := Γ) (cube j)} (yn : IsNaturalEl y)
    {y' : GenEl (Γ := Γ') (cube j)} (yn' : IsNaturalEl y')
    (pc : forall (m : cart_cube) (g : hom m (cube j)),
        c _ (cl_at ℓ (rkl_ob m) (y m g)) = c' _ (cl_at ℓ' (rkl_ob m) (y' m g)))
    (pr : forall (m : cart_cube) (g : hom m (cube j)),
        de_at ρ (rkl_ob m) (y m g) = de_at ρ2 (rkl_ob m) (y' m g))
    {φ φ0 : DSieve (cube j)}
    (i : forall (m : cart_cube) (f : hom m (cube j)), ds_holds φ0 f -> ds_holds φ f)
    (a : PFam (cl_ty ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ) y φ)
    (a' : PFam (cl_ty ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2) y' φ)
    (pa : forall m f h h', elv (a'.1 m f h') = elv (a.1 m f h))
    (m : cart_cube) (f : hom m (cube (S j))) (h h' : ds_holds (ds_pull φ0 (cube_wk j)) f)
    : elv ((sq_tube ℓ' (fib_decode_kan U0 El0 c') ρ2 yn' i a').1 m f h')
      = elv ((sq_tube ℓ (fib_decode_kan U0 El0 c) ρ yn i a).1 m f h).
  Proof.
    pose (g := cat_comp f (cube_wk j)).
    pose (P := cl_at ℓ (rkl_ob m) (y m g)). pose (P' := cl_at ℓ' (rkl_ob m) (y' m g)).
    exact (kan_coe_decode_elv U0 El0 c' c P' P
             (fun m0 g0 => ap10 (nt_natural c' g0) P' @ ap (fmor (fib_presheaf U0 El0) g0) (pc m g)^
                           @ (ap10 (nt_natural c g0) P)^)
             (pr m g)^ idpath (a'.1 m g (i m g h')) (a.1 m g (i m g h)) (pa _ _ _ _)).
  Qed.

  (** The cap of the square is a family restricted to the end, so has
      the values of the family. *)
  Lemma sq_cap_decode_elv (U0 : HSet) (El0 : U0 -> HSet) {Γ Δ Γ' Δ' : Psh}
    (ℓ : CtxLine Γ Δ) (ℓ' : CtxLine Γ' Δ') (c : NatTrans Δ (fib_presheaf U0 El0))
    (c' : NatTrans Δ' (fib_presheaf U0 El0)) (ρ' : DimEnd Γ) (ρ2' : DimEnd Γ') {j : nat}
    {y : GenEl (Γ := Γ) (cube j)} (yn : IsNaturalEl y)
    {y' : GenEl (Γ := Γ') (cube j)} (yn' : IsNaturalEl y')
    (T : PFam (cl_ty ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ') y (ds_top (cube j)))
    (T' : PFam (cl_ty ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2') y'
            (ds_top (cube j)))
    (pT : forall m f h h', elv (T'.1 m f h') = elv (T.1 m f h))
    (m : cart_cube) (f : hom m (cube (S j)))
    (h : ds_holds (cap_sieve j (de_genel ρ' y)) f) (h' : ds_holds (cap_sieve j (de_genel ρ2' y')) f)
    : elv ((sq_cap ℓ' ρ2' yn' T').1 m f h') = elv ((sq_cap ℓ ρ' yn T).1 m f h).
  Proof.
    refine (elv_transport (fun w => cpsh_ob (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0))
                                      (m; w)) _ _ @ _
            @ (elv_transport (fun w => cpsh_ob (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0))
                                         (m; w)) _ _)^).
    exact (pT _ _ _ _).
  Qed.

  (** A filler in the end of the line, from inputs with the same
      values, has the same values. *)
  Lemma path_fill_cl_decode_elv (U0 : HSet) (El0 : U0 -> HSet) {Γ Δ Γ' Δ' : Psh}
    (ℓ : CtxLine Γ Δ) (ℓ' : CtxLine Γ' Δ') (c : NatTrans Δ (fib_presheaf U0 El0))
    (c' : NatTrans Δ' (fib_presheaf U0 El0)) (ρ' : DimEnd Γ) (ρ2' : DimEnd Γ') {n : nat}
    {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
    {x' : GenEl (Γ := Γ') (cube n)} (xn' : IsNaturalEl x')
    (pc : forall (m : cart_cube) (g : hom m (cube n)),
        c _ (cl_at ℓ (rkl_ob m) (x m g)) = c' _ (cl_at ℓ' (rkl_ob m) (x' m g)))
    (pr' : forall (m : cart_cube) (g : hom m (cube n)),
        de_at ρ' (rkl_ob m) (x m g) = de_at ρ2' (rkl_ob m) (x' m g))
    {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ') x (ds_top (cube n)))
    (ω : Tube (cl_ty ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ') (wk x) ψ)
    (e1 : TubeEnd ω (tube_const (pfam_sub ψ b)) (inr true))
    (b' : PFam (cl_ty ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2') x'
            (ds_top (cube n)))
    (ω' : Tube (cl_ty ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2') (wk x') ψ)
    (e1' : TubeEnd ω' (tube_const (pfam_sub ψ b')) (inr true))
    (pb : forall m f h h', elv (b'.1 m f h') = elv (b.1 m f h))
    (pω : forall m f h h', elv (ω'.1 m f h') = elv (ω.1 m f h))
    (m : cart_cube) (f : hom m (cube (S n))) (u u' : ds_holds (ds_top (cube (S n))) f)
    : elv ((path_fill (cl_kan ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2'
                         (fib_decode_kan U0 El0 c')) xn' b' ω' e1').1 m f u')
      = elv ((path_fill (cl_kan ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ'
                           (fib_decode_kan U0 El0 c)) xn b ω e1).1 m f u).
  Proof.
    pose (E := psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)).
    pose (E' := psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)).
    refine (path_fill_subst (cl_end ℓ' ρ2') E' (fib_decode_kan U0 El0 c') xn' b' ω' e1' m f u'
            @ _ @ (path_fill_subst (cl_end ℓ ρ') E (fib_decode_kan U0 El0 c) xn b ω e1 m f u)^).
    refine (path_fill_subst c' (fib_el U0 El0) (fib_el_kan U0 El0)
              (isnaturalel_push (cl_end ℓ' ρ2') xn') (pfam_push (cl_end ℓ' ρ2') E' xn' b')
              (pfam_push (cl_end ℓ' ρ2') E' (isnaturalel_restrict _ xn') ω') e1' m f u' @ _
            @ (path_fill_subst c (fib_el U0 El0) (fib_el_kan U0 El0)
                 (isnaturalel_push (cl_end ℓ ρ') xn) (pfam_push (cl_end ℓ ρ') E xn b)
                 (pfam_push (cl_end ℓ ρ') E (isnaturalel_restrict _ xn) ω) e1 m f u)^).
    pose (σ := cl_end ℓ ρ'). pose (σ' := cl_end ℓ' ρ2').
    exact (path_fill_line (fib_el_kan U0 El0) _ _
             (decode_cl_end U0 El0 ℓ ℓ' c c' ρ' ρ2' x x' pc pr')
             (pfam_push c (fib_el U0 El0) (isnaturalel_push σ xn) (pfam_push σ E xn b))
             (pfam_push c (fib_el U0 El0) (isnaturalel_restrict (cube_wk n) (isnaturalel_push σ xn))
                (pfam_push σ E (isnaturalel_restrict _ xn) ω)) e1
             (pfam_push c' (fib_el U0 El0) (isnaturalel_push σ' xn') (pfam_push σ' E' xn' b'))
             (pfam_push c' (fib_el U0 El0) (isnaturalel_restrict (cube_wk n) (isnaturalel_push σ' xn'))
                (pfam_push σ' E' (isnaturalel_restrict _ xn') ω')) e1'
             pb pω m f u u').
  Qed.

  (** * 3. The square and the extension *)

  (** Along lines whose points agree under [c] and [c'], with the same
      ends, the squares of inputs with the same values have the same
      values. *)
  Lemma coe_ext_square_decode_elv (U0 : HSet) (El0 : U0 -> HSet) {Γ Δ Γ' Δ' : Psh}
    (ℓ : CtxLine Γ Δ) (ℓ' : CtxLine Γ' Δ') (c : NatTrans Δ (fib_presheaf U0 El0))
    (c' : NatTrans Δ' (fib_presheaf U0 El0)) (ρ ρ' : DimEnd Γ) (ρ2 ρ2' : DimEnd Γ') {n : nat}
    {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
    {x' : GenEl (Γ := Γ') (cube n)} (xn' : IsNaturalEl x')
    (pc : forall (m : cart_cube) (g : hom m (cube n)),
        c _ (cl_at ℓ (rkl_ob m) (x m g)) = c' _ (cl_at ℓ' (rkl_ob m) (x' m g)))
    (pr : forall (m : cart_cube) (g : hom m (cube n)),
        de_at ρ (rkl_ob m) (x m g) = de_at ρ2 (rkl_ob m) (x' m g))
    (pr' : forall (m : cart_cube) (g : hom m (cube n)),
        de_at ρ' (rkl_ob m) (x m g) = de_at ρ2' (rkl_ob m) (x' m g))
    {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ') x (ds_top (cube n)))
    (a : PFam (cl_ty ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ) x ψ)
    (ω : Tube (cl_ty ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ') (wk x) ψ)
    (e : IsFibrePath (coe_map ℓ (fib_decode_kan U0 El0 c) ρ ρ') b a ω)
    (b' : PFam (cl_ty ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2') x'
            (ds_top (cube n)))
    (a' : PFam (cl_ty ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2) x' ψ)
    (ω' : Tube (cl_ty ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2') (wk x') ψ)
    (e' : IsFibrePath (coe_map ℓ' (fib_decode_kan U0 El0 c') ρ2 ρ2') b' a' ω')
    (pb : forall m f h h', elv (b'.1 m f h') = elv (b.1 m f h))
    (pa : forall m f h h', elv (a'.1 m f h') = elv (a.1 m f h))
    (pω : forall m f h h', elv (ω'.1 m f h') = elv (ω.1 m f h))
    (m : cart_cube) (F : hom m (cube (S (S n)))) (u u' : ds_holds (ds_top (cube (S (S n)))) F)
    : elv ((coe_ext_square ℓ' (fib_decode_kan U0 El0 c') ρ2 ρ2' xn' b' a' ω' e').1 m F u')
      = elv ((coe_ext_square ℓ (fib_decode_kan U0 El0 c) ρ ρ' xn b a ω e).1 m F u).
  Proof.
    pose (E := psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)).
    pose (E' := psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)).
    pose (K := fib_decode_kan U0 El0 c). pose (K' := fib_decode_kan U0 El0 c').
    pose (wxn := isnaturalel_restrict (cube_wk n) xn).
    pose (wxn' := isnaturalel_restrict (cube_wk n) xn').
    (* Both squares are fillers of [fib_el]. *)
    refine (kan_fill_subst c' (fib_el U0 El0) (fib_el_kan U0 El0) (cl_genel ℓ' (wk x'))
              (isnaturalel_cl_genel ℓ' wxn') (de_genel ρ2' (wk x')) (sq_sieve ψ)
              (sq_tube ℓ' K' ρ2 wxn' (sq_sieve_incl ψ) (tube_const a'))
              (sq_cap ℓ' ρ2' wxn' (path_fill (cl_kan ℓ' E' ρ2' K') xn' b' ω' (snd e')))
              (sq_agree ℓ' K' ρ2 ρ2' _ _ _ _ (coe_fill_start ℓ' K' ρ2 ρ2' xn' b' a' ω' e'))
              m F u' @ _
            @ (kan_fill_subst c (fib_el U0 El0) (fib_el_kan U0 El0) (cl_genel ℓ (wk x))
                 (isnaturalel_cl_genel ℓ wxn) (de_genel ρ' (wk x)) (sq_sieve ψ)
                 (sq_tube ℓ K ρ wxn (sq_sieve_incl ψ) (tube_const a))
                 (sq_cap ℓ ρ' wxn (path_fill (cl_kan ℓ E ρ' K) xn b ω (snd e)))
                 (sq_agree ℓ K ρ ρ' _ _ _ _ (coe_fill_start ℓ K ρ ρ' xn b a ω e)) m F u)^).
    pose (pcw := fun m0 g0 => pc m0 (cat_comp g0 (cube_wk n))).
    pose (prw := fun m0 g0 => pr m0 (cat_comp g0 (cube_wk n))).
    pose (prw' := fun m0 g0 => pr' m0 (cat_comp g0 (cube_wk n))).
    unshelve refine (kan_fill_elv (fib_el_kan U0 El0)
                       (isnaturalel_push c (isnaturalel_cl_genel ℓ wxn))
                       (isnaturalel_push c' (isnaturalel_cl_genel ℓ' wxn'))
                       (decode_cl_genel U0 El0 ℓ ℓ' c c' (wk x) (wk x') pcw) _ idpath
                       _ _ _ _ _ _ _ _ m F u u').
    - exact (prw' (cube n.+1) (cat_id _)).
    - intros m0 f h h'.
      exact (sq_tube_decode_elv U0 El0 ℓ ℓ' c c' ρ ρ2 wxn wxn' pcw prw (sq_sieve_incl ψ)
               (tube_const a) (tube_const a') (fun m1 f1 h1 h1' => pa m1 _ _ _) m0 f h h').
    - intros m0 f h h'.
      exact (sq_cap_decode_elv U0 El0 ℓ ℓ' c c' ρ' ρ2' wxn wxn' _ _
               (path_fill_cl_decode_elv U0 El0 ℓ ℓ' c c' ρ' ρ2' xn xn' pc pr' b ω (snd e)
                  b' ω' (snd e') pb pω) m0 f h h').
  Qed.

  (** Along lines whose points agree under [c] and [c'], with the same
      ends, extensions of inputs with the same values have the same
      values. *)
  Theorem coe_ext_decode_elv (U0 : HSet) (El0 : U0 -> HSet) {Γ Δ Γ' Δ' : Psh}
    (ℓ : CtxLine Γ Δ) (ℓ' : CtxLine Γ' Δ') (c : NatTrans Δ (fib_presheaf U0 El0))
    (c' : NatTrans Δ' (fib_presheaf U0 El0)) (ρ ρ' : DimEnd Γ) (ρ2 ρ2' : DimEnd Γ') {n : nat}
    {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
    {x' : GenEl (Γ := Γ') (cube n)} (xn' : IsNaturalEl x')
    (pc : forall (m : cart_cube) (g : hom m (cube n)),
        c _ (cl_at ℓ (rkl_ob m) (x m g)) = c' _ (cl_at ℓ' (rkl_ob m) (x' m g)))
    (pr : forall (m : cart_cube) (g : hom m (cube n)),
        de_at ρ (rkl_ob m) (x m g) = de_at ρ2 (rkl_ob m) (x' m g))
    (pr' : forall (m : cart_cube) (g : hom m (cube n)),
        de_at ρ' (rkl_ob m) (x m g) = de_at ρ2' (rkl_ob m) (x' m g))
    {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ') x (ds_top (cube n)))
    (a : PFam (cl_ty ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ) x ψ)
    (ω : Tube (cl_ty ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ') (wk x) ψ)
    (e : IsFibrePath (coe_map ℓ (fib_decode_kan U0 El0 c) ρ ρ') b a ω)
    (b' : PFam (cl_ty ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2') x'
            (ds_top (cube n)))
    (a' : PFam (cl_ty ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2) x' ψ)
    (ω' : Tube (cl_ty ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2') (wk x') ψ)
    (e' : IsFibrePath (coe_map ℓ' (fib_decode_kan U0 El0 c') ρ2 ρ2') b' a' ω')
    (pb : forall m f h h', elv (b'.1 m f h') = elv (b.1 m f h))
    (pa : forall m f h h', elv (a'.1 m f h') = elv (a.1 m f h))
    (pω : forall m f h h', elv (ω'.1 m f h') = elv (ω.1 m f h))
    (m : cart_cube) (g : hom m (cube n)) (u u' : ds_holds (ds_top (cube n)) g)
    : elv ((coe_ext ℓ' (fib_decode_kan U0 El0 c') ρ2 ρ2' xn' b' a' ω' e').1 m g u')
      = elv ((coe_ext ℓ (fib_decode_kan U0 El0 c) ρ ρ' xn b a ω e).1 m g u).
  Proof.
    refine (coe_ext_value _ _ _ _ _ _ _ _ _ m g u' @ _
            @ (coe_ext_value _ _ _ _ _ _ _ _ _ m g u)^).
    (* The two squares are read at the same point. *)
    assert (qF : cat_comp (end_sect ρ2 x' m g) (cube_lift (dim_inst n (inr false)))
                 = cat_comp (end_sect ρ x m g) (cube_lift (dim_inst n (inr false)))).
    { unfold end_sect. rewrite (pr m g). reflexivity. }
    refine (elv_pfam (S := ds_top _) _ qF _ idpath @ _).
    exact (coe_ext_square_decode_elv U0 El0 ℓ ℓ' c c' ρ ρ' ρ2 ρ2' xn xn' pc pr pr' b a ω e
             b' a' ω' e' pb pa pω m _ idpath idpath).
  Qed.

End CoeExtDecode.
