(** The identity map of a Kan type is an equivalence. For a Kan
    structure [KZ] on [Z], the identity [Z → Z] has an equivalence
    structure: a partial fibre path [ω] on [ψ] from [a] to [b] is filled
    from its end [b] to a total path [ω̃ = fill^{1→j} b [ψ ↦ ω]]
    ([CoeExtend.path_fill]), the extension is its start [a' = ω̃(0)],
    and the path from [a'] to [b] is [ω̃] itself. Both are uniform
    because the fill is ([CoeExtendUniform.path_fill_uniform]) and so is
    reading a face ([KanCapRead.cap_read_uniform]).

    Original, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), section 2.12, page 450: the universe's composite glues
    [(B, (λx.x, e'))] on [r = r'], with [e'] "a proof that λx.x is an
    equivalence", defined "using contractibility of singletons, which
    follows from composition and filling". Here [e'] is an equivalence
    structure in the sense of Cohen, Coquand, Huber and Mörtberg, arXiv
    1611.02108v1, section 8.2, Definition 16, page 21, and its fill is
    that of the coercion's ([CoeEquivStr]), so the two can be compared
    where the ends of a coercion coincide.

    Contents:
    1. The identity map
    2. The extension and the path
    3. The equivalence structure of the identity

    Layer: TypeTheory.
    Dependencies: CoeExtendUniform, CoeExtend, KanCapRead, KanPiApp,
    KanFill, GlueEquivStr, PresheafPartialMap, KanStructure, KanFamily,
    CubeCofibration, CubeSieve, CartesianCube, PresheafTypes; Categories
    Category, Functor, Presheaf, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanFill KanPiApp KanCapRead PresheafPartialMap GlueEquivStr CoeExtend
  CoeExtendUniform.

Section IdEquivStr.

  Context `{Funext} {U : HSet} {El : U -> HSet}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  (** * 1. The identity map *)

  Definition cpshmap_id {D : PreCategory} (X : CodePsh U El D) : CpshMap U El X X
    := (fun a u => u; fun a b f u => idpath).

  Example cpshmap_id_value {D : PreCategory} (X : CodePsh U El D) (a : D)
    (u : El (cpsh_ob X a)) : (cpshmap_id X).1 a u = u
    := idpath.

  (** * 2. The extension and the path *)

  (** [a' = ω̃(0)], the face [j = 0] of the fill. *)
  Definition id_ext {Θ : Psh} {Z : CodePsh U El (elements Θ)} (KZ : KanStr Z) {n : nat}
    {x : GenEl (Γ := Θ) (cube n)} (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam Z x (ds_top (cube n))) (ω : Tube Z (wk x) ψ)
    (e1 : TubeEnd ω (tube_const (pfam_sub ψ b)) (inr true))
    : PFam Z x (ds_top (cube n))
    := cap_read x (inr false)
         (pfam_mono (A := Z) (S' := ds_top (cube (S n))) (fun _ _ _ => idpath)
            (path_fill KZ xn b ω e1)).

  Example id_ext_value {Θ : Psh} {Z : CodePsh U El (elements Θ)} (KZ : KanStr Z) {n : nat}
    {x : GenEl (Γ := Θ) (cube n)} (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam Z x (ds_top (cube n))) (ω : Tube Z (wk x) ψ)
    (e1 : TubeEnd ω (tube_const (pfam_sub ψ b)) (inr true))
    (m : cart_cube) (g : hom m (cube n)) (u : ds_holds (ds_top (cube n)) g)
    : elv ((id_ext KZ xn b ω e1).1 m g u)
      = elv ((path_fill KZ xn b ω e1).1 m (cat_comp g (dim_inst n (inr false))) idpath)
    := elv_transport (fun w => cpsh_ob Z (m; w)) _ _.

  (** On [ψ], the extension is [a]. *)
  Lemma id_ext_agree {Θ : Psh} {Z : CodePsh U El (elements Θ)} (KZ : KanStr Z) {n : nat}
    {x : GenEl (Γ := Θ) (cube n)} (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam Z x (ds_top (cube n))) (a : PFam Z x ψ) (ω : Tube Z (wk x) ψ)
    (e : IsFibrePath (cpshmap_id Z) b a ω)
    : PAgree (A := Z) a (id_ext KZ xn b ω (snd e)).
  Proof.
    apply (cap_read_agree x (inr false)). intros m f h h'.
    exact ((fst e m f h h')^ @ path_fill_tube KZ xn b ω (snd e) m f h idpath).
  Qed.

  (** [ω̃] is a fibre path from [a'] to [b]. *)
  Lemma id_path_fibre {Θ : Psh} {Z : CodePsh U El (elements Θ)} (KZ : KanStr Z) {n : nat}
    {x : GenEl (Γ := Θ) (cube n)} (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam Z x (ds_top (cube n))) (ω : Tube Z (wk x) ψ)
    (e1 : TubeEnd ω (tube_const (pfam_sub ψ b)) (inr true))
    : IsFibrePath (cpshmap_id Z) b (id_ext KZ xn b ω e1) (path_fill KZ xn b ω e1).
  Proof.
    split.
    - intros m f h h0. apply elv_inj. symmetry.
      refine (id_ext_value KZ xn b ω e1 m _ h @ _).
      exact (elv_pfam (path_fill KZ xn b ω e1) (face0_map f h0)^ _ _).
    - intros m f h h1.
      refine ((path_fill_end KZ xn b ω e1 m f h1 h)^ @ _).
      exact (ap (b.1 m _) (path_ishprop _ _)).
  Qed.

  (** The extension of a restricted problem whose end and path have the
      values of [b] and [ω] at the composed maps is the extension of [ω]
      at the composed maps. *)
  Lemma id_ext_uniform {Θ : Psh} {Z : CodePsh U El (elements Θ)} (KZ : KanStr Z)
    {j n : nat} (h : hom (cube j) (cube n)) {x : GenEl (Γ := Θ) (cube n)} (xn : IsNaturalEl x)
    {ψ : DSieve (cube n)} (b : PFam Z x (ds_top (cube n))) (ω : Tube Z (wk x) ψ)
    (e1 : TubeEnd ω (tube_const (pfam_sub ψ b)) (inr true))
    (b' : PFam Z (genel_restrict h x) (ds_top (cube j)))
    (ω' : Tube Z (wk (genel_restrict h x)) (ds_pull ψ h))
    (e1' : TubeEnd ω' (tube_const (pfam_sub (ds_pull ψ h) b')) (inr true))
    (pb : forall m f hb hb', b'.1 m f hb' = b.1 m (cat_comp f h) hb)
    (pω : forall m f hw hw', elv (ω'.1 m f hw') = elv (ω.1 m (cat_comp f (cube_lift h)) hw))
    (m : cart_cube) (f : hom m (cube j)) (u : ds_holds (ds_top (cube n)) (cat_comp f h))
    (u' : ds_holds (ds_top (cube j)) f)
    : (id_ext KZ (isnaturalel_restrict h xn) b' ω' e1').1 m f u'
      = (id_ext KZ xn b ω e1).1 m (cat_comp f h) u.
  Proof.
    apply elv_inj.
    exact (cap_read_uniform h x (inr false)
             (pfam_mono (A := Z) (S' := ds_top (cube (S n))) (fun _ _ _ => idpath)
                (path_fill KZ xn b ω e1))
             (pfam_mono (A := Z) (S' := ds_top (cube (S j))) (fun _ _ _ => idpath)
                (path_fill KZ (isnaturalel_restrict h xn) b' ω' e1'))
             (fun m0 f0 _ _ => path_fill_uniform KZ h xn b ω e1 b' ω' e1' pb pω m0 f0)
             m f u u').
  Qed.

  (** * 3. The equivalence structure of the identity *)

  Definition id_equivstr {Θ : Psh} {Z : CodePsh U El (elements Θ)} (KZ : KanStr Z)
    : EquivStr (cpshmap_id Z)
    := {| eqv_el := fun n x xn ψ b a ω e => id_ext KZ xn b ω (snd e) ;
          eqv_path := fun n x xn ψ b a ω e => path_fill KZ xn b ω (snd e) ;
          eqv_el_agree := fun n x xn ψ b a ω e => id_ext_agree KZ xn b a ω e ;
          eqv_path_agree := fun n x xn ψ b a ω e => path_fill_tube KZ xn b ω (snd e) ;
          eqv_path_fibre := fun n x xn ψ b a ω e => id_path_fibre KZ xn b ω (snd e) ;
          eqv_el_uniform := fun j n h x xn ψ b a ω e b' a' ω' e' pb pa pω m f hb hb'
            => id_ext_uniform KZ h xn b ω (snd e) b' ω' (snd e') pb pω m f hb hb' ;
          eqv_path_uniform := fun j n h x xn ψ b a ω e b' a' ω' e' pb pa pω m f hw hw'
            => elv_pfam (path_fill KZ (isnaturalel_restrict h xn) b' ω' (snd e')) idpath hw'
                 idpath
               @ path_fill_uniform KZ h xn b ω (snd e) b' ω' (snd e') pb pω m f
               @ elv_pfam (path_fill KZ xn b ω (snd e)) idpath idpath hw |}.

  (** Its extension is the start of the fill, and its path the fill. *)
  Example id_equivstr_el {Θ : Psh} {Z : CodePsh U El (elements Θ)} (KZ : KanStr Z) {n : nat}
    (x : GenEl (Γ := Θ) (cube n)) (xn : IsNaturalEl x) (ψ : DSieve (cube n))
    (b : PFam Z x (ds_top (cube n))) (a : PFam Z x ψ) (ω : Tube Z (wk x) ψ)
    (e : IsFibrePath (cpshmap_id Z) b a ω)
    : eqv_el (id_equivstr KZ) x xn ψ b a ω e = id_ext KZ xn b ω (snd e)
    := idpath.

  Example id_equivstr_path {Θ : Psh} {Z : CodePsh U El (elements Θ)} (KZ : KanStr Z) {n : nat}
    (x : GenEl (Γ := Θ) (cube n)) (xn : IsNaturalEl x) (ψ : DSieve (cube n))
    (b : PFam Z x (ds_top (cube n))) (a : PFam Z x ψ) (ω : Tube Z (wk x) ψ)
    (e : IsFibrePath (cpshmap_id Z) b a ω)
    : eqv_path (id_equivstr KZ) x xn ψ b a ω e = path_fill KZ xn b ω (snd e)
    := idpath.

End IdEquivStr.

Arguments cpshmap_id {U El D} X.
Arguments id_ext {_ U El Θ Z} KZ {n x} xn {ψ} b ω e1.
Arguments id_ext_agree {_ U El Θ Z} KZ {n x} xn {ψ} b a ω e _ _ _ _.
Arguments id_path_fibre {_ U El Θ Z} KZ {n x} xn {ψ} b ω e1.
Arguments id_ext_uniform {_ U El Θ Z} KZ {j n} h {x} xn {ψ} b ω e1 b' ω' e1' pb pω m f u u'.
Arguments id_equivstr {_ U El Θ Z} KZ.
