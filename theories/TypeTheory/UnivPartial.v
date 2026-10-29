(** Partial elements of the universe of small fibrant types. A sieve
    [S] of [c] is a cofibration on [y c], [f ↦ S f], and the points of
    [y c, S] at [m] are the [f : m → c] in [S]. A partial element of the
    universe on [S], over a natural line, is then a map from [y c, S]
    to the presheaf of small fibrant types, and decoding it gives a
    small type over [y c, S] with a Kan structure. For a tube on [φ]
    over a line at [[n + 1]] this is a Kan type [E] over [y[n + 1], φ
    wk]; the line [f ↦ f ⊕ 1] from [y[n], φ] into it, with the ends
    [r] of the terms of [[n]], reads [E] at either end of the line.

    Original over FibDecode and LineEnds, following Cohen, Coquand,
    Huber and Mörtberg, "Cubical type theory", TYPES 2015 (LIPIcs 69,
    2018), arXiv 1611.02108v1, section 8.2, page 21: "For [T ∈ Ter(Γ;
    U)] we can define decoding [El T ∈ FTy₀(Γ)] by [(El T)ρ = (Tρ)
    id_I]", applied here to the context [y c, S].

    Contents:
    1. A sieve as a cofibration
    2. A partial element of the universe as a map
    3. The decoded Kan type
    4. The line of a sieve and its ends

    Layer: TypeTheory.
    Dependencies: FibDecode, FibUniverse, LineEnds, KanStructure,
    KanFamily, PresheafCofType, PresheafCwF, PresheafTypes,
    CubeCofibration, CubeSieve, CartesianCube; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements, Yoneda; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCwF PresheafCofType KanFamily KanStructure KanSubst LineEnds FibUniverse FibDecode.

Section UnivPartial.

  Context `{Funext} (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true)).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).
  Local Notation F := (fib_presheaf U0 El0).
  Local Notation Restr := (psh_restrict U0 El0 cofc El_cofc).

  #[local] Instance ishprop_El0_cofc (b : Bool) : IsHProp (El0 (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (** * 1. A sieve as a cofibration *)

  (** [f ↦ S f], the sieve [S] of [c] as a cofibration on [y c]. *)
  Definition ds_cof {c : cart_cube} (S : DSieve c) : NatTrans (y c) cof_psh.
  Proof.
    snapply (Build_NatTrans _ _ (y c) cof_psh (fun d f => ds_pull S f)).
    intros d e g. apply path_forall; intro f. exact (ap10 (ds_pull_comp c d e f g) S).
  Defined. (* data: the restricted contexts below are over it *)

  Example ds_cof_value {c d : cart_cube} (S : DSieve c) (f : hom d c)
    : ds_cof S d f = ds_pull S f := idpath.

  (** [S f] holds where [f] lies in [S]. *)
  Lemma ds_cof_at {c : cart_cube} (S : DSieve c) {m : cart_cube} (f : hom m c)
    : cof_at (ds_cof S) ((m; f) : elements (y c)) = ds_mem S f.
  Proof. exact (ap (ds_mem S) (id_left f)). Qed.

  (** The map of a point of [y c, S] lies in [S]. *)
  Definition cof_holds {c : cart_cube} (S : DSieve c) {m : cart_cube}
    (z : Restr (y c) (ds_cof S) m) : ds_holds S z.1
    := (ds_cof_at S z.1)^ @ El_cofc _ z.2.

  (** The point of [y c, S] at a map in [S]. *)
  Definition cof_point {c : cart_cube} (S : DSieve c) {m : cart_cube} (f : hom m c)
    (p : ds_holds S f) : Restr (y c) (ds_cof S) m
    := (f; (El_cofc _)^-1 (ds_cof_at S f @ p)).

  Example cof_point_map {c : cart_cube} (S : DSieve c) {m : cart_cube} (f : hom m c)
    (p : ds_holds S f) : (cof_point S f p).1 = f := idpath.

  (** * 2. A partial element of the universe as a map *)

  Context (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c).

  Local Notation UTy Γ := (fib_univ_ty U0 El0 U El uf e_uf Γ).

  (** [z ↦ t z], the value of [t] at the map of [z]. *)
  Definition upart_at {Γ : Psh} {c : cart_cube} {x : GenEl (Γ := Γ) c} {S : DSieve c}
    (t : PFam (UTy Γ) x S) (m : cart_cube) (z : Restr (y c) (ds_cof S) m) : fib_ob U0 El0 m
    := e_uf m (t.1 m z.1 (cof_holds S z)).

  (** Over a natural line, natural. *)
  Definition upart {Γ : Psh} {c : cart_cube} {x : GenEl (Γ := Γ) c} (xn : IsNaturalEl x)
    {S : DSieve c} (t : PFam (UTy Γ) x S) : NatTrans (Restr (y c) (ds_cof S)) F.
  Proof.
    snapply (Build_NatTrans _ _ (Restr (y c) (ds_cof S)) F (upart_at t)).
    intros m k g. apply path_forall; intro z.
    exact (ap (e_uf k) (t.2 m k g z.1 _ _ _ (xn m k g z.1) idpath)^ @ eisretr _ _).
  Defined. (* data: the decoded type computes by it *)

  Example upart_value {Γ : Psh} {c : cart_cube} {x : GenEl (Γ := Γ) c} (xn : IsNaturalEl x)
    {S : DSieve c} (t : PFam (UTy Γ) x S) (m : cart_cube) (z : Restr (y c) (ds_cof S) m)
    : upart xn t m z = e_uf m (t.1 m z.1 (cof_holds S z)) := idpath.

  (** * 3. The decoded Kan type *)

  (** [(El t)z = (t z) id], a small type over [y c, S]. *)
  Definition upart_ty {Γ : Psh} {c : cart_cube} {x : GenEl (Γ := Γ) c} (xn : IsNaturalEl x)
    {S : DSieve c} (t : PFam (UTy Γ) x S) : CodePsh U0 El0 (elements (Restr (y c) (ds_cof S)))
    := psh_ty_mor U0 El0 cart_cube (upart xn t) (fib_el U0 El0).

  Example upart_ty_ob {Γ : Psh} {c : cart_cube} {x : GenEl (Γ := Γ) c} (xn : IsNaturalEl x)
    {S : DSieve c} (t : PFam (UTy Γ) x S) (m : cart_cube) (z : Restr (y c) (ds_cof S) m)
    : cpsh_ob (upart_ty xn t) (m; z) = cpsh_ob (e_uf m (t.1 m z.1 (cof_holds S z))).1 (m; cat_id m)
    := idpath.

  Definition upart_kan {Γ : Psh} {c : cart_cube} {x : GenEl (Γ := Γ) c} (xn : IsNaturalEl x)
    {S : DSieve c} (t : PFam (UTy Γ) x S) : KanStr (upart_ty xn t)
    := fib_decode_kan U0 El0 (upart xn t).

  Example upart_kan_value {Γ : Psh} {c : cart_cube} {x : GenEl (Γ := Γ) c}
    (xn : IsNaturalEl x) {S : DSieve c} (t : PFam (UTy Γ) x S)
    : upart_kan xn t = kan_subst (upart xn t) (fib_el U0 El0) (fib_el_kan U0 El0) := idpath.

  (** * 4. The line of a sieve and its ends *)

  (** [f ⊕ 1] lies in [φ wk] where [f] lies in [φ]. *)
  Definition lift_holds {k n : nat} (φ : DSieve (cube n)) (f : hom (cube k) (cube n))
    (p : ds_holds φ f) : ds_holds (ds_pull φ (cube_wk n)) (cube_lift f)
    := transport (fun g => ds_mem φ g = true) (cube_lift_wk f)^ (ds_closed φ (cube_wk k) f p).

  Example lift_holds_mem {k n : nat} (φ : DSieve (cube n)) (f : hom (cube k) (cube n))
    (p : ds_holds φ f)
    : ds_mem φ (cat_comp (cube_lift f) (cube_wk n)) = true := lift_holds φ f p.

  (** [f ↦ f ⊕ 1], from [y[n], φ] to [y[n + 1], φ wk]. *)
  Definition cube_line_at {n : nat} (φ : DSieve (cube n)) (k : nat)
    (z : Restr (y (cube n)) (ds_cof φ) (cube k))
    : Restr (y (cube (S n))) (ds_cof (ds_pull φ (cube_wk n))) (cube (S k))
    := cof_point _ (cube_lift z.1) (lift_holds φ z.1 (cof_holds φ z)).

  Definition cube_line {n : nat} (φ : DSieve (cube n))
    : CtxLine (Restr (y (cube n)) (ds_cof φ))
        (Restr (y (cube (S n))) (ds_cof (ds_pull φ (cube_wk n)))).
  Proof.
    snapply (Build_CtxLine (cube_line_at φ)).
    intros k j h z. apply path_sigma_hprop. exact (cube_lift_comp h z.1).
  Defined. (* data: the ends of the line compute by it *)

  Example cube_line_map {n : nat} (φ : DSieve (cube n)) (k : nat)
    (z : Restr (y (cube n)) (ds_cof φ) (cube k))
    : (cl_at (cube_line φ) k z).1 = cube_lift z.1 := idpath.

  (** The end [r f] at the point [f], for a term [r] of [[n]]. *)
  Definition de_term {n : nat} (φ : DSieve (cube n)) (r : dim_term n)
    : DimEnd (Restr (y (cube n)) (ds_cof φ))
    := Build_DimEnd (Γ := Restr (y (cube n)) (ds_cof φ))
         (fun k (z : Restr (y (cube n)) (ds_cof φ) (cube k)) => dim_subst r z.1)
         (fun k j h z => dim_subst_comp r h z.1).

  Example de_term_at {n : nat} (φ : DSieve (cube n)) (r : dim_term n) (k : nat)
    (z : Restr (y (cube n)) (ds_cof φ) (cube k))
    : de_at (de_term φ r) k z = dim_subst r z.1 := idpath.

  (** [E(r)]: the Kan type of a tube on [φ], read at the end [r] of the
      line of [φ]. *)
  Definition tube_end_ty {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))}
    (xn : IsNaturalEl x) {φ : DSieve (cube n)} (t : Tube (UTy Γ) x φ) (r : dim_term n)
    : CodePsh U0 El0 (elements (Restr (y (cube n)) (ds_cof φ)))
    := cl_ty (cube_line φ) (upart_ty xn t) (de_term φ r).

  Example tube_end_ty_ob {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))}
    (xn : IsNaturalEl x) {φ : DSieve (cube n)} (t : Tube (UTy Γ) x φ) (r : dim_term n)
    (k : nat) (z : Restr (y (cube n)) (ds_cof φ) (cube k))
    : cpsh_ob (tube_end_ty xn t r) (cube k; z)
      = cpsh_ob (upart_ty xn t)
          (cube k; fmor (Restr (y (cube (S n))) (ds_cof (ds_pull φ (cube_wk n))))
                     (dim_inst k (dim_subst r z.1)) (cl_at (cube_line φ) k z))
    := idpath.

  Definition tube_end_kan {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))}
    (xn : IsNaturalEl x) {φ : DSieve (cube n)} (t : Tube (UTy Γ) x φ) (r : dim_term n)
    : KanStr (tube_end_ty xn t r)
    := cl_kan (cube_line φ) (upart_ty xn t) (de_term φ r) (upart_kan xn t).

  Example tube_end_kan_value {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))}
    (xn : IsNaturalEl x) {φ : DSieve (cube n)} (t : Tube (UTy Γ) x φ) (r : dim_term n)
    : tube_end_kan xn t r
      = kan_subst (cl_end (cube_line φ) (de_term φ r)) (upart_ty xn t) (upart_kan xn t)
    := idpath.

End UnivPartial.
