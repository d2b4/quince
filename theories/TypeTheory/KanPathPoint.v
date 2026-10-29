(** Where the composite of a path problem is read, and the moves of
    values it needs. The composite in [A] lies over [[n + 2]]; at a map
    [f] of the face [z = r'] it is read at [path_point f], which lies in
    the face [z = r'] of the weakened problem, in the tube where [f]
    does, and at the ends of the path name in the faces [j = 0] and
    [j = 1]. A value of [A] moved along a loop of points is itself, a
    term moved between equal points is the term at the other one, and
    [A] along a map of points whose arrow is the identity is a move.

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    the proof of Theorem 5.15, (5.29), page 15: the composite is read
    at each point [i] of the path's direction.

    Contents:
    1. Where the composite is read
    2. Moving values

    Layer: TypeTheory.
    Dependencies: KanPathProblem, KanPathRead, PresheafPath, KanStructure,
    KanFamily, CubeCofibration, CubeSieve, CartesianCube, PresheafTypes,
    PresheafTerms; Categories Category, Functor, NaturalTransformation,
    Presheaf, Elements, RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafTerms KanFamily KanStructure PresheafPath KanPathRead KanPathProblem.

Section KanPathPoint.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (pathc : forall u0 u1 : U, (El u1 -> El u0) -> (El u1 -> El u0) -> El u0 -> El u0 -> U)
    (El_pathc : forall (u0 u1 : U) (f0 f1 : El u1 -> El u0) (a0 a1 : El u0),
        El (pathc u0 u1 f0 f1 a0 a1) <~> {p : El u1 & (f0 p = a0) * (f1 p = a1)}).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Context {Γ : Psh} (A : CodePsh U El (elements Γ)) {Δ : Psh} (s : NatTrans Δ Γ)
    (a0 a1 : PshTm U El cart_cube Δ (psh_ty_mor U El cart_cube s A)).

  Local Notation P := (psh_path_ty pathc El_pathc A s a0 a1).
  Local Notation As := (psh_ty_mor U El cart_cube s A).

  (** * 1. Where the composite is read *)

  Lemma path_point_comp {m k : cart_cube} {n : nat} (g : hom k m) (f : hom m (cube (S n)))
    : cat_comp (cube_lift g) (path_point f) = path_point (cat_comp g f).
  Proof.
    apply path_forall. intros [[i|[]]|[]]; cbn; try reflexivity;
      exact ((dim_subst_comp _ _ _)^ @ ap (dim_subst _) (cube_lift_wk g) @ dim_subst_comp _ _ _).
  Qed.

  (** [path_point f] lies in the face [z = r] when [f] does. *)
  Lemma path_point_holds {m : cart_cube} {n : nat} {r : dim_term n} {f : hom m (cube (S n))}
    (h : ds_holds (cap_sieve n r) f)
    : ds_holds (cap_sieve (S n) (dim_subst r (cube_wk n))) (path_point f).
  Proof.
    apply (snd (ds_holds_eq _ _ _)). pose proof (fst (ds_holds_eq _ _ _) h) as q. cbn in q |- *.
    refine (ap (fun z => dim_subst z (cube_wk _)) (q @ (dim_subst_comp r f (cube_wk n))^)
            @ (dim_subst_comp _ _ _)^ @ _).
    refine (_ @ dim_subst_comp r (cat_comp (path_point f) (cube_wk (S n))) (cube_wk n)
              @ dim_subst_comp (dim_subst r (cube_wk n)) (path_point f) (cube_wk (S n))).
    apply ap. apply path_forall. intro i. reflexivity.
  Qed.

  Lemma path_point_tube {m : cart_cube} {n : nat} {φ : DSieve (cube n)} {f : hom m (cube (S n))}
    (h : ds_holds (ds_pull φ (cube_wk n)) f)
    : ds_holds (ds_pull (path_cof φ) (cube_wk (S n))) (path_point f).
  Proof. apply (snd (ds_holds_or _ _ _)). left. exact (ds_closed _ (cube_wk (rkl_ob m)) f h). Qed.

  (** [path_point f] at the end [c] of the path name lies where [j = c]. *)
  Lemma path_point_end {m : cart_cube} {n : nat} (f : hom m (cube (S n))) (c : Bool)
    : ds_holds (ds_pull (ds_eq (dim_last n) (inr c)) (cube_wk (S n)))
        (cat_comp (dim_inst (rkl_ob m) (inr c)) (path_point f)).
  Proof. apply (snd (ds_holds_eq _ _ _)). reflexivity. Qed.

  Lemma path_point_end_line {m : cart_cube} {n : nat} (f : hom m (cube (S n))) (c : Bool)
    : cat_comp (cat_comp (dim_inst (rkl_ob m) (inr c)) (path_point f)) (cube_lift (cube_wk n)) = f.
  Proof.
    exact ((assoc _ _ _)^ @ ap (cat_comp _) (path_point_line f) @ assoc _ _ _
           @ ap (fun g => cat_comp g f) (dim_inst_wk _ _) @ id_left f).
  Qed.

  (** * 2. Moving values *)


  Lemma transport_term (a : PshTm U El cart_cube Δ As) {m : cart_cube} {y y' : Δ m}
    (p : y = y') (Q : s m y = s m y')
    : transport (fun w => El (cpsh_ob A (m; w))) Q (a.1 (m; y)) = a.1 (m; y').
  Proof.
    destruct p.
    exact (ap (fun e => transport (fun w => El (cpsh_ob A (m; w))) e _) (path_ishprop Q idpath)).
  Qed.

  Lemma transport_loop {m : cart_cube} {γ : Γ m} (p : γ = γ) (v : El (cpsh_ob A (m; γ)))
    : transport (fun w => El (cpsh_ob A (m; w))) p v = v.
  Proof. exact (ap (fun e => transport (fun w => El (cpsh_ob A (m; w))) e v) (path_ishprop p idpath)). Qed.

  (** [A] along a map of points whose arrow is the identity. *)
  Lemma cpsh_mor_idarrow {m : cart_cube} (g : hom m m) (pg : g = cat_id m) {γ δ : Γ m}
    (e : @fmor _ _ Γ m m g γ = δ) (q : γ = δ) (v : El (cpsh_ob A (m; γ)))
    : cpsh_mor A (a := (m; γ)) (b := (m; δ)) (g; e) v
      = transport (fun w => El (cpsh_ob A (m; w))) q v.
  Proof. destruct q. refine (_ @ cpsh_id A _ v). apply (cpsh_mor_arrow A). exact pg. Qed.

  (** A path moved to an equal point, read at [r]. *)
  Lemma path_at_transport {m : cart_cube} {y y' : Δ m} (p : y = y')
    (w : El (cpsh_ob P (m; y))) (r : dim_term (rkl_ob m))
    : path_at pathc El_pathc A (transport (fun d => El (cpsh_ob P (m; d))) p w) r
      = transport (fun d => El (cpsh_ob A (m; d))) (ap (s m) p) (path_at pathc El_pathc A w r).
  Proof. destruct p. reflexivity. Qed.

End KanPathPoint.

Arguments transport_term {_ U El Γ} A {Δ} s a {m y y'} p Q.
Arguments transport_loop {_ U El Γ} A {m γ} p v.
Arguments cpsh_mor_idarrow {_ U El Γ} A {m} g pg {γ δ} e q v.
Arguments path_at_transport {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1 {m y y'} p w r.
