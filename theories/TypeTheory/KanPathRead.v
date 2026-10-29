(** Families of paths read as families of the underlying type. A path
    over a point of [Γ] is an element of [A] over the point weakened by
    one name, its direction; read at a dimension term [r] it is its
    restriction along [r] for the direction, and at the ends [0] and [1]
    it is its end points. A family of paths over a line [y] of [Δ] read
    at a name [j] is the family of [A] over [s ∘ y] whose value at [f] is
    the path at [f] read at [f j]; it is natural because the paths are,
    and where [f j] is an end it agrees with the terms [a0] and [a1]
    along [y].

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Theorem 5.15, (5.26) and (5.27), page 14, and (4.1), page 6: a path
    [p : a0 ~ a1] is applied to points of the interval, with [p 0 = a0]
    and [p 1 = a1].

    Contents:
    1. Paths read at a name
    2. The ends

    Layer: TypeTheory.
    Dependencies: PresheafPath, KanSubst, KanFamily, CubeCofibration,
    CubeSieve, CartesianCube, PresheafTypes, PresheafTerms; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements,
    RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafTerms KanFamily KanSubst PresheafPath.

Section KanPathRead.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (pathc : forall u0 u1 : U, (El u1 -> El u0) -> (El u1 -> El u0) -> El u0 -> El u0 -> U)
    (El_pathc : forall (u0 u1 : U) (f0 f1 : El u1 -> El u0) (a0 a1 : El u0),
        El (pathc u0 u1 f0 f1 a0 a1) <~> {p : El u1 & (f0 p = a0) * (f1 p = a1)}).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Context {Γ : Psh} (A : CodePsh U El (elements Γ)) {Δ : Psh} (s : NatTrans Δ Γ)
    (a0 a1 : PshTm U El cart_cube Δ (psh_ty_mor U El cart_cube s A)).

  Local Notation P := (psh_path_ty pathc El_pathc A s a0 a1).
  Local Notation As := (psh_ty_mor U El cart_cube s A).

  (** * 1. Paths read at a name *)

  Lemma dim_inst_lift_subst {k n : nat} (g : hom (cube k) (cube n)) (r : dim_term n)
    : cat_comp (dim_inst k (dim_subst r g)) (cube_lift g) = cat_comp g (dim_inst n r).
  Proof.
    apply path_forall. intros [i|[]]; cbn; [|reflexivity].
    destruct (g i) as [l|c]; reflexivity.
  Qed.

  (** The path [w] over [e] at the point [r] of its direction. *)
  Definition path_at {e : elements Γ} {b0 b1 : El (cpsh_ob A e)}
    (w : El (path_code pathc A e b0 b1)) (r : dim_term (rkl_ob e.1)) : El (cpsh_ob A e)
    := cpsh_mor A (line_at e r) (El_path_code El_pathc A e b0 b1 w).1.

  Example path_at_value {e : elements Γ} {b0 b1 : El (cpsh_ob A e)}
    (w : El (path_code pathc A e b0 b1)) (r : dim_term (rkl_ob e.1))
    : path_at w r = cpsh_mor A (line_at e r) (El_path_code El_pathc A e b0 b1 w).1 := idpath.

  (** At an end of its direction a path is the end point. *)
  Lemma path_at_end {e : elements Γ} {b0 b1 : El (cpsh_ob A e)}
    (w : El (path_code pathc A e b0 b1)) {r : dim_term (rkl_ob e.1)} (c : Bool)
    (q : r = inr c) : path_at w r = if c then b1 else b0.
  Proof.
    refine (ap (path_at w) q @ _). destruct c; [exact (snd (El_path_code El_pathc A e b0 b1 w).2)
                            | exact (fst (El_path_code El_pathc A e b0 b1 w).2)].
  Qed.

  Section Read.

    Context {c : cart_cube} (j : dim_term (rkl_ob c)) {y : GenEl (Γ := Δ) c}
      (yn : IsNaturalEl y).

    (** [f ↦ w f] at the point [f j]. *)
    Definition path_read {S : DSieve c} (w : PFam P y S) : PFam A (genel_push s y) S.
    Proof.
      exists (fun m f h => path_at (w.1 m f h) (dim_subst j f)).
      intros m k g f f' h h' e q. destruct q. unfold path_at.
      refine (_ @ ap (fun z => cpsh_mor A (line_at _ _) (El_path_code El_pathc A _ _ _ z).1)
                    (w.2 m k g f _ h h' (yn m k g f) idpath)).
      refine (_ @ ap (fun z => cpsh_mor A (line_at _ _) z.1) (eisretr _ _)^).
      refine ((cpsh_comp A _ _ _)^ @ _ @ cpsh_comp A _ _ _).
      apply (cpsh_mor_arrow A). cbn.
      refine (_ @ ap (fun r => cat_comp (dim_inst _ r) (cube_lift g)) (dim_subst_comp j g f)^).
      exact (dim_inst_lift_subst g _)^.
    Defined. (* data: the read family is a tube that is composed *)

    Example path_read_value {S : DSieve c} (w : PFam P y S) (m : cart_cube) (f : hom m c)
      (h : ds_holds S f) : (path_read w).1 m f h = path_at (w.1 m f h) (dim_subst j f)
      := idpath.

    Lemma pagree_read {S S' : DSieve c} {w : PFam P y S} {w' : PFam P y S'} (a : PAgree w w')
      : PAgree (path_read w) (path_read w').
    Proof. intros m f h h'. exact (ap (fun z => path_at z _) (a m f h h')). Qed.

    (** * 2. The ends *)

    (** The term [a] along [y], as a family of [A] over [s ∘ y]. *)
    Definition pfam_term (a : PshTm U El cart_cube Δ As) : PFam A (genel_push s y) (ds_top c).
    Proof.
      refine (pfam_push s A yn (S := ds_top c) (_ : PFam As y (ds_top c))).
      exists (fun m f _ => a.1 (m; y m f)).
      intros m k g f f' h h' e q. exact (a.2 (m; y m f) (k; y k f') (g; e)).
    Defined. (* data: the ends of the tube are composed *)

    Example pfam_term_value (a : PshTm U El cart_cube Δ As) (m : cart_cube) (f : hom m c)
      : (pfam_term a).1 m f idpath = a.1 (m; y m f) := idpath.

    (** The end [c] of the paths, where [j = c]. *)
    Definition path_end (b : Bool) : PFam A (genel_push s y) (ds_eq j (inr b))
      := pfam_mono (S := ds_eq j (inr b)) (S' := ds_top c) (fun _ _ _ => idpath)
           (pfam_term (if b then a1 else a0)).

    Lemma pagree_end_read (b : Bool) {S : DSieve c} (w : PFam P y S)
      : PAgree (path_end b) (path_read w).
    Proof.
      intros m f h h'.
      change ((if b then a1 else a0).1 (m; y m f) = path_at (w.1 m f h') (dim_subst j f)).
      refine (_ @ (path_at_end (w.1 m f h') b (fst (ds_holds_eq _ _ f) h))^).
      destruct b; reflexivity.
    Qed.

    Lemma pagree_ends : PAgree (path_end false) (path_end true).
    Proof.
      intros m f h h'.
      pose ((fst (ds_holds_eq _ _ f) h)^ @ fst (ds_holds_eq _ _ f) h') as p.
      exact (Empty_rec (false_ne_true (ap (fun z : _ + Bool =>
                                             match z with inr b => b | inl _ => false end) p))).
    Qed.

  End Read.

End KanPathRead.

Arguments path_at {_ U El} pathc El_pathc {Γ} A {e b0 b1} w r.
Arguments path_at_end {_ U El} pathc El_pathc {Γ} A {e b0 b1} w {r} c q.
Arguments path_read {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1 {c} j {y} yn {S} w.
Arguments pagree_read {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1 {c} j {y} yn {S S' w w'} a
  _ _ _ _.
Arguments pfam_term {_ U El Γ} A {Δ} s {c y} yn a.
Arguments path_end {_ U El Γ} A {Δ} s a0 a1 {c} j {y} yn b.
Arguments pagree_end_read {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1 {c} j {y} yn b {S} w
  _ _ _ _.
Arguments pagree_ends {_ U El Γ} A {Δ} s a0 a1 {c} j {y} yn _ _ _ _.
