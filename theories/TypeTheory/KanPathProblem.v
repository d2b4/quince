(** The composition problem in [A] that a composition problem in a path
    type gives. A family of paths over a line [y] of [Δ] is read at a
    name [j] as a family of [A] over [s ∘ y]: at [f], the path at [f]
    taken at the point [f j] of its direction. A problem in
    [Path(s, a0, a1)] over a line [x] of [[n + 1]] becomes one in [A]
    over [[n + 2]], whose names are the old ones, the path name [j] and
    the direction [z]: the line is [s ∘ x] with [j] forgotten, the tube is
    the old tube read at [j] joined with [a0] where [j = 0] and [a1]
    where [j = 1], and the cap is the old cap read at [j]. The three
    parts of the tube agree, and the tube agrees with the cap, by the
    end conditions of the paths.

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Theorem 5.15, (5.26), page 14, and its proof, (5.29), page 15: the
    fibration structure on [Path A] composes in [A] over
    [φ ∨ i = 0 ∨ i = 1] with the join [f' ∪ f0 ∪ f1] of the tube read at
    the path name and the two ends.

    Contents:
    1. The problem in [A]
    2. Where the composite is read

    Layer: TypeTheory.
    Dependencies: KanPathRead, PresheafPath, KanJoin, KanSubst, KanStructure,
    KanFamily, CubeCofibration, CubeSieve, CartesianCube, PresheafTypes,
    PresheafTerms; Categories Category, Functor, NaturalTransformation,
    Presheaf, Elements, RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafTerms KanFamily KanStructure KanSubst KanJoin PresheafPath KanPathRead.

Section KanPathProblem.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (pathc : forall u0 u1 : U, (El u1 -> El u0) -> (El u1 -> El u0) -> El u0 -> El u0 -> U)
    (El_pathc : forall (u0 u1 : U) (f0 f1 : El u1 -> El u0) (a0 a1 : El u0),
        El (pathc u0 u1 f0 f1 a0 a1) <~> {p : El u1 & (f0 p = a0) * (f1 p = a1)}).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Context {Γ : Psh} (A : CodePsh U El (elements Γ)) {Δ : Psh} (s : NatTrans Δ Γ)
    (a0 a1 : PshTm U El cart_cube Δ (psh_ty_mor U El cart_cube s A)).

  Local Notation P := (psh_path_ty pathc El_pathc A s a0 a1).
  Local Notation As := (psh_ty_mor U El cart_cube s A).

  (** * 1. The problem in [A] *)

  Section Problem.

    Context {n : nat} (x : GenEl (Γ := Δ) (cube (S n))) (xn : IsNaturalEl x) (r : dim_term n)
      (φ : DSieve (cube n)) (t : Tube P x φ) (b : Cap P x r) (ag : PAgree (A := P) t b).

    (** [x] with the path name [j], the penultimate one, forgotten. *)
    Local Notation x' := (genel_restrict (cube_lift (cube_wk n)) x).
    Local Notation xn' := (isnaturalel_restrict (cube_lift (cube_wk n)) xn).

    (** The path name [j] of [[n + 2]]. *)
    Definition path_name (n : nat) : dim_term (S (S n)) := dim_subst (dim_last n) (cube_wk (S n)).

    Example path_name_value : path_name 0 = inl (inl (inr tt)) := idpath.

    Definition path_line : GenEl (Γ := Γ) (cube (S (S n))) := genel_push s x'.

    Example path_line_value (m : cart_cube) (g : hom m (cube (S (S n))))
      : path_line m g = s m (x m (cat_comp g (cube_lift (cube_wk n)))) := idpath.

    Lemma isnaturalel_path_line : IsNaturalEl path_line.
    Proof. exact (isnaturalel_push s xn'). Qed.

    (** [φ ∨ (j = 0) ∨ (j = 1)]. *)
    Definition path_cof : DSieve (cube (S n))
      := ds_or (ds_pull φ (cube_wk n))
           (ds_or (ds_eq (dim_last n) (inr false)) (ds_eq (dim_last n) (inr true))).

    Definition path_end_tube (e : Bool)
      : PFam A path_line (ds_pull (ds_eq (dim_last n) (inr e)) (cube_wk (S n))).
    Proof.
      refine (pfam_mono _ (path_end A s a0 a1 (c := cube (S (S n))) (path_name n) xn' e)).
      intros m f h. apply (snd (ds_holds_eq _ _ f)).
      refine (_ @ fst (ds_holds_eq _ _ _) h). exact (dim_subst_comp _ f _)^.
    Defined. (* data: the ends of the tube are composed *)

    Lemma pagree_end_tube (e : Bool) {T : DSieve (cube (S (S n)))} (w : PFam P x' T)
      : PAgree (A := A) (path_end_tube e) (path_read pathc El_pathc A s a0 a1 (c := cube (S (S n))) (path_name n) xn' w).
    Proof.
      exact (pagree_mono _ (fun _ _ h => h)
               (pagree_end_read pathc El_pathc A s a0 a1 (c := cube (S (S n))) (path_name n) xn' e w)).
    Qed.

    Lemma pagree_end_tubes : PAgree (A := A) (path_end_tube false) (path_end_tube true).
    Proof. exact (pagree_mono _ _ (pagree_ends A s a0 a1 (c := cube (S (S n))) (path_name n) xn')). Qed.

    (** [a0] where [j = 0] and [a1] where [j = 1]. *)
    Definition path_ends
      : PFam A path_line (ds_or (ds_pull (ds_eq (dim_last n) (inr false)) (cube_wk (S n)))
                            (ds_pull (ds_eq (dim_last n) (inr true)) (cube_wk (S n))))
      := pfam_join (path_end_tube false) (path_end_tube true) pagree_end_tubes.

    Definition path_tube : Tube A path_line path_cof
      := pfam_join (path_read pathc El_pathc A s a0 a1 (c := cube (S (S n))) (path_name n) xn'
                      (tube_restrict (cube_wk n) t))
           path_ends
           (pagree_sym (pagree_join _ _ _ (pagree_end_tube false _) (pagree_end_tube true _))).

    Definition path_cap : Cap A path_line (dim_subst r (cube_wk n))
      := path_read pathc El_pathc A s a0 a1 (c := cube (S (S n))) (path_name n) xn' (cap_restrict (A := P) (cube_wk n) b).

    Example path_cap_value (m : cart_cube) (g : hom m (cube (S (S n))))
      (h : ds_holds (cap_sieve (S n) (dim_subst r (cube_wk n))) g)
      : path_cap.1 m g h
        = path_at pathc El_pathc A ((cap_restrict (A := P) (cube_wk n) b).1 m g h) (dim_subst (path_name n) g)
      := idpath.

    Lemma path_agree : PAgree (A := A) path_tube path_cap.
    Proof.
      intros m f h h'.
      exact (pagree_join _ _ _ (pagree_read pathc El_pathc A s a0 a1 _ xn' (pagree_tube_cap (A := P) (cube_wk n) ag))
               (pagree_join _ _ _ (pagree_end_tube false _) (pagree_end_tube true _)) m f h h').
    Qed.

  End Problem.

  (** * 2. Where the composite is read *)

  (** [f] at the old names and [z], weakened, with [j] the new name: the
      map at which the composite is read as a path over [f]. *)
  Definition path_point {m : cart_cube} {n : nat} (f : hom m (cube (S n)))
    : hom (cube (S (rkl_ob m))) (cube (S (S n)))
    := fun i => match i with
         | inl (inl i') => dim_subst (f (inl i')) (cube_wk (rkl_ob m))
         | inl (inr _) => inl (inr tt)
         | inr _ => dim_subst (f (inr tt)) (cube_wk (rkl_ob m))
         end.

  Example path_point_name {m : cart_cube} {n : nat} (f : hom m (cube (S n)))
    : dim_subst (path_name n) (path_point f) = inl (inr tt) := idpath.

  Lemma path_point_line {m : cart_cube} {n : nat} (f : hom m (cube (S n)))
    : cat_comp (path_point f) (cube_lift (cube_wk n)) = cat_comp (cube_wk (rkl_ob m)) f.
  Proof. apply path_forall. intros [i|[]]; reflexivity. Qed.

End KanPathProblem.
Arguments path_end_tube {_ U El Γ} A {Δ} s a0 a1 {n} x xn e.
Arguments pagree_end_tube {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1 {n} x xn e {T} w
  _ _ _ _.
Arguments path_ends {_ U El Γ} A {Δ} s a0 a1 {n} x xn.
Arguments path_tube {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1 {n} x xn φ t.
Arguments path_cap {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1 {n} x xn r b.
Arguments path_agree {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1 {n} x xn r φ t b ag _ _ _ _.
