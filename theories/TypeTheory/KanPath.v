(** Path types of fibrant types are fibrant. The composite of a problem
    in [Path(s, a0, a1)] is [KanPathComp]'s; it is uniform because the
    problem in [A] that the restriction along [h] of a path problem gives
    is the restriction along [cube_lift h] of the problem in [A] it gives,
    up to the paths of points [cube_lift (cube_lift h) · π = π ·
    cube_lift h], where [π] forgets the path name, and composition in
    [A] is uniform.

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Theorem 5.15, (5.26), page 14, and its proof, (5.29), page 15: if
    [A] has a fibration structure then so has [Path A]. Their fibration
    structures are over any path [p : I → Γ] (Definition 5.7, page 10);
    over the cubes the composite's uniformity is proved here, as for Σ
    ([KanSigma]) and Π ([KanPi]).

    Contents:
    1. The restricted problem
    2. Uniformity
    3. The Kan structure

    Layer: TypeTheory.
    Dependencies: KanPathComp, KanPathPoint, KanPathProblem, KanPathRead,
    PresheafPath, KanJoin, KanFill, KanSubst, KanStructure, KanFamily,
    CubeCofibration, CubeSieve, CartesianCube, PresheafTypes,
    PresheafTerms; Categories Category, Functor, NaturalTransformation,
    Presheaf, Elements, RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafTerms KanFamily KanStructure KanSubst KanFill KanJoin PresheafPath KanPathRead
  KanPathProblem KanPathPoint KanPathComp.

Section KanPath.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (pathc : forall u0 u1 : U, (El u1 -> El u0) -> (El u1 -> El u0) -> El u0 -> El u0 -> U)
    (El_pathc : forall (u0 u1 : U) (f0 f1 : El u1 -> El u0) (a0 a1 : El u0),
        El (pathc u0 u1 f0 f1 a0 a1) <~> {p : El u1 & (f0 p = a0) * (f1 p = a1)}).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Context {Γ : Psh} (A : CodePsh U El (elements Γ)) {Δ : Psh} (s : NatTrans Δ Γ)
    (a0 a1 : PshTm U El cart_cube Δ (psh_ty_mor U El cart_cube s A)).

  Local Notation P := (psh_path_ty pathc El_pathc A s a0 a1).
  Local Notation trA m := (transport (fun w => El (cpsh_ob A (m; w)))).

  (** * 1. The restricted problem *)

  Lemma path_point_lift {m : cart_cube} {j n : nat} (h : hom (cube j) (cube n))
    (f : hom m (cube (S j)))
    : cat_comp (path_point f) (cube_lift (cube_lift h)) = path_point (cat_comp f (cube_lift h)).
  Proof.
    apply path_forall. intros [[i|[]]|[]]; cbn; try reflexivity.
    refine ((dim_subst_comp (dim_subst (h i) (cube_wk j)) (path_point f) (cube_wk (S j)))^
            @ (dim_subst_comp (h i) (cat_comp (path_point f) (cube_wk (S j))) (cube_wk j))^ @ _).
    refine (_ @ dim_subst_comp (h i) (cube_wk (rkl_ob m)) (cat_comp f (cube_wk j))
              @ ap (fun z => dim_subst z (cube_wk (rkl_ob m))) (dim_subst_comp (h i) f (cube_wk j))).
    apply ap. apply path_forall. intro i'. reflexivity.
  Qed.

  Lemma dim_subst_lift_wk {j n : nat} (h : hom (cube j) (cube n)) (r : dim_term n)
    : dim_subst (dim_subst r (cube_wk n)) (cube_lift h) = dim_subst (dim_subst r h) (cube_wk j).
  Proof.
    exact ((dim_subst_comp r (cube_lift h) (cube_wk n))^ @ ap (dim_subst r) (cube_lift_wk h)
           @ dim_subst_comp r (cube_wk j) h).
  Qed.

  Lemma path_cof_pull {j n : nat} (h : hom (cube j) (cube n)) (φ : DSieve (cube n))
    : ds_pull (path_cof φ) (cube_lift h) = path_cof (ds_pull φ h).
  Proof.
    apply path_dsieve. intros d g. cbn.
    apply (ap (fun z => orb z _)). apply (ap (ds_mem φ)).
    exact ((assoc _ _ _)^ @ ap (cat_comp g) (cube_lift_wk h) @ assoc _ _ _).
  Qed.

  Section Restrict.

    Context {j n : nat} (h : hom (cube j) (cube n)) (x : GenEl (Γ := Δ) (cube (S n)))
      (xn : IsNaturalEl x).

    Local Notation xh := (genel_restrict (cube_lift h) x).
    Local Notation xnh := (isnaturalel_restrict (cube_lift h) xn).

    Lemma path_line_restrict {m : cart_cube} (g : hom m (cube (S (S j))))
      : cat_comp (cat_comp g (cube_lift (cube_lift h))) (cube_lift (cube_wk n))
        = cat_comp (cat_comp g (cube_lift (cube_wk j))) (cube_lift h).
    Proof. exact ((assoc _ _ _)^ @ ap (cat_comp g) (cube_lift_lift_wk h) @ assoc _ _ _). Qed.

    (** The points of the restricted line and of the line of the restriction. *)
    Definition path_line_pt (m : cart_cube) (g : hom m (cube (S (S j))))
      : genel_restrict (cube_lift (cube_lift h)) (path_line s x) m g = path_line s xh m g
      := ap (s m) (ap (x m) (path_line_restrict g)).

    Lemma read_restrict {T : DSieve (cube (S n))} (w : PFam P x T) {m : cart_cube}
      (g : hom m (cube (S (S j))))
      (hA : ds_holds T (cat_comp (cat_comp g (cube_lift (cube_lift h))) (cube_lift (cube_wk n))))
      (hB : ds_holds T (cat_comp (cat_comp g (cube_lift (cube_wk j))) (cube_lift h)))
      : path_at pathc El_pathc A (w.1 _ _ hB) (dim_subst (path_name j) g)
        = trA m (path_line_pt m g)
            (path_at pathc El_pathc A (w.1 _ _ hA)
               (dim_subst (path_name n) (cat_comp g (cube_lift (cube_lift h))))).
    Proof.
      rewrite (pfam_value_path (A := P) w (path_line_restrict g) hA hB).
      exact (path_at_transport pathc El_pathc A s a0 a1 _ _ _).
    Qed.

    Context (r : dim_term n) (φ : DSieve (cube n)) (t : Tube P x φ) (b : Cap P x r)
      (ag : PAgree (A := P) t b).

    (** The parts of the tube of (5.29): the old tube, and the ends. *)
    Local Notation Rs k ψ := (ds_pull (ds_pull ψ (cube_wk k)) (cube_wk (S k))).
    Local Notation Es k c := (ds_pull (ds_eq (dim_last k) (inr c)) (cube_wk (S k))).

    Lemma path_tube_restrict (m : cart_cube) (g : hom m (cube (S (S j)))) hh hh'
      : (path_tube pathc El_pathc A s a0 a1 xh xnh (ds_pull φ h) (tube_restrict (A := P) h t)).1
          m g hh'
        = trA m (path_line_pt m g)
            ((tube_restrict (A := A) (cube_lift h)
                (path_tube pathc El_pathc A s a0 a1 x xn φ t)).1 m g hh).
    Proof.
      unfold path_tube. cbn [tube_restrict pfam_mono pfam_restrict pr1].
      destruct (fst (ds_holds_or _ _ _) hh') as [hR | hE].
      - assert (E : cat_comp (cat_comp (cat_comp g (cube_wk (S j))) (cube_wk j)) h
                    = cat_comp (cat_comp (cat_comp g (cube_lift (cube_lift h))) (cube_wk (S n)))
                        (cube_wk n)).
        { refine ((assoc _ _ _)^ @ ap (cat_comp _) (cube_lift_wk h)^ @ assoc _ _ _ @ _).
          exact (ap (fun z => cat_comp z (cube_wk n))
                   ((assoc _ _ _)^ @ ap (cat_comp g) (cube_lift_wk (cube_lift h))^ @ assoc _ _ _)). }
        pose (hR0 := transport (fun z => ds_mem φ z = true) E hR
                     : ds_holds (Rs n φ) (cat_comp g (cube_lift (cube_lift h)))).
        refine ((pagree_join_l (S := Rs j (ds_pull φ h)) (S' := ds_or (Es j false) (Es j true))
                   _ _ _ m g hR hh')^ @ _).
        refine (_ @ ap (trA m _) (pagree_join_l (S := Rs n φ) (S' := ds_or (Es n false) (Es n true))
                                    _ _ _ m _ hR0 _)).
        exact (read_restrict t g _ _).
      - refine ((pagree_join_r (S := Rs j (ds_pull φ h)) (S' := ds_or (Es j false) (Es j true))
                   _ _ _ m g hE hh')^ @ _).
        refine (_ @ ap (trA m _) (pagree_join_r (S := Rs n φ) (S' := ds_or (Es n false) (Es n true))
                                    _ _ _ m _ hE _)).
        unfold path_ends. destruct (fst (ds_holds_or _ _ _) hE) as [hc | hc].
        + refine ((pagree_join_l (S := Es j false) (S' := Es j true) _ _ _ m g hc hE)^ @ _
                  @ ap (trA m _) (pagree_join_l (S := Es n false) (S' := Es n true)
                                    _ _ _ m _ hc hE)).
          exact (transport_term A s a0 (ap (x m) (path_line_restrict g)) _)^.
        + refine ((pagree_join_r (S := Es j false) (S' := Es j true) _ _ _ m g hc hE)^ @ _
                  @ ap (trA m _) (pagree_join_r (S := Es n false) (S' := Es n true)
                                    _ _ _ m _ hc hE)).
          exact (transport_term A s a1 (ap (x m) (path_line_restrict g)) _)^.
    Qed.

    Lemma path_cap_restrict (m : cart_cube) (g : hom m (cube (S (S j)))) hh hh'
      : (path_cap pathc El_pathc A s a0 a1 xh xnh (dim_subst r h) (cap_restrict (A := P) h b)).1
          m g hh'
        = trA m (path_line_pt m g)
            ((cap_restrict (A := A) (cube_lift h)
                (path_cap pathc El_pathc A s a0 a1 x xn r b)).1 m g hh).
    Proof. exact (read_restrict b g _ _). Qed.

  End Restrict.

  Context (K : KanStr A).

  (** * 2. Uniformity *)

  Lemma path_comp_uniform {j n : nat} (h : hom (cube j) (cube n)) (x : GenEl (Γ := Δ) (cube (S n)))
    (xn : IsNaturalEl x) (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube P x φ)
    (b : Cap P x r) (ag : PAgree (A := P) t b)
    : path_comp pathc El_pathc A s a0 a1 K (genel_restrict (cube_lift h) x)
        (isnaturalel_restrict _ xn) (dim_subst r h) (ds_pull φ h) (tube_restrict (A := P) h t)
        (cap_restrict (A := P) h b) (pagree_tube_cap (A := P) h ag) (dim_subst r' h)
      = cap_restrict (A := P) h (path_comp pathc El_pathc A s a0 a1 K x xn r φ t b ag r').
  Proof.
    apply path_pfam. intros m f p.
    cbn [path_comp cap_restrict pfam_mono pfam_restrict pr1].
    apply (ap (El_path_code El_pathc A _ _ _)^-1). apply (path_path_fib U El A).
    cbn [path_comp_fib pr1]. unfold path_comp_line, path_comp_A.
    pose (hX := transport (fun z => ds_holds (cap_sieve (S j) z) (path_point f))
                  (dim_subst_lift_wk h r')^ (path_point_holds p)).
    pose (T := path_tube pathc El_pathc A s a0 a1 x xn φ t).
    pose (B := path_cap pathc El_pathc A s a0 a1 x xn r b).
    pose (ag' := path_agree pathc El_pathc A s a0 a1 x xn r φ t b ag).
    (* The restricted problem in [A] is the problem in [A] of the restriction. *)
    refine (ap (trA (cube (S (rkl_ob m))) _)
              (kan_comp_shift K (isnaturalel_restrict (cube_lift (cube_lift h))
                                   (isnaturalel_path_line s x xn))
                 (isnaturalel_path_line s _ (isnaturalel_restrict (cube_lift h) xn))
                 (path_line_pt h x) (dim_subst_lift_wk h r) (dim_subst_lift_wk h r')
                 (path_cof_pull h φ) _ _ (pagree_tube_cap (A := A) (cube_lift h) ag') _ _ _
                 (path_tube_restrict h x xn φ t) (path_cap_restrict h x xn r b) _
                 (path_point f) hX (path_point_holds p)) @ _).
    (* Composition in [A] is uniform. *)
    refine (ap (fun z => trA (cube (S (rkl_ob m))) _ (trA (cube (S (rkl_ob m))) _ z))
              (pfam_ap_value (A := A)
                 (kan_comp_uniform K (cube_lift h) (path_line s x) (isnaturalel_path_line s x xn)
                    (dim_subst r (cube_wk n)) (dim_subst r' (cube_wk n)) (path_cof φ) T B ag')
                 _ (path_point f) hX) @ _).
    cbn [cap_restrict pfam_mono pfam_restrict pr1].
    refine (_ @ ap (trA (cube (S (rkl_ob m))) _)
                  (pfam_value_path (A := A)
                     (kan_comp K (path_line s x) (isnaturalel_path_line s x xn)
                        (dim_subst r (cube_wk n)) (dim_subst r' (cube_wk n)) (path_cof φ) T B ag')
                     (path_point_lift h f) _ _)^).
    apply (transport_point_any A).
  Qed.

  (** * 3. The Kan structure *)

  Definition kan_path : KanStr P.
  Proof.
    snapply Build_KanStr.
    - intros n x xn r r' φ t b ag. exact (path_comp pathc El_pathc A s a0 a1 K x xn r φ t b ag r').
    - intros n x xn r r' φ t b ag. exact (path_comp_tube pathc El_pathc A s a0 a1 K x xn r φ t b ag r').
    - intros n x xn r r' φ t b ag. exact (path_comp_cap pathc El_pathc A s a0 a1 K x xn r φ t b ag r').
    - intros j n h x xn r r' φ t b ag. exact (path_comp_uniform h x xn r r' φ t b ag).
  Defined. (* data: the Kan structure on path types *)

  (** The composite of paths, read as a line, is the composite in [A] of
      (5.29) at [path_point f], moved to the line over [x f]. *)
  Example kan_path_value {n : nat} (x : GenEl (Γ := Δ) (cube (S n))) (xn : IsNaturalEl x)
    (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube P x φ) (b : Cap P x r)
    (ag : PAgree (A := P) t b) (m : cart_cube) (f : hom m (cube (S n)))
    (p : ds_holds (cap_sieve n r') f)
    : (El_path_code El_pathc A _ _ _ ((kan_comp kan_path x xn r r' φ t b ag).1 m f p)).1
      = path_comp_line pathc El_pathc A s a0 a1 K x xn r φ t b ag r' f p
    := ap pr1 (eisretr _ _).

End KanPath.

Arguments path_comp_uniform {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1 K {j n} h x xn r r' φ t b ag.
Arguments kan_path {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1 K.
