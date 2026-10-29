(** The composite of a composition problem in a path type. The problem
    in [A] that a path problem gives ([KanPathProblem]) is composed in
    [A]; at a map [f] of the face [z = r'] the composite read at
    [path_point f] is a line over the point weakened by the path name,
    moved to the line over [x f]. Its ends are [a0] and [a1], because
    the tube is [a0] and [a1] where [j = 0] and [j = 1]; the lines form
    a family of paths natural in [f]; and where the old tube or the old
    cap is defined the line is the old path, because the composite agrees
    with the tube and the cap read at [j].

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Theorem 5.15, (5.26), page 14, and its proof, (5.29), page 15:
    [isFib_Path α e p φ f q i ≜ α e p' (φ ∨ i = 0 ∨ i = 1) (f' ∪ f0 ∪ f1)
    (q i)], whose values at [i = 0] and [i = 1] are [q0 ē] and [q1 ē], and
    which extends [(φ, f) @ ē].

    Contents:
    1. The composite as a family of paths
    2. The tube and the cap

    Layer: TypeTheory.
    Dependencies: KanPathPoint, KanPathProblem, KanPathRead, PresheafPath, KanJoin,
    KanFill, KanSubst, KanStructure, KanFamily, CubeCofibration,
    CubeSieve, CartesianCube, PresheafTypes, PresheafTerms; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements,
    RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafTerms KanFamily KanStructure KanSubst KanFill KanJoin PresheafPath KanPathRead
  KanPathProblem KanPathPoint.

Section KanPathComp.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (pathc : forall u0 u1 : U, (El u1 -> El u0) -> (El u1 -> El u0) -> El u0 -> El u0 -> U)
    (El_pathc : forall (u0 u1 : U) (f0 f1 : El u1 -> El u0) (a0 a1 : El u0),
        El (pathc u0 u1 f0 f1 a0 a1) <~> {p : El u1 & (f0 p = a0) * (f1 p = a1)}).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Context {Γ : Psh} (A : CodePsh U El (elements Γ)) {Δ : Psh} (s : NatTrans Δ Γ)
    (a0 a1 : PshTm U El cart_cube Δ (psh_ty_mor U El cart_cube s A)).

  Local Notation P := (psh_path_ty pathc El_pathc A s a0 a1).
  Local Notation As := (psh_ty_mor U El cart_cube s A).
  Local Notation F := (elements_on_nattrans s).

  Local Notation trA m := (transport (fun w => El (cpsh_ob A (m; w)))).

  Context (K : KanStr A).

  (** * 1. The composite as a family of paths *)

  Section Comp.

    Context {n : nat} (x : GenEl (Γ := Δ) (cube (S n))) (xn : IsNaturalEl x) (r : dim_term n)
      (φ : DSieve (cube n)) (t : Tube P x φ) (b : Cap P x r) (ag : PAgree (A := P) t b)
      (r' : dim_term n).

    (** The composite of (5.29) in [A]. *)
    Definition path_comp_A : Cap A (path_line s x) (dim_subst r' (cube_wk n))
      := kan_comp K (path_line s x) (isnaturalel_path_line s x xn) (dim_subst r (cube_wk n))
           (dim_subst r' (cube_wk n)) (path_cof φ) (path_tube pathc El_pathc A s a0 a1 x xn φ t)
           (path_cap pathc El_pathc A s a0 a1 x xn r b)
           (path_agree pathc El_pathc A s a0 a1 x xn r φ t b ag).

    (** The point [path_point f] lies over, the point [x f] weakened. *)
    Definition path_comp_point {m : cart_cube} (f : hom m (cube (S n)))
      : path_line s x _ (path_point f) = (line_el (m; s m (x m f))).2
      := ap (fun g => s _ (x _ g)) (path_point_line f) @ ap (s _) (xn _ _ _ f)^
         @ ap10 (nt_natural s _) (x m f).

    (** The line of the composite at [f]. *)
    Definition path_comp_line {m : cart_cube} (f : hom m (cube (S n)))
      (h : ds_holds (cap_sieve n r') f) : El (cpsh_ob A (line_el (m; s m (x m f))))
      := transport (fun w => El (cpsh_ob A (cube (S (rkl_ob m)); w))) (path_comp_point f)
           (path_comp_A.1 _ (path_point f) (path_point_holds h)).

    Lemma pagree_end_ends (c : Bool)
      : PAgree (A := A) (path_end_tube A s a0 a1 x xn c) (path_ends A s a0 a1 x xn).
    Proof. destruct c; [exact (pagree_join_r _ _ _) | exact (pagree_join_l _ _ _)]. Qed.

    (** Its ends are [a0] and [a1]. *)
    Lemma path_comp_end {m : cart_cube} (f : hom m (cube (S n)))
      (h : ds_holds (cap_sieve n r') f) (c : Bool)
      : cpsh_mor A (line_end (m; s m (x m f)) c) (path_comp_line f h)
        = (if c then a1 else a0).1 (m; x m f).
    Proof.
      pose (F' := cat_comp (dim_inst (rkl_ob m) (inr c)) (path_point f)).
      pose (hE := snd (ds_holds_or _ _ _)
                    (if c as c0 return ds_holds _ (cat_comp (dim_inst (rkl_ob m) (inr c0)) _) + _
                     then inr (path_point_end f true) else inl (path_point_end f false))
                  : ds_holds (ds_or (ds_pull (ds_eq (dim_last n) (inr false)) (cube_wk (S n)))
                                    (ds_pull (ds_eq (dim_last n) (inr true)) (cube_wk (S n)))) F').
      pose (hT := snd (ds_holds_or (ds_pull (ds_pull φ (cube_wk n)) (cube_wk (S n))) _ F') (inr hE)
                  : ds_holds (ds_pull (path_cof φ) (cube_wk (S n))) F').
      pose (hF := ds_closed _ (dim_inst (rkl_ob m) (inr c)) _ (path_point_holds h)
                  : ds_holds (cap_sieve (S n) (dim_subst r' (cube_wk n))) F').
      unfold path_comp_line.
      refine (cpsh_mor_transport A _ (path_comp_point f)
                (ap (s m) (ap (x m) (path_point_end_line f c)))
                (isnaturalel_path_line s x xn _ _ _ _) _ _ @ _).
      refine (ap (trA m _) (path_comp_A.2 _ _ _ _ F' _ hF _ idpath) @ _).
      refine (ap (trA m _)
                (pagree_end_ends c m F' (path_point_end f c) hE
                 @ pagree_join_r (S := ds_pull (ds_pull φ (cube_wk n)) (cube_wk (S n))) _ _ _ m F' hE hT
                 @ kan_comp_tube K _ _ _ _ _ _ _ _ m F' hT hF)^ @ _).
      destruct c; exact (transport_term A s _ (ap (x m) (path_point_end_line f _)) _).
    Qed.

    Definition path_comp_fib {m : cart_cube} (f : hom m (cube (S n)))
      (h : ds_holds (cap_sieve n r') f)
      : path_fib A (m; s m (x m f)) (a0.1 (m; x m f)) (a1.1 (m; x m f))
      := (path_comp_line f h; (path_comp_end f h false, path_comp_end f h true)).

    Lemma path_comp_line_nat {m k : cart_cube} (g : hom k m) (f : hom m (cube (S n)))
      (f' : hom k (cube (S n))) (h : ds_holds (cap_sieve n r') f)
      (h' : ds_holds (cap_sieve n r') f') (e : @fmor _ _ Δ m k g (x m f) = x k f')
      (q : cat_comp g f = f')
      : cpsh_mor A (line_el_mor (fmor F ((g; e) : hom (m; x m f) (k; x k f'))))
          (path_comp_line f h)
        = path_comp_line f' h'.
    Proof.
      pose (qq := path_point_comp g f @ ap path_point q).
      unfold path_comp_line.
      refine (cpsh_mor_transport A _ (path_comp_point f)
                (ap (path_line s x _) qq @ path_comp_point f')
                (isnaturalel_path_line s x xn _ _ _ _) _ _ @ _).
      refine (ap (trA (cube (S (rkl_ob k))) _) (path_comp_A.2 _ _ _ _ _ _
                                    (ds_closed _ _ _ (path_point_holds h)) _ idpath) @ _).
      refine (transport_pp (fun w => El (cpsh_ob A (cube (S (rkl_ob k)); w))) _ _ _ @ _). apply ap.
      exact (pfam_value_path (A := A) (path_comp_A : PFam A _ _) qq _ _)^.
    Qed.

    (** The composite: at [f], the path [path_comp_line f]. *)
    Definition path_comp : Cap P x r'.
    Proof.
      exists (fun m f h => (El_path_code El_pathc A _ _ _)^-1 (path_comp_fib f h)).
      intros m k g f f' h h' e q.
      refine (ap (El_path_code El_pathc A _ _ _)^-1 (path_path_fib U El A _ _ _)).
      refine (ap (fun z => cpsh_mor A _ z.1) (eisretr _ _) @ _).
      exact (path_comp_line_nat g f f' h h' e q).
    Defined. (* data: the composite of the Kan structure on paths *)

    Example path_comp_value {m : cart_cube} (f : hom m (cube (S n)))
      (h : ds_holds (cap_sieve n r') f)
      : (El_path_code El_pathc A _ _ _ (path_comp.1 m f h)).1 = path_comp_line f h
      := ap pr1 (eisretr _ _).

    (** * 2. The tube and the cap *)

    (** A family of paths read at the path name, at [path_point f], is
        the path at [f]. *)
    Lemma path_read_point {T : DSieve (cube (S n))} (w : PFam P x T) {m : cart_cube}
      {f : hom m (cube (S n))} (hf : ds_holds T f)
      (h2 : ds_holds T (cat_comp (path_point f) (cube_lift (cube_wk n))))
      : transport (fun w => El (cpsh_ob A (cube (S (rkl_ob m)); w))) (path_comp_point f)
          (path_at pathc El_pathc A (w.1 _ (cat_comp (path_point f) (cube_lift (cube_wk n))) h2)
             (inl (inr tt)))
        = (El_path_code El_pathc A _ _ _ (w.1 m f hf)).1.
    Proof.
      pose (h3 := ds_closed _ (cube_wk (rkl_ob m)) f hf).
      assert (E1 : w.1 _ (cat_comp (path_point f) (cube_lift (cube_wk n))) h2
                   = transport (fun d => El (cpsh_ob P (cube (S (rkl_ob m)); d)))
                       (ap (x _) (path_point_line f)^)
                       (cpsh_mor P ((cube_wk (rkl_ob m); xn _ _ _ f)
                                    : hom (m; x m f)
                                        (cube (S (rkl_ob m));
                                         x _ (cat_comp (cube_wk (rkl_ob m)) f)))
                          (w.1 m f hf))).
      { refine (pfam_value_path (A := P) w (path_point_line f)^ h3 h2 @ _). apply ap.
        exact (w.2 _ _ (cube_wk (rkl_ob m)) f _ hf h3 (xn _ _ _ f) idpath)^. }
      rewrite E1, path_at_transport. unfold path_at. cbn [psh_path_ty cpsh_mor].
      rewrite eisretr. cbn [path_act pr1]. rewrite <- (cpsh_comp A).
      rewrite (cpsh_mor_idarrow A _ (dim_inst_lift_wk_id (rkl_ob m)) _
                 ((ap10 (nt_natural s _) (x m f))^ @ ap (s _) (xn _ _ _ f))).
      rewrite <- !transport_pp. apply (transport_loop A).
    Qed.

    Lemma path_comp_tube : PAgree (A := P) t path_comp.
    Proof.
      intros m f h h'.
      refine ((eissect (El_path_code El_pathc A _ _ _) _)^
              @ ap (El_path_code El_pathc A _ _ _)^-1 (path_path_fib U El A _ _ _)).
      cbn [path_comp pr1 path_comp_fib].
      refine ((path_read_point t h _)^ @ _). unfold path_comp_line. apply ap.
      refine (_ @ kan_comp_tube K (path_line s x) _ _ _ _
                    (path_tube pathc El_pathc A s a0 a1 x xn φ t) _ _ _ _ (path_point_tube h) _).
      unfold path_tube.
      refine (_ @ pagree_join_l (S := ds_pull (ds_pull φ (cube_wk n)) (cube_wk (S n)))
                    (S' := ds_or (ds_pull (ds_eq (dim_last n) (inr false)) (cube_wk (S n)))
                             (ds_pull (ds_eq (dim_last n) (inr true)) (cube_wk (S n))))
                    _ _ _ _ (path_point f) (ds_closed _ (cube_wk (rkl_ob m)) f h)
                    (path_point_tube h)).
      reflexivity.
    Qed.

    Lemma path_comp_cap : PAgree (A := P) b path_comp.
    Proof.
      intros m f h h'.
      refine ((eissect (El_path_code El_pathc A _ _ _) _)^
              @ ap (El_path_code El_pathc A _ _ _)^-1 (path_path_fib U El A _ _ _)).
      cbn [path_comp pr1 path_comp_fib].
      refine ((path_read_point b h _)^ @ _). unfold path_comp_line. apply ap.
      refine (_ @ kan_comp_cap K (path_line s x) _ _ _ _ _
                    (path_cap pathc El_pathc A s a0 a1 x xn r b) _ _ _ (path_point_holds h) _).
      reflexivity.
    Qed.

  End Comp.

End KanPathComp.

Arguments path_comp_A {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1 K {n} x xn r φ t b ag r'.
Arguments path_comp_line {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1 K {n} x xn r φ t b ag r'
  {m} f h.
Arguments pagree_end_ends {_ U El Γ} A {Δ} s a0 a1 {n} x xn c _ _ _ _.
Arguments path_comp_end {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1 K {n} x xn r φ t b ag r'
  {m} f h c.
Arguments path_comp_fib {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1 K {n} x xn r φ t b ag r'
  {m} f h.
Arguments path_comp_line_nat {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1 K {n} x xn r φ t b ag
  r' {m k} g f f' h h' e q.
Arguments path_comp {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1 K {n} x xn r φ t b ag r'.
Arguments path_read_point {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1 {n} x xn {T} w {m f} hf h2.
Arguments path_comp_tube {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1 K {n} x xn r φ t b ag r'
  _ _ _ _.
Arguments path_comp_cap {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1 K {n} x xn r φ t b ag r'
  _ _ _ _.
