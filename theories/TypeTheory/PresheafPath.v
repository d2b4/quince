(** Path types in the presheaf model of codes over the Cartesian cubes:
    the type former. A line over a point [γ] of a cubical set [Γ] at a
    cube [c] is an element of [A] over [γ] weakened to [[c + 1]], whose
    last name is the direction of the line; its ends are its
    restrictions along the faces [0] and [1] of that name. Over terms
    [a0] and [a1] of [A[s]] in a presheaf [Δ] with [s : Δ -> Γ], the path
    type at an element [d] of [Δ] has the lines over [s d] from [a0 d] to
    [a1 d] as its elements, coded by a hypothesis [pathc] on the
    universe, and acts on a line by restriction along the map extended
    by a fresh name. It is stable under substitution.

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Theorem 5.15, (5.26) and (5.27), page 14: [Path A (x, (a0, a1))] is
    the type of paths [a0 ~ a1] of [A x], the functions from the
    interval agreeing with [a0] at [0] and [a1] at [1] ((4.1), page 6).
    In the presheaf model a function from the interval into [A] at a
    cube [c] is an element at [[c + 1]], by the Yoneda lemma. Theorem
    5.15's family over [Γ.A.A] is [psh_path_ty] at the projection and
    the two variables. The codes enter as hypotheses on the universe,
    as in [PresheafSigma].

    Contents:
    1. Lines and their ends
    2. Moving lines along maps of cubes
    3. The fibres and their action
    4. The presheaf of codes
    5. Stability under substitution
    6. The path type over [Γ.A.A]

    Layer: TypeTheory.
    Dependencies: CartesianCube, CubeCofibration, KanStructure,
    PresheafTypes, PresheafTerms, PresheafCwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, RelativeKleisli; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeCofibration KanStructure PresheafTypes
  PresheafTerms PresheafCwF.

Section PresheafPath.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (pathc : forall u0 u1 : U, (El u1 -> El u0) -> (El u1 -> El u0) -> El u0 -> El u0 -> U)
    (El_pathc : forall (u0 u1 : U) (f0 f1 : El u1 -> El u0) (a0 a1 : El u0),
        El (pathc u0 u1 f0 f1 a0 a1) <~> {p : El u1 & (f0 p = a0) * (f1 p = a1)}).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Context {Γ : Psh} (A : CodePsh U El (elements Γ)).

  (** * 1. Lines and their ends *)

  (** [γ] weakened to [[c + 1]], the point a line over [γ] lies over. *)
  Definition line_el (e : elements Γ) : elements Γ
    := (cube (S (rkl_ob e.1)); @fmor _ _ Γ e.1 _ (cube_wk (rkl_ob e.1)) e.2).

  Example line_el_cube (n : nat) (γ : Γ (cube n)) : (line_el (cube n; γ)).1 = cube (S n)
    := idpath.

  Lemma line_el_inst (e : elements Γ) (r : dim_term (rkl_ob e.1))
    : @fmor _ _ Γ _ e.1 (dim_inst (rkl_ob e.1) r) (line_el e).2 = e.2.
  Proof.
    refine ((ap10 (fmor_comp Γ _ _) e.2)^ @ _).
    exact (ap (fun g => @fmor _ _ Γ _ _ g e.2) (dim_inst_wk _ _) @ ap10 (fmor_id Γ e.1) e.2).
  Qed.

  (** The point of the line at [r], its direction instantiated by [r]. *)
  Definition line_at (e : elements Γ) (r : dim_term (rkl_ob e.1)) : hom (line_el e) e
    := (dim_inst (rkl_ob e.1) r; line_el_inst e r).

  (** The end of the line at [b], the face [b] of its last name. *)
  Definition line_end (e : elements Γ) (b : Bool) : hom (line_el e) e := line_at e (inr b).

  Example line_end_arrow (e : elements Γ) (b : Bool)
    : (line_end e b).1 = dim_inst (rkl_ob e.1) (inr b) := idpath.

  (** The action of [A] depends on a morphism of elements only through its arrow. *)
  Lemma cpsh_mor_arrow {a b : elements Γ} (f g : hom a b) (p : f.1 = g.1)
    (x : El (cpsh_ob A a)) : cpsh_mor A f x = cpsh_mor A g x.
  Proof. apply (ap (fun h => cpsh_mor A h x)). apply path_elem_mor. exact p. Qed.

  (** * 2. Moving lines along maps of cubes *)

  Lemma line_el_mor_path {a b : elements Γ} (f : hom a b)
    : @fmor _ _ Γ _ _ (cube_lift f.1) (line_el a).2 = (line_el b).2.
  Proof.
    refine ((ap10 (fmor_comp Γ _ _) a.2)^ @ _).
    refine (ap (fun g => @fmor _ _ Γ _ _ g a.2) (cube_lift_wk f.1) @ _).
    exact (ap10 (fmor_comp Γ _ _) a.2 @ ap (@fmor _ _ Γ _ _ (cube_wk _)) f.2).
  Qed.

  (** [f] extended by the direction of the line. *)
  Definition line_el_mor {a b : elements Γ} (f : hom a b) : hom (line_el a) (line_el b)
    := (cube_lift f.1; line_el_mor_path f).

  Example line_el_mor_arrow {a b : elements Γ} (f : hom a b)
    : (line_el_mor f).1 = cube_lift f.1 := idpath.

  Lemma dim_inst_lift {k n : nat} (g : hom (cube k) (cube n)) (b : Bool)
    : cat_comp (dim_inst k (inr b)) (cube_lift g) = cat_comp g (dim_inst n (inr b)).
  Proof.
    apply path_forall. intros [i|[]]; cbn; [|reflexivity].
    destruct (g i) as [l|c]; reflexivity.
  Qed.

  (** Moving a line and then taking an end is taking the end and then moving it. *)
  Lemma line_end_mor {a b : elements Γ} (f : hom a b) (c : Bool)
    (p : El (cpsh_ob A (line_el a)))
    : cpsh_mor A (line_end b c) (cpsh_mor A (line_el_mor f) p)
      = cpsh_mor A f (cpsh_mor A (line_end a c) p).
  Proof.
    refine ((cpsh_comp A _ _ p)^ @ _ @ cpsh_comp A _ _ p).
    apply cpsh_mor_arrow. exact (dim_inst_lift f.1 c).
  Qed.

  (** * 3. The fibres and their action *)

  (** The lines over [e] from [a0] to [a1]. *)
  Definition path_fib (e : elements Γ) (a0 a1 : El (cpsh_ob A e)) : Type
    := {p : El (cpsh_ob A (line_el e))
        & (cpsh_mor A (line_end e false) p = a0) * (cpsh_mor A (line_end e true) p = a1)}.

  Definition path_code (e : elements Γ) (a0 a1 : El (cpsh_ob A e)) : U
    := pathc (cpsh_ob A e) (cpsh_ob A (line_el e)) (cpsh_mor A (line_end e false))
         (cpsh_mor A (line_end e true)) a0 a1.

  Definition El_path_code (e : elements Γ) (a0 a1 : El (cpsh_ob A e))
    : El (path_code e a0 a1) <~> path_fib e a0 a1
    := El_pathc _ _ _ _ a0 a1.

  Lemma path_path_fib {e : elements Γ} {a0 a1 : El (cpsh_ob A e)} (p q : path_fib e a0 a1)
    : p.1 = q.1 -> p = q.
  Proof. apply path_sigma_hprop. Qed.

  (** A line moved along [f], from [A f a0] to [A f a1]. *)
  Definition path_act {a b : elements Γ} (f : hom a b) {a0 a1 : El (cpsh_ob A a)}
    {b0 b1 : El (cpsh_ob A b)} (q0 : cpsh_mor A f a0 = b0) (q1 : cpsh_mor A f a1 = b1)
    (p : path_fib a a0 a1) : path_fib b b0 b1
    := (cpsh_mor A (line_el_mor f) p.1;
        (line_end_mor f false p.1 @ ap (cpsh_mor A f) (fst p.2) @ q0,
         line_end_mor f true p.1 @ ap (cpsh_mor A f) (snd p.2) @ q1)).

  Example path_act_line {a b : elements Γ} (f : hom a b) {a0 a1 : El (cpsh_ob A a)}
    {b0 b1 : El (cpsh_ob A b)} (q0 : cpsh_mor A f a0 = b0) (q1 : cpsh_mor A f a1 = b1)
    (p : path_fib a a0 a1) : (path_act f q0 q1 p).1 = cpsh_mor A (line_el_mor f) p.1
    := idpath.

  Lemma path_act_arrow {a b : elements Γ} (f g : hom a b) (e : f.1 = g.1)
    {a0 a1 : El (cpsh_ob A a)} {b0 b1 : El (cpsh_ob A b)} (q0 : cpsh_mor A f a0 = b0)
    (q1 : cpsh_mor A f a1 = b1) (r0 : cpsh_mor A g a0 = b0) (r1 : cpsh_mor A g a1 = b1)
    (p : path_fib a a0 a1) : path_act f q0 q1 p = path_act g r0 r1 p.
  Proof. apply path_path_fib. apply cpsh_mor_arrow. exact (ap cube_lift e). Qed.

  Lemma cube_lift_id (n : nat) : cube_lift (cat_id (cube n)) = cat_id (cube (S n)).
  Proof. apply path_forall. intros [i|[]]; reflexivity. Qed.

  Lemma path_act_id (a : elements Γ) {a0 a1 : El (cpsh_ob A a)}
    (q0 : cpsh_mor A (cat_id a) a0 = a0) (q1 : cpsh_mor A (cat_id a) a1 = a1)
    (p : path_fib a a0 a1) : path_act (cat_id a) q0 q1 p = p.
  Proof.
    apply path_path_fib. refine (_ @ cpsh_id A _ p.1). apply cpsh_mor_arrow.
    exact (cube_lift_id _).
  Qed.

  Lemma path_act_comp {a b c : elements Γ} (f : hom a b) (g : hom b c)
    {a0 a1 : El (cpsh_ob A a)} {b0 b1 : El (cpsh_ob A b)} {c0 c1 : El (cpsh_ob A c)}
    (q0 : cpsh_mor A f a0 = b0) (q1 : cpsh_mor A f a1 = b1)
    (r0 : cpsh_mor A g b0 = c0) (r1 : cpsh_mor A g b1 = c1)
    (s0 : cpsh_mor A (cat_comp f g) a0 = c0) (s1 : cpsh_mor A (cat_comp f g) a1 = c1)
    (p : path_fib a a0 a1)
    : path_act (cat_comp f g) s0 s1 p = path_act g r0 r1 (path_act f q0 q1 p).
  Proof.
    apply path_path_fib. refine (_ @ cpsh_comp A _ _ p.1). apply cpsh_mor_arrow.
    exact (cube_lift_comp g.1 f.1).
  Qed.

  (** * 4. The presheaf of codes *)

  Section PathType.

    Context {Δ : Psh} (s : NatTrans Δ Γ)
      (a0 a1 : PshTm U El cart_cube Δ (psh_ty_mor U El cart_cube s A)).

    Local Notation F := (elements_on_nattrans s).

    (** The code of the paths from [a0 d] to [a1 d] over [s d]. *)
    Definition psh_path_code (d : elements Δ) : U := path_code (F d) (a0.1 d) (a1.1 d).

    Definition psh_path_ty : CodePsh U El (elements Δ).
    Proof.
      refine (Build_CodePsh U El (elements Δ) psh_path_code
                (fun d d' f w => (El_path_code _ _ _)^-1
                   (path_act (fmor F f) (a0.2 d d' f) (a1.2 d d' f) (El_path_code _ _ _ w)))
                _ _).
      - intros d w. refine (_ @ eissect (El_path_code _ _ _) w). apply ap.
        refine (path_act_arrow (fmor F (cat_id d)) (cat_id (F d)) _ _ _ (cpsh_id A _ _)
                  (cpsh_id A _ _) _ @ path_act_id _ _ _ _).
        reflexivity.
      - intros d d' d'' f g w. apply ap.
        refine (path_act_arrow (fmor F (cat_comp f g)) (cat_comp (fmor F f) (fmor F g)) _ _ _
                  (cpsh_comp A _ _ _ @ ap _ (a0.2 d d' f) @ a0.2 d' d'' g)
                  (cpsh_comp A _ _ _ @ ap _ (a1.2 d d' f) @ a1.2 d' d'' g) _ @ _);
          [reflexivity |].
        refine (path_act_comp _ _ (a0.2 d d' f) (a1.2 d d' f)
                  (a0.2 d' d'' g) (a1.2 d' d'' g) _ _ _ @ _).
        exact (ap (path_act _ _ _) (eisretr _ _)^).
    Defined. (* data: the path type of the presheaf model *)

    Example psh_path_ty_ob (I : cart_cube) (δ : Δ I)
      : cpsh_ob psh_path_ty (I; δ)
        = pathc (cpsh_ob A (I; s I δ)) (cpsh_ob A (line_el (I; s I δ)))
            (cpsh_mor A (line_end (I; s I δ) false)) (cpsh_mor A (line_end (I; s I δ) true))
            (a0.1 (I; δ)) (a1.1 (I; δ))
      := idpath.

  End PathType.

  (** * 5. Stability under substitution *)

  (** A term of [A[s][τ]] as one of [A[s ∘ τ]], with the same values. *)
  Definition pshtm_assoc {Δ Θ : Psh} (s : NatTrans Δ Γ) (τ : NatTrans Θ Δ)
    (a : PshTm U El cart_cube Θ (psh_ty_mor U El cart_cube τ (psh_ty_mor U El cart_cube s A)))
    : PshTm U El cart_cube Θ (psh_ty_mor U El cart_cube (nattrans_comp τ s) A).
  Proof.
    exists a.1. intros d d' f. refine (_ @ a.2 _ _ f).
    apply cpsh_mor_arrow. reflexivity.
  Defined. (* data: the reassociated term is computed with *)

  Example pshtm_assoc_value {Δ Θ : Psh} (s : NatTrans Δ Γ) (τ : NatTrans Θ Δ)
    (a : PshTm U El cart_cube Θ (psh_ty_mor U El cart_cube τ (psh_ty_mor U El cart_cube s A)))
    (d : elements Θ) : (pshtm_assoc s τ a).1 d = a.1 d := idpath.

  (** A term of [A[s]] as one of [A[s ∘ τ]], [d ↦ a (τ d)]. *)
  Definition pshtm_comp {Δ Θ : Psh} (s : NatTrans Δ Γ) (τ : NatTrans Θ Δ)
    (a : PshTm U El cart_cube Δ (psh_ty_mor U El cart_cube s A))
    : PshTm U El cart_cube Θ (psh_ty_mor U El cart_cube (nattrans_comp τ s) A)
    := pshtm_assoc s τ (pshtm_pre U El cart_cube τ a).

  Example pshtm_comp_value {Δ Θ : Psh} (s : NatTrans Δ Γ) (τ : NatTrans Θ Δ)
    (a : PshTm U El cart_cube Δ (psh_ty_mor U El cart_cube s A)) (I : cart_cube) (θ : Θ I)
    : (pshtm_comp s τ a).1 (I; θ) = a.1 (I; τ I θ) := idpath.

  (** [Path(s, a0, a1)[τ] = Path(s ∘ τ, a0[τ], a1[τ])]. *)
  Lemma psh_path_ty_subst {Δ Θ : Psh} (s : NatTrans Δ Γ) (τ : NatTrans Θ Δ)
    (a0 a1 : PshTm U El cart_cube Δ (psh_ty_mor U El cart_cube s A))
    : psh_ty_mor U El cart_cube τ (psh_path_ty s a0 a1)
      = psh_path_ty (nattrans_comp τ s) (pshtm_comp s τ a0) (pshtm_comp s τ a1).
  Proof.
    unshelve refine (path_codepsh U El _ _ _ _); [exact idpath |].
    intros d d' f w. refine (ap (El_path_code _ _ _)^-1 _).
    unshelve refine (path_act_arrow _ _ _ _ _ _ _ _); reflexivity.
  Qed.

  (** * 6. The path type over [Γ.A.A] *)

  (** [Γ.A.A[p]], the context of two points of [A] over one of [Γ]. *)
  Definition psh_ext2 : Psh
    := psh_ext U El cart_cube (psh_ext U El cart_cube Γ A)
         (psh_ty_mor U El cart_cube (psh_p U El cart_cube Γ A) A).

  Definition psh_ext2_p : NatTrans psh_ext2 Γ
    := nattrans_comp (psh_p U El cart_cube _ _) (psh_p U El cart_cube Γ A).

  (** Theorem 5.15's [Path A], over [(x, (a0, a1))] the paths from [a0] to [a1]. *)
  Definition psh_path_aa : CodePsh U El (elements psh_ext2)
    := psh_path_ty psh_ext2_p
         (pshtm_comp (psh_p U El cart_cube Γ A) (psh_p U El cart_cube _ _)
            (psh_q U El cart_cube Γ A))
         (pshtm_assoc (psh_p U El cart_cube Γ A) (psh_p U El cart_cube _ _)
            (psh_q U El cart_cube _ _)).

  Example psh_path_aa_ob (I : cart_cube) (γ : Γ I) (x0 x1 : El (cpsh_ob A (I; γ)))
    : cpsh_ob psh_path_aa (I; ((γ; x0); x1)) = path_code (I; γ) x0 x1
    := idpath.

End PresheafPath.

Arguments line_el {_ Γ} e.
Arguments line_el_inst {_ Γ} e r.
Arguments line_at {_ Γ} e r.
Arguments line_end {_ Γ} e b.
Arguments cpsh_mor_arrow {_ U El Γ} A {a b} f g p x.
Arguments line_el_mor {_ Γ a b} f.
Arguments line_end_mor {_ U El Γ} A {a b} f c p.
Arguments path_fib {_ U El Γ} A e a0 a1.
Arguments path_code {_ U El} pathc {Γ} A e a0 a1.
Arguments El_path_code {_ U El pathc} El_pathc {Γ} A e a0 a1.
Arguments path_act {_ U El Γ} A {a b} f {a0 a1 b0 b1} q0 q1 p.
Arguments psh_path_ty {_ U El} pathc El_pathc {Γ} A {Δ} s a0 a1.
Arguments pshtm_assoc {_ U El Γ A Δ Θ} s τ a.
Arguments pshtm_comp {_ U El Γ A Δ Θ} s τ a.
