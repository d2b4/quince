(** Kan fibrations of cubical sets are closed under Π. Given uniform Kan
    composition on [A] and on [B] over [Γ.A], the Π-type [Π(A, B)] of the
    presheaf model of codes has uniform Kan composition: the composite at
    a map [f] in the face [z = r'] is the code of [KanPiTerm]'s term
    [pi_term], whose value at [(g, a)] composes [B] over the line of
    pairs that coerces [a] back along the line. It agrees with the tube
    and the cap where they are given, and it commutes with restriction
    along any [h : [j] -> [n]].

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Theorem 5.12, (5.21)-(5.23), page 13; Bezem, Coquand and Huber, "A
    model of type theory in cubical sets", TYPES 2013 (LIPIcs 26, 2014),
    Theorem 5, page 118.

    Contents:
    1. The composite
    2. The tube and cap laws
    3. Uniformity and the Kan structure

    Layer: TypeTheory.
    Dependencies: KanPiTerm, KanPiValue, KanPiApp, KanCoe, KanStructure,
    KanFamily, CubeCofibration, CubeSieve, CartesianCube, PresheafPi,
    PresheafPiData, PresheafTerms, PresheafCwF, PresheafTypes;
    Categories Category, Functor, Presheaf, Elements, Yoneda; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Presheaf Elements Yoneda RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafTerms PresheafCwF PresheafPiData PresheafPi KanFamily KanStructure KanFill KanCoe
  KanSigma KanPiApp KanPiValue KanPiTerm.

Section KanPi.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Context {Γ : Psh} (A : CodePsh U El (elements Γ))
    (B : CodePsh U El (elements (psh_ext U El cart_cube Γ A))).

  Local Notation Ext := (psh_ext U El cart_cube Γ A).

  (** The code hypotheses take the types the Π-type asks for, as in
      [KanPiApp]. *)
  Let pi_at := fun p e => @psh_pi_cpsh _ U El cart_cube p e Γ A B.

  Context (pshpic : ltac:(match type of pi_at with forall p : ?P, _ => exact P end))
    (El_pshpic : ltac:(match type of (pi_at pshpic) with forall e : ?E, _ => exact E end)).

  Local Notation PAB := (psh_pi_cpsh U El cart_cube pshpic El_pshpic A B).

  Context (KA : KanStr A) (KB : KanStr B).

  (** * 1. The composite *)

  Section Comp.

    Context {n : nat} (x : GenEl (Γ := Γ) (cube (S n))) (xn : IsNaturalEl x)
      (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube PAB x φ) (b : Cap PAB x r)
      (a : PAgree (A := PAB) t b).

    Local Notation term := (pi_term pshpic El_pshpic KA KB x xn r r' φ t b a).
    Local Notation at_ := (pi_value_at pshpic El_pshpic KA KB x xn r r' φ t b a).

    (** The composite at [f]: the code of the term at [f]. *)
    Definition pi_comp_value {m : cart_cube} (f : hom m (cube (S n)))
      (p : ds_holds (cap_sieve n r') f) : El (cpsh_ob PAB (m; x m f))
      := (El_pshpic _ _)^-1 (term f p).

    Lemma pi_comp_nat {m k : cart_cube} (g : hom k m) (f : hom m (cube (S n)))
      (f' : hom k (cube (S n))) (p : ds_holds (cap_sieve n r') f)
      (p' : ds_holds (cap_sieve n r') f') (e : @fmor _ _ Γ m k g (x m f) = x k f')
      (q : cat_comp g f = f')
      : cpsh_mor PAB (a := (m; x m f)) (b := (k; x k f')) (g; e) (pi_comp_value f p)
        = pi_comp_value f' p'.
    Proof.
      refine (ap (fun T => (El_pshpic _ _)^-1
                             (psh_pi_restr U El cart_cube A B
                                ((g; e) : hom ((m; x m f) : elements Γ) (k; x k f')) T))
                (eisretr (El_pshpic _ _) (term f p)) @ _).
      apply (ap (El_pshpic _ _)^-1). apply path_pshtm; intros [L [g1 a0]].
      refine (psh_pi_restr_value U El cart_cube A B _ _ L g1 a0 @ _).
      apply elv_inj. refine (elv_transport_El _ _ @ _).
      refine (elv_pi_term_value pshpic El_pshpic KA KB x xn r r' φ t b a f p _ _ @ _
              @ (elv_pi_term_value pshpic El_pshpic KA KB x xn r r' φ t b a f' p' g1 a0)^).
      refine (pi_value_at_congr pshpic El_pshpic KA KB x xn r r' φ t b a
                (ap (fun z => cat_comp z (cube_wk n)) ((assoc g1 g f)^ @ ap (cat_comp g1) q))
                _ _ _).
      exact (elv_transport (fun ρ => cpsh_ob A (L; ρ)) _ _ @ elv_transport_El _ _
             @ (elv_transport (fun ρ => cpsh_ob A (L; ρ)) _ _)^).
    Qed.

    (** The composite in [Π(A, B)] over [x], on the face [z = r']. *)
    Definition pi_comp : Cap PAB x r'
      := (fun m f p => pi_comp_value f p;
          fun m k g f f' p p' e q => pi_comp_nat g f f' p p' e q).

    Example pi_comp_at {m : cart_cube} (f : hom m (cube (S n)))
      (p : ds_holds (cap_sieve n r') f)
      : pi_comp.1 m f p = (El_pshpic _ _)^-1 (term f p) := idpath.

    (** * 2. The tube and cap laws *)

    Lemma pi_comp_tube : PAgree (A := PAB) t pi_comp.
    Proof.
      intros m f h p. refine ((eissect (El_pshpic _ _) _)^ @ ap (El_pshpic _ _)^-1 _).
      apply path_pshtm; intros [L [g a0]]. apply elv_inj.
      refine (_ @ (elv_pi_term_value pshpic El_pshpic KA KB x xn r r' φ t b a f p g a0)^).
      pose (Hm := cat_comp (cat_comp g f) (cube_wk n) : hom (cube (rkl_ob L)) (cube n)).
      assert (ht : ds_holds (ds_pull (ds_pull φ Hm) (cube_wk (rkl_ob L)))
                     (dim_inst (rkl_ob L) (dim_subst r' Hm))).
      { refine (transport (fun z => ds_mem φ z = true) _ (ds_closed φ g _ h)).
        exact (assoc g f (cube_wk n) @ (id_left Hm)^
               @ ap (fun z => cat_comp z Hm) (dim_inst_wk _ _)^). }
      pose (a1 := transport (fun ρ => El (cpsh_ob A (L; ρ))) (pi_face_pt x xn r' f p g) a0).
      refine ((psh_pi_app_restr U El A B pshpic El_pshpic g (pi_face_pt x xn r' f p g) (t.1 m f h)
                 a1 a0 (elv_transport (fun ρ => cpsh_ob A (L; ρ)) _ _)^)^ @ _).
      refine (_ @ (pi_value_tube pshpic El_pshpic KA KB (genel_restrict (cube_lift Hm) x)
                    (isnaturalel_restrict _ xn) (dim_subst r Hm) (dim_subst r' Hm) (ds_pull φ Hm)
                    (tube_restrict (A := PAB) Hm t) (cap_restrict (A := PAB) Hm b)
                    (pagree_tube_cap (A := PAB) Hm a) a1 ht)^).
      exact (ap (fun z => elv (psh_pi_app U El A B pshpic El_pshpic z a1))
               (t.2 m L g f _ h _ (pi_face_pt x xn r' f p g) (pi_face_end r' f p g)^)).
    Qed.

    Lemma pi_comp_cap : PAgree (A := PAB) b pi_comp.
    Proof.
      intros m f h p. refine ((eissect (El_pshpic _ _) _)^ @ ap (El_pshpic _ _)^-1 _).
      apply path_pshtm; intros [L [g a0]]. apply elv_inj.
      refine (_ @ (elv_pi_term_value pshpic El_pshpic KA KB x xn r r' φ t b a f p g a0)^).
      pose (Hm := cat_comp (cat_comp g f) (cube_wk n) : hom (cube (rkl_ob L)) (cube n)).
      assert (hc : ds_holds (cap_sieve (rkl_ob L) (dim_subst r Hm))
                     (dim_inst (rkl_ob L) (dim_subst r' Hm))).
      { refine (transport (fun S => ds_holds S _) (cap_sieve_pull Hm r) _).
        change (ds_holds (cap_sieve n r) (pi_end r' Hm)).
        exact (transport (ds_holds (cap_sieve n r)) (pi_face_end r' f p g)^
                 (ds_closed (cap_sieve n r) g f h)). }
      pose (a1 := transport (fun ρ => El (cpsh_ob A (L; ρ))) (pi_face_pt x xn r' f p g) a0).
      refine ((psh_pi_app_restr U El A B pshpic El_pshpic g (pi_face_pt x xn r' f p g) (b.1 m f h)
                 a1 a0 (elv_transport (fun ρ => cpsh_ob A (L; ρ)) _ _)^)^ @ _).
      refine (_ @ (pi_value_cap pshpic El_pshpic KA KB (genel_restrict (cube_lift Hm) x)
                    (isnaturalel_restrict _ xn) (dim_subst r Hm) (dim_subst r' Hm) (ds_pull φ Hm)
                    (tube_restrict (A := PAB) Hm t) (cap_restrict (A := PAB) Hm b)
                    (pagree_tube_cap (A := PAB) Hm a) a1 hc)^).
      exact (ap (fun z => elv (psh_pi_app U El A B pshpic El_pshpic z a1))
               (b.2 m L g f _ h _ (pi_face_pt x xn r' f p g) (pi_face_end r' f p g)^)).
    Qed.

  End Comp.

  (** * 3. Uniformity and the Kan structure *)

  Lemma pi_comp_uniform {j n : nat} (h : hom (cube j) (cube n)) (x : GenEl (Γ := Γ) (cube (S n)))
    (xn : IsNaturalEl x) (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube PAB x φ)
    (b : Cap PAB x r) (a : PAgree (A := PAB) t b)
    : pi_comp (genel_restrict (cube_lift h) x) (isnaturalel_restrict _ xn) (dim_subst r h)
        (dim_subst r' h) (ds_pull φ h) (tube_restrict (A := PAB) h t)
        (cap_restrict (A := PAB) h b) (pagree_tube_cap (A := PAB) h a)
      = cap_restrict (A := PAB) h (pi_comp x xn r r' φ t b a).
  Proof.
    apply path_pfam; intros m0 f0 p0. apply (ap (El_pshpic _ _)^-1).
    apply path_pshtm; intros [L [g a0]]. apply elv_inj.
    refine (elv_pi_term_value pshpic El_pshpic KA KB _ _ _ _ _ _ _ _ f0 p0 g a0 @ _
            @ (elv_pi_term_value pshpic El_pshpic KA KB x xn r r' φ t b a _ _ g a0)^).
    pose (EH := (assoc _ _ h)^ @ ap (cat_comp _) (cube_lift_wk h)^ @ assoc _ (cube_lift h) _
                @ ap (fun s => cat_comp s (cube_wk n)) (assoc g f0 (cube_lift h))^
                : cat_comp (cat_comp (cat_comp g f0) (cube_wk j)) h
                  = cat_comp (cat_comp g (cat_comp f0 (cube_lift h))) (cube_wk n)).
    refine (pi_value_at_comp pshpic El_pshpic KA KB x xn r r' φ t b a h _ _
              (transport (fun ρ => El (cpsh_ob A (L; ρ)))
                 (ap (fun s => x L (pi_end r' s)) EH^)
                 (transport (fun ρ => El (cpsh_ob A (L; ρ)))
                    (pi_face_pt x xn r' (cat_comp f0 (cube_lift h)) _ g) a0)) _ @ _).
    - exact (elv_transport (fun ρ => cpsh_ob A (L; ρ)) _ _
             @ (elv_transport (fun ρ => cpsh_ob A (L; ρ)) _ _
                @ elv_transport (fun ρ => cpsh_ob A (L; ρ)) _ _)^).
    - exact (pi_value_at_congr pshpic El_pshpic KA KB x xn r r' φ t b a EH _ _
               (elv_transport (fun ρ => cpsh_ob A (L; ρ)) _ _)).
  Qed.

  (** [Π(A, B)] is a Kan fibration. *)
  Definition kan_pi : KanStr PAB.
  Proof.
    snapply Build_KanStr.
    - exact (fun n x xn r r' φ t b a => pi_comp x xn r r' φ t b a).
    - intros n x xn r r' φ t b a. exact (pi_comp_tube x xn r r' φ t b a).
    - intros n x xn r r' φ t b a. exact (pi_comp_cap x xn r r' φ t b a).
    - intros j n h x xn r r' φ t b a. exact (pi_comp_uniform h x xn r r' φ t b a).
  Defined. (* data: the composite of the Π-type *)

  Example kan_pi_comp {n : nat} (x : GenEl (Γ := Γ) (cube (S n))) (xn : IsNaturalEl x)
    (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube PAB x φ) (b : Cap PAB x r)
    (a : PAgree (A := PAB) t b)
    : kan_comp kan_pi x xn r r' φ t b a = pi_comp x xn r r' φ t b a := idpath.

End KanPi.

Arguments pi_comp {_ U El Γ A B} pshpic El_pshpic KA KB {n} x xn r r' φ t b a.
Arguments kan_pi {_ U El Γ A B} pshpic El_pshpic KA KB.
