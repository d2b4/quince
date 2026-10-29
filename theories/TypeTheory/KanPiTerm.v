(** The terms of the Kan composite in the Π-type of the presheaf model of
    codes over a cubical set. A composition problem in [Π(A, B)] over a
    line [x] of [[n + 1]] restricts along every [h : [k] -> [n]]; the
    value of the restricted problem at a point over its end is
    [KanPiValue]'s [pi_value]. It depends on [h] only through [h], the
    value along [h1] of the problem restricted along [h0] is the value
    along [h1 · h0], and moving a value along [w] gives the value along
    [w · h]. At a map [f] in the face [z = r'], the values along
    [(g · f) · wk], at the points [a] over [x (g · f)], form a term over
    the representable [y m] of the Π-fibre at [x f], natural in
    [(g, a)].

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Theorem 5.12, (5.21)-(5.23), page 13; Bezem, Coquand and Huber, "A
    model of type theory in cubical sets", TYPES 2013 (LIPIcs 26, 2014),
    Theorem 5, page 118, where the composite is a family of dependent
    functions, one at each restriction [f : I - x -> K], with their
    naturality (1).

    Contents:
    1. The value along a map of cubes
    2. Composition and restriction
    3. The term at a map in the face

    Layer: TypeTheory.
    Dependencies: KanPiValue, KanPiApp, KanCoe, KanSigma, KanStructure,
    KanFamily, CubeCofibration, CubeSieve, CartesianCube, PresheafPi,
    PresheafPiData, PresheafTerms, PresheafCwF, PresheafTypes;
    Categories Category, Functor, Presheaf, Elements, Yoneda; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Presheaf Elements Yoneda RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafTerms PresheafCwF PresheafPiData PresheafPi KanFamily KanStructure KanFill KanCoe
  KanSigma KanPiApp KanPiValue.

Section KanPiTerm.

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
  Local Notation data := (psh_pi_data U El cart_cube A B).

  Context (KA : KanStr A) (KB : KanStr B).

  (** * 1. The value along a map of cubes *)

  (** The end [z = r' h] of the line restricted along [h], in [x]. *)
  Definition pi_end {k n : nat} (r' : dim_term n) (h : hom (cube k) (cube n))
    : hom (cube k) (cube (S n))
    := cat_comp (dim_inst k (dim_subst r' h)) (cube_lift h).

  Example pi_end_id {n : nat} (r' : dim_term n)
    : pi_end r' (cat_id (cube n)) = cat_comp (dim_inst n (dim_subst r' (cat_id (cube n))))
                                      (cube_lift (cat_id (cube n)))
    := idpath.

  Section At.

    Context {n : nat} (x : GenEl (Γ := Γ) (cube (S n))) (xn : IsNaturalEl x)
      (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube PAB x φ) (b : Cap PAB x r)
      (a : PAgree (A := PAB) t b).

    (** The value of the problem restricted along [h], at [v]. *)
    Definition pi_value_at {k : nat} (h : hom (cube k) (cube n))
      (v : El (cpsh_ob A (cube k; x (cube k) (pi_end r' h))))
      : El (cpsh_ob B (cube k; (x (cube k) (pi_end r' h); v)))
      := pi_value pshpic El_pshpic KA KB (genel_restrict (cube_lift h) x)
           (isnaturalel_restrict _ xn) (dim_subst r h) (dim_subst r' h) (ds_pull φ h)
           (tube_restrict (A := PAB) h t) (cap_restrict (A := PAB) h b)
           (pagree_tube_cap (A := PAB) h a) v.

    Example pi_value_at_unfold {k : nat} (h : hom (cube k) (cube n))
      (v : El (cpsh_ob A (cube k; x (cube k) (pi_end r' h))))
      : pi_value_at h v
        = pi_value pshpic El_pshpic KA KB (genel_restrict (cube_lift h) x)
            (isnaturalel_restrict _ xn) (dim_subst r h) (dim_subst r' h) (ds_pull φ h)
            (tube_restrict (A := PAB) h t) (cap_restrict (A := PAB) h b)
            (pagree_tube_cap (A := PAB) h a) v
      := idpath.

    Lemma pi_value_at_congr {k : nat} {h1 h2 : hom (cube k) (cube n)} (eh : h1 = h2)
      (v1 : El (cpsh_ob A (cube k; x (cube k) (pi_end r' h1))))
      (v2 : El (cpsh_ob A (cube k; x (cube k) (pi_end r' h2)))) (ev : elv v1 = elv v2)
      : elv (pi_value_at h1 v1) = elv (pi_value_at h2 v2).
    Proof. destruct eh. destruct (elv_inj ev). reflexivity. Qed.

  End At.

  (** * 2. Composition and restriction *)

  (** The value along [h1] of the problem restricted along [h0] is the
      value along [h1 · h0]. *)
  Lemma pi_value_at_comp {n j k : nat} (x : GenEl (Γ := Γ) (cube (S n))) (xn : IsNaturalEl x)
    (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube PAB x φ) (b : Cap PAB x r)
    (a : PAgree (A := PAB) t b) (h0 : hom (cube j) (cube n)) (h1 : hom (cube k) (cube j))
    (v1 : El (cpsh_ob A (cube k; x (cube k) (cat_comp (pi_end (dim_subst r' h0) h1)
                                               (cube_lift h0)))))
    (v2 : El (cpsh_ob A (cube k; x (cube k) (pi_end r' (cat_comp h1 h0)))))
    (ev : elv v1 = elv v2)
    : elv (pi_value_at (genel_restrict (cube_lift h0) x) (isnaturalel_restrict _ xn)
             (dim_subst r h0) (dim_subst r' h0) (ds_pull φ h0) (tube_restrict (A := PAB) h0 t)
             (cap_restrict (A := PAB) h0 b) (pagree_tube_cap (A := PAB) h0 a) h1 v1)
      = elv (pi_value_at x xn r r' φ t b a (cat_comp h1 h0) v2).
  Proof.
    pose (Q := fun (m : cart_cube) (f : hom m (cube (S k)))
      => (assoc f (cube_lift h1) (cube_lift h0))^ @ ap (cat_comp f) (cube_lift_comp h1 h0)^
      : cat_comp (cat_comp f (cube_lift h1)) (cube_lift h0)
        = cat_comp f (cube_lift (cat_comp h1 h0))).
    refine (pi_value_congr pshpic El_pshpic KA KB _ _ (fun m f => ap (x m) (Q m f))
              (dim_subst_comp r h1 h0)^ (dim_subst_comp r' h1 h0)^
              (ap10 (ds_pull_comp _ _ _ h0 h1) φ)^ _ _ _ _ _ _ _ _ v1 v2 ev).
    - intros m f h h'. exact (@elv_pfam _ U El Γ PAB _ _ _ t m _ _ (Q m f) _ _).
    - intros m f h h'. exact (@elv_pfam _ U El Γ PAB _ _ _ b m _ _ (Q m f) _ _).
  Qed.

  Section Act.

    Context {n : nat} (x : GenEl (Γ := Γ) (cube (S n))) (xn : IsNaturalEl x)
      (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube PAB x φ) (b : Cap PAB x r)
      (a : PAgree (A := PAB) t b).

    Local Notation at_ := (pi_value_at x xn r r' φ t b a).

    (** The end of the line restricted along [w · h], against the end of
        the line restricted along [h], restricted along [w]. *)
    Lemma pi_end_comp {j k : nat} (w : hom (cube j) (cube k)) (h : hom (cube k) (cube n))
      : cat_comp w (pi_end r' h)
        = cat_comp (pi_end (dim_subst r' h) w) (cube_lift h).
    Proof.
      unfold pi_end. refine (assoc w _ _ @ _). apply (ap (fun z => cat_comp z (cube_lift h))).
      exact (dim_inst_restrict w (dim_subst r' h)).
    Qed.

    (** A value along [h] moved along [w], at any equal points, is the
        value along [w · h]. *)
    Lemma pi_value_at_act {j k : nat} (w : hom (cube j) (cube k)) (h : hom (cube k) (cube n))
      (v : El (cpsh_ob A (cube k; x (cube k) (pi_end r' h))))
      (v3 : El (cpsh_ob A (cube j; x (cube j) (pi_end r' (cat_comp w h)))))
      {γ1 : Ext (cube k)} {δ1 : Ext (cube j)} (e : @fmor _ _ Ext (cube k) (cube j) w γ1 = δ1)
      (y : El (cpsh_ob B (cube k; γ1))) (P1 : γ1 = (x (cube k) (pi_end r' h); v))
      (ey : elv y = elv (at_ h v))
      (P2 : δ1 = (x (cube j) (pi_end r' (cat_comp w h)); v3))
      : elv (cpsh_mor B (a := (cube k; γ1)) (b := (cube j; δ1)) (w; e) y)
        = elv (at_ (cat_comp w h) v3).
    Proof.
      (* the end of [h] moved along [w], against the end of [w · h] *)
      pose (Pend := ap (x (cube j)) ((assoc _ _ _)^ @ ap (cat_comp _) (cube_lift_comp w h)^
                                      @ ap (fun s => cat_comp (dim_inst j s)
                                                       (cube_lift (cat_comp w h)))
                                           (dim_subst_comp r' w h)^)
                : x (cube j) (cat_comp (pi_end (dim_subst r' h) w) (cube_lift h))
                  = x (cube j) (pi_end r' (cat_comp w h))).
      pose (v2 := transport (fun ρ => El (cpsh_ob A (cube j; ρ))) Pend^ v3).
      pose (e2 := (ap (@fmor _ _ Ext (cube k) (cube j) w) P1)^ @ e @ P2
                  @ (path_sigma' (fun ρ => El (cpsh_ob A (cube j; ρ))) Pend^ idpath)).
      refine (@elv_cpsh_mor _ U El Ext B (cube k) (cube j) _ _ _ _ P1
                (P2 @ path_sigma' _ Pend^ idpath) (w; e) (w; e2) idpath _ _ ey @ _).
      refine ((pi_value_restrict pshpic El_pshpic KA KB w (genel_restrict (cube_lift h) x)
                 (isnaturalel_restrict _ xn) (dim_subst r h) (dim_subst r' h) (ds_pull φ h)
                 (tube_restrict (A := PAB) h t) (cap_restrict (A := PAB) h b)
                 (pagree_tube_cap (A := PAB) h a) v v2 e2)^ @ _).
      exact (pi_value_at_comp x xn r r' φ t b a h w v2 v3 (elv_transport _ Pend^ v3)).
    Qed.

    (** * 3. The term at a map in the face *)

    Section Term.

      Context {m : cart_cube} (f : hom m (cube (S n))) (p : ds_holds (cap_sieve n r') f).

      (** [(g · f) · wk], along which the problem is restricted at [g]. *)
      Definition pi_face_map {L : cart_cube} (g : hom L m) : hom (cube (rkl_ob L)) (cube n)
        := cat_comp (cat_comp g f) (cube_wk n).

      Example pi_face_map_value {L : cart_cube} (g : hom L m)
        : pi_face_map g = cat_comp (cat_comp g f) (cube_wk n) := idpath.

      Lemma pi_face_end {L : cart_cube} (g : hom L m) : pi_end r' (pi_face_map g) = cat_comp g f.
      Proof.
        exact ((dim_inst_restrict (pi_face_map g) r')^
               @ cap_face_factor r' (cat_comp g f) (ds_closed (cap_sieve n r') g f p)).
      Qed.

      Definition pi_face_pt {L : cart_cube} (g : hom L m)
        : @fmor _ _ Γ m L g (x m f) = x L (pi_end r' (pi_face_map g))
        := xn m L g f @ ap (x L) (pi_face_end g)^.

      (** The value at [(g, a0)]: the value along [(g · f) · wk] at [a0]. *)
      Definition pi_term_value {L : cart_cube} (g : hom L m)
        (a0 : El (cpsh_ob A (L; @fmor _ _ Γ m L g (x m f))))
        : El (cpsh_ob B (L; (@fmor _ _ Γ m L g (x m f); a0)))
        := transport (fun w => El (cpsh_ob B (L; w)))
             (path_sigma' (fun ρ => El (cpsh_ob A (L; ρ))) (pi_face_pt g) idpath)^
             (at_ (pi_face_map g)
                (transport (fun ρ => El (cpsh_ob A (L; ρ))) (pi_face_pt g) a0)).

      Lemma elv_pi_term_value {L : cart_cube} (g : hom L m)
        (a0 : El (cpsh_ob A (L; @fmor _ _ Γ m L g (x m f))))
        : elv (pi_term_value g a0)
          = elv (at_ (pi_face_map g)
                   (transport (fun ρ => El (cpsh_ob A (L; ρ))) (pi_face_pt g) a0)).
      Proof. exact (elv_transport (fun w => cpsh_ob B (L; w)) _ _). Qed.

      (** The values form a term over [y m]. *)
      Definition pi_term : PiTm U El cart_cube (data (m; x m f)).
      Proof.
        srefine ((fun z => pi_term_value z.2.1 z.2.2); _).
        intros [L [g a0]] [L' [g' a0']] [w ew]. apply elv_inj.
        change (hom (cube (rkl_ob L')) (cube (rkl_ob L))) in w.
        pose (EH := assoc w (cat_comp g f) (cube_wk n)
                    @ ap (fun s => cat_comp s (cube_wk n))
                         (assoc w g f @ ap (fun s => cat_comp s f) (pr1_path ew))
                    : cat_comp w (pi_face_map g) = pi_face_map g').
        pose (Q' := pi_face_pt g' @ ap (fun h0 => x L' (pi_end r' h0)) EH^).
        refine (pi_value_at_act (k := rkl_ob L) (j := rkl_ob L') w (pi_face_map g) _
                  (transport (fun ρ => El (cpsh_ob A (L'; ρ))) Q' a0') _ _
                  (path_sigma' (fun ρ => El (cpsh_ob A (L; ρ))) (pi_face_pt g) idpath)
                  (elv_pi_term_value g a0)
                  (path_sigma' (fun ρ => El (cpsh_ob A (L'; ρ))) Q' idpath) @ _).
        refine (pi_value_at_congr _ _ _ _ _ _ _ _ EH _ _ _ @ (elv_pi_term_value g' a0')^).
        exact (elv_transport (fun ρ => cpsh_ob A (L'; ρ)) _ _
               @ (elv_transport (fun ρ => cpsh_ob A (L'; ρ)) _ _)^).
      Defined. (* data: the composite's terms *)

      Example pi_term_at {L : cart_cube} (g : hom L m)
        (a0 : El (cpsh_ob A (L; @fmor _ _ Γ m L g (x m f))))
        : pi_term.1 (L; (g; a0)) = pi_term_value g a0 := idpath.

    End Term.

  End Act.

End KanPiTerm.

Arguments pi_value_at {_ U El Γ A B} pshpic El_pshpic KA KB {n} x xn r r' φ t b a {k} h v.
Arguments pi_value_at_congr {_ U El Γ A B} pshpic El_pshpic KA KB {n} x xn r r' φ t b a {k h1 h2}
  eh v1 v2 ev.
Arguments pi_value_at_comp {_ U El Γ A B} pshpic El_pshpic KA KB {n j k} x xn r r' φ t b a h0 h1
  v1 v2 ev.
Arguments pi_term_value {_ U El Γ A B} pshpic El_pshpic KA KB {n} x xn r r' φ t b a {m} f p {L}
  g a0.
Arguments elv_pi_term_value {_ U El Γ A B} pshpic El_pshpic KA KB {n} x xn r r' φ t b a {m} f p
  {L} g a0.
Arguments pi_term {_ U El Γ A B} pshpic El_pshpic KA KB {n} x xn r r' φ t b a {m} f p.
