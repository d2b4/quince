(** The values of the Kan composite in the Π-type of the presheaf model
    of codes over a cubical set. Given a composition problem in
    [Π(A, B)] over a line [y] of [[k + 1]], from [r] to [r'], and a point
    [v] of [A] over the end [z = r'] of the line, coerce [v] over the
    whole line from [r'], apply the tube and the cap to the coerced
    family, compose the resulting problem in [B] over the line of pairs
    from [r] to [r'], and read the composite at the end, where the
    coerced family is [v] again. The value depends on the problem only
    through its points, and it commutes with restriction along every map
    of cubes: the value of the restricted problem at [v] moved along the
    map is the value at [v] moved along it. Where the tube or the cap is
    defined at the end, the value is the tube or the cap applied to
    [v].

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Theorem 5.12, (5.21)-(5.23), page 13, where the composite at [a1] is
    the composite in [A2] of [f2] and [g (f1 e)] over [q = ⟨p, f1⟩],
    [f1] filling from [a1] with the empty partial element; Bezem, Coquand
    and Huber, "A model of type theory in cubical sets", TYPES 2013
    (LIPIcs 26, 2014), Theorem 5, page 118, for the presheaf form: the
    composite is a family of dependent functions, one at each
    restriction [f : I - x -> K], natural in [f].

    Contents:
    1. The value at a point over the end
    2. Its congruence
    3. Its restriction along maps of cubes
    4. At the tube and the cap

    Layer: TypeTheory.
    Dependencies: KanPiApp, KanCoe, KanFill, KanSigma, KanStructure,
    KanFamily, CubeCofibration, CubeSieve, CartesianCube, PresheafPiData,
    PresheafCwF, PresheafTypes; Categories Category, Functor, Presheaf,
    Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Presheaf Elements Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCwF PresheafPiData KanFamily KanStructure KanFill KanCoe KanSigma KanPiApp.

(** [⟨id, r'⟩ · u = u · ⟨id, r' u⟩], the end moved along [u]. *)
Lemma dim_inst_restrict `{Funext} {j k : nat} (u : hom (cube j) (cube k)) (r' : dim_term k)
  : cat_comp u (dim_inst k r') = cat_comp (dim_inst j (dim_subst r' u)) (cube_lift u).
Proof.
  apply path_forall. intros [i|[]]; cbn; [| reflexivity].
  change (u i = dim_subst (dim_subst (u i) (cube_wk j)) (dim_inst j (dim_subst r' u))).
  destruct (u i); reflexivity.
Qed.

Section KanPiValue.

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
  Local Notation app := (pfam_app U El A B pshpic El_pshpic).

  Context (KA : KanStr A) (KB : KanStr B).

  (** * 1. The value at a point over the end *)

  Section Value.

    Context {k : nat} (y : GenEl (Γ := Γ) (cube (S k))) (yn : IsNaturalEl y)
      (r r' : dim_term k) (φ : DSieve (cube k)) (t : Tube PAB y φ) (b : Cap PAB y r)
      (a : PAgree (A := PAB) t b) (v : El (cpsh_ob A (cube k; y (cube k) (dim_inst k r')))).

    (** [v] coerced over the line from [r']. *)
    Definition pi_coe : PFam A y (ds_top (cube (S k))) := kan_coe_fill KA y yn r' v.

    Example pi_coe_end : pi_coe.1 (cube k) (dim_inst k r') idpath = v
      := kan_coe_fill_end KA y yn r' v idpath.

    Definition pi_tube2 : Tube B (ext_line pi_coe) φ := app t pi_coe.

    Definition pi_cap2 : Cap B (ext_line pi_coe) r := app b pi_coe.

    Example pi_tube2_value (m : cart_cube) (f : hom m (cube (S k)))
      (h : ds_holds (ds_pull φ (cube_wk k)) f)
      : pi_tube2.1 m f h = psh_pi_app U El A B pshpic El_pshpic (t.1 m f h) (pi_coe.1 m f idpath)
      := idpath.

    (** The composite in [B] over the line of pairs. *)
    Definition pi_comp2 : Cap B (ext_line pi_coe) r'
      := kan_comp KB (ext_line pi_coe) (isnaturalel_ext yn pi_coe) r r' φ pi_tube2 pi_cap2
           (pagree_app U El A B pshpic El_pshpic a pi_coe).

    (** The composite at the end, over [v]. *)
    Definition pi_value : El (cpsh_ob B (cube k; (y (cube k) (dim_inst k r'); v)))
      := transport (fun w => El (cpsh_ob B (cube k; (y (cube k) (dim_inst k r'); w))))
           (kan_coe_fill_end KA y yn r' v idpath)
           (pi_comp2.1 (cube k) (dim_inst k r') (cap_inst_holds r')).

    Example pi_comp2_tube (m : cart_cube) (f : hom m (cube (S k)))
      (h : ds_holds (ds_pull φ (cube_wk k)) f) (h' : ds_holds (cap_sieve k r') f)
      : pi_tube2.1 m f h = pi_comp2.1 m f h'
      := kan_comp_tube KB _ _ r r' φ _ _ _ m f h h'.

    Example pi_value_code
      : (elv (pi_comp2.1 (cube k) (dim_inst k r') (cap_inst_holds r'))).1
        = cpsh_ob B (cube k; (y (cube k) (dim_inst k r'); pi_coe.1 _ (dim_inst k r') idpath))
      := idpath.

    Lemma elv_pi_value
      : elv pi_value = elv (pi_comp2.1 (cube k) (dim_inst k r') (cap_inst_holds r')).
    Proof. exact (elv_transport (fun w => cpsh_ob B (cube k; (_; w))) _ _). Qed.

  End Value.

  (** * 2. Its congruence *)

  (** Problems over equal lines, with the same ends and cofibration, whose
      tubes and caps have equal values, have equal values at equal points. *)
  Lemma pi_value_congr {k : nat} {y1 y2 : GenEl (Γ := Γ) (cube (S k))} (yn1 : IsNaturalEl y1)
    (yn2 : IsNaturalEl y2) (p : forall (m : cart_cube) (f : hom m (cube (S k))), y1 m f = y2 m f)
    {r1 r2 r1' r2' : dim_term k} (er : r1 = r2) (er' : r1' = r2') {φ1 φ2 : DSieve (cube k)}
    (eφ : φ1 = φ2) (t1 : Tube PAB y1 φ1) (b1 : Cap PAB y1 r1) (a1 : PAgree (A := PAB) t1 b1)
    (t2 : Tube PAB y2 φ2) (b2 : Cap PAB y2 r2) (a2 : PAgree (A := PAB) t2 b2)
    (pt : forall m f h h', elv (t1.1 m f h) = elv (t2.1 m f h'))
    (pb : forall m f h h', elv (b1.1 m f h) = elv (b2.1 m f h'))
    (v1 : El (cpsh_ob A (cube k; y1 (cube k) (dim_inst k r1'))))
    (v2 : El (cpsh_ob A (cube k; y2 (cube k) (dim_inst k r2')))) (ev : elv v1 = elv v2)
    : elv (pi_value y1 yn1 r1 r1' φ1 t1 b1 a1 v1) = elv (pi_value y2 yn2 r2 r2' φ2 t2 b2 a2 v2).
  Proof.
    assert (P : y1 = y2).
    { apply path_forall; intro m. apply path_forall; intro f. exact (p m f). }
    destruct P, er, er', eφ, (elv_inj ev), (path_ishprop yn1 yn2).
    assert (et : t1 = t2).
    { apply path_pfam; intros m f h. exact (elv_inj (pt m f h h)). }
    assert (eb : b1 = b2).
    { apply path_pfam; intros m f h. exact (elv_inj (pb m f h h)). }
    destruct et, eb, (path_ishprop a1 a2). reflexivity.
  Qed.

  (** * 3. Its restriction along maps of cubes *)

  Lemma pi_value_restrict {j k : nat} (u : hom (cube j) (cube k))
    (y : GenEl (Γ := Γ) (cube (S k))) (yn : IsNaturalEl y) (r r' : dim_term k)
    (φ : DSieve (cube k)) (t : Tube PAB y φ) (b : Cap PAB y r) (a : PAgree (A := PAB) t b)
    (v : El (cpsh_ob A (cube k; y (cube k) (dim_inst k r'))))
    (v2 : El (cpsh_ob A (cube j; y (cube j)
                                  (cat_comp (dim_inst j (dim_subst r' u)) (cube_lift u)))))
    (e2 : @fmor _ _ Ext (cube k) (cube j) u (y (cube k) (dim_inst k r'); v)
          = (y (cube j) (cat_comp (dim_inst j (dim_subst r' u)) (cube_lift u)); v2))
    : elv (pi_value (genel_restrict (cube_lift u) y) (isnaturalel_restrict _ yn)
             (dim_subst r u) (dim_subst r' u) (ds_pull φ u) (tube_restrict (A := PAB) u t)
             (cap_restrict (A := PAB) u b) (pagree_tube_cap (A := PAB) u a) v2)
      = elv (cpsh_mor B (a := (cube k; (y (cube k) (dim_inst k r'); v)))
               (b := (cube j; (y (cube j) (cat_comp (dim_inst j (dim_subst r' u))
                                             (cube_lift u)); v2)))
               (u; e2) (pi_value y yn r r' φ t b a v)).
  Proof.
    pose (F := pi_coe y yn r' v).
    pose (pv := (cpsh_mor_along U El cart_cube A u _ (pr1_path e2) v)^ @ pr2_path e2).
    pose (F2 := pi_coe (genel_restrict (cube_lift u) y) (isnaturalel_restrict _ yn)
                  (dim_subst r' u) v2).
    pose (PU := fun m f => kan_coe_fill_uniform KA u y yn r' v v2 _ pv m f idpath idpath
                : F2.1 m f idpath = F.1 m (cat_comp f (cube_lift u)) idpath).
    refine (elv_pi_value _ _ _ _ _ _ _ _ _ @ _).
    (* the problem in [B] of the restricted problem is the restricted problem in [B] *)
    snrefine (kan_comp_elv KB (isnaturalel_restrict (cube_lift u) (isnaturalel_ext yn F)) _
                (fun m f => ap (fun w => (y m (cat_comp f (cube_lift u)); w)) (PU m f)^)
                idpath idpath idpath (tube_restrict (A := B) u (pi_tube2 y yn r' φ t v))
                (cap_restrict (A := B) u (pi_cap2 y yn r r' b v))
                (pagree_tube_cap (A := B) u (pagree_app U El A B pshpic El_pshpic a F))
                _ _ _ _ _ (cube j) (dim_inst j (dim_subst r' u)) (cap_inst_holds _) _ @ _).
    1,2: intros m0 f0 h0 h0';
      exact (elv_psh_pi_app U El A B pshpic El_pshpic idpath (elv_pfam _ idpath _ _)
               (ap elv (PU m0 f0))).
    refine (ap elv (pfam_ap_value (A := B)
                      (kan_comp_uniform KB u (ext_line F) (isnaturalel_ext yn F) r r' φ _ _ _)
                      (cube j) _ _) @ _).
    (* the restricted composite at the end is the composite at the moved end *)
    refine (@elv_pfam _ U El Ext B _ _ _ (pi_comp2 y yn r r' φ t b a v) (cube j) _ _
              (dim_inst_restrict u r')^ _
              (ds_closed (cap_sieve k r') u (dim_inst k r') (cap_inst_holds r')) @ _).
    refine ((ap elv ((pi_comp2 y yn r r' φ t b a v).2 (cube k) (cube j) u (dim_inst k r') _
                       (cap_inst_holds r') _
                       (isnaturalel_ext yn F (cube k) (cube j) u (dim_inst k r')) idpath))^
            @ _).
    refine (@elv_cpsh_mor _ U El Ext B (cube k) (cube j) _ _ _ _ _ _ _ _ _ _ _ _).
    - exact (path_ext_pt A idpath (ap elv (kan_coe_fill_end KA y yn r' v idpath))).
    - refine (path_ext_pt A (ap (y (cube j)) (dim_inst_restrict u r')) _).
      refine (elv_pfam F (dim_inst_restrict u r') idpath idpath @ _).
      refine (ap elv (PU (cube j) (dim_inst j (dim_subst r' u)))^ @ _).
      exact (ap elv (kan_coe_fill_end KA (genel_restrict (cube_lift u) y)
                       (isnaturalel_restrict _ yn) (dim_subst r' u) v2 idpath)).
    - reflexivity.
    - exact (elv_pi_value _ _ _ _ _ _ _ _ _)^.
  Qed.

  (** * 4. At the tube and the cap *)

  Lemma pi_value_tube {k : nat} (y : GenEl (Γ := Γ) (cube (S k))) (yn : IsNaturalEl y)
    (r r' : dim_term k) (φ : DSieve (cube k)) (t : Tube PAB y φ) (b : Cap PAB y r)
    (a : PAgree (A := PAB) t b) (v : El (cpsh_ob A (cube k; y (cube k) (dim_inst k r'))))
    (h : ds_holds (ds_pull φ (cube_wk k)) (dim_inst k r'))
    : elv (pi_value y yn r r' φ t b a v)
      = elv (psh_pi_app U El A B pshpic El_pshpic (t.1 (cube k) (dim_inst k r') h) v).
  Proof.
    refine (elv_pi_value _ _ _ _ _ _ _ _ _ @ _).
    refine ((ap elv (kan_comp_tube KB _ _ r r' φ _ _ _ (cube k) (dim_inst k r') h
                       (cap_inst_holds r')))^ @ _).
    exact (elv_psh_pi_app U El A B pshpic El_pshpic idpath idpath
             (ap elv (kan_coe_fill_end KA y yn r' v idpath))).
  Qed.

  Lemma pi_value_cap {k : nat} (y : GenEl (Γ := Γ) (cube (S k))) (yn : IsNaturalEl y)
    (r r' : dim_term k) (φ : DSieve (cube k)) (t : Tube PAB y φ) (b : Cap PAB y r)
    (a : PAgree (A := PAB) t b) (v : El (cpsh_ob A (cube k; y (cube k) (dim_inst k r'))))
    (h : ds_holds (cap_sieve k r) (dim_inst k r'))
    : elv (pi_value y yn r r' φ t b a v)
      = elv (psh_pi_app U El A B pshpic El_pshpic (b.1 (cube k) (dim_inst k r') h) v).
  Proof.
    refine (elv_pi_value _ _ _ _ _ _ _ _ _ @ _).
    refine ((ap elv (kan_comp_cap KB _ _ r r' φ _ _ _ (cube k) (dim_inst k r') h
                       (cap_inst_holds r')))^ @ _).
    exact (elv_psh_pi_app U El A B pshpic El_pshpic idpath idpath
             (ap elv (kan_coe_fill_end KA y yn r' v idpath))).
  Qed.

End KanPiValue.

Arguments pi_coe {_ U El Γ A} KA {k} y yn r' v.
Arguments pi_value {_ U El Γ A B} pshpic El_pshpic KA KB {k} y yn r r' φ t b a v.
Arguments pi_value_congr {_ U El Γ A B} pshpic El_pshpic KA KB {k y1 y2} yn1 yn2 p
  {r1 r2 r1' r2'} er er' {φ1 φ2} eφ t1 b1 a1 t2 b2 a2 pt pb v1 v2 ev.
Arguments pi_value_restrict {_ U El Γ A B} pshpic El_pshpic KA KB {j k} u y yn r r' φ t b a
  v v2 e2.
Arguments pi_value_tube {_ U El Γ A B} pshpic El_pshpic KA KB {k} y yn r r' φ t b a v h.
Arguments pi_value_cap {_ U El Γ A B} pshpic El_pshpic KA KB {k} y yn r r' φ t b a v h.
