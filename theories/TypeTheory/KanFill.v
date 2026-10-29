(** Filling from composition, for a uniform Kan composition structure on
    a presheaf of codes over a cubical set. A family over a line [x] can
    be moved to a line [x'] with the same points up to paths, by moving
    each value along the path of its point; composition commutes with
    such moves, and with paths of the ends and of the cofibration. The
    filler of a composition problem from [r] is the composite from [r]
    to the line's own name [z]: the problem is weakened to [[n + 2]],
    whose last name [w] is the direction, composed from [r] to [z], and
    the composite, a family on the face [w = z], is restricted along the
    diagonal [⟨id, z/w⟩], which lies in that face everywhere. The filler
    is a family on all of [[n + 1]] that agrees with the tube and with the
    cap, and it commutes with restriction along every map of cubes.

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Lemma 5.10, page 11: a filling structure from a composition
    structure, stable under re-indexing (5.15). Their filler composes
    along [i ⊓ j] with the connections; over the Cartesian cubes the
    composite to a name needs no connections, as in Angiuli, Brunerie,
    Coquand, Harper, Hou and Licata, "Syntax and models of Cartesian
    cubical type theory", MSCS 31(4) (2021), Definition 1, page 431,
    where the ends [r] and [r'] are any dimension terms.

    Contents:
    1. Values along paths of points
    2. Composition along paths of problems
    3. The filler

    Layer: TypeTheory.
    Dependencies: KanSubst, KanStructure, KanFamily, CubeCofibration,
    CubeSieve, CartesianCube, PresheafTypes; Categories Category,
    Functor, Presheaf, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanSubst.

Section KanFill.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Context {Γ : Psh} (A : CodePsh U El (elements Γ)).

  (** * 1. Values along paths of points *)

  (** Two moves of a value to the same point are equal, [Γ m] being a set. *)
  Lemma transport_point_any {m : cart_cube} {γ1 γ2 γ2' γ3 : Γ m} (q : γ1 = γ2) (p : γ2 = γ3)
    (q' : γ1 = γ2') (p' : γ2' = γ3) (v : El (cpsh_ob A (m; γ1)))
    : transport (fun w => El (cpsh_ob A (m; w))) p (transport (fun w => El (cpsh_ob A (m; w))) q v)
      = transport (fun w => El (cpsh_ob A (m; w))) p'
          (transport (fun w => El (cpsh_ob A (m; w))) q' v).
  Proof.
    refine ((transport_pp _ q p v)^ @ _ @ transport_pp _ q' p' v).
    apply (ap (fun e => transport (fun w => El (cpsh_ob A (m; w))) e v)). apply path_ishprop.
  Qed.

  Lemma cpsh_mor_transport {m k : cart_cube} (g : hom k m) {γ γ' : Γ m} {δ δ' : Γ k}
    (p : γ = γ') (q : δ = δ') (e : @fmor _ _ Γ m k g γ = δ) (e' : @fmor _ _ Γ m k g γ' = δ')
    (v : El (cpsh_ob A (m; γ)))
    : cpsh_mor A (a := (m; γ')) (b := (k; δ')) (g; e')
        (transport (fun w => El (cpsh_ob A (m; w))) p v)
      = transport (fun w => El (cpsh_ob A (k; w))) q (cpsh_mor A (a := (m; γ)) (b := (k; δ)) (g; e) v).
  Proof.
    destruct p, q. apply (ap (fun e0 => cpsh_mor A (a := (m; γ)) (b := (k; δ)) (g; e0) v)).
    apply path_ishprop.
  Qed.

  (** A family's values at two equal maps. *)
  Lemma pfam_value_path {c : cart_cube} {x : GenEl c} {S : DSieve c} (t : PFam A x S)
    {m : cart_cube} {f f' : hom m c} (q : f = f') (h : ds_holds S f) (h' : ds_holds S f')
    : t.1 m f' h' = transport (fun w => El (cpsh_ob A (m; w))) (ap (x m) q) (t.1 m f h).
  Proof. destruct q. exact (ap (t.1 m f) (path_ishprop h' h)). Qed.

  (** Equal families have equal values. *)
  Definition pfam_ap_value {c : cart_cube} {x : GenEl c} {S : DSieve c} {t t' : PFam A x S}
    (e : t = t') (m : cart_cube) (f : hom m c) (h : ds_holds S f) : t.1 m f h = t'.1 m f h
    := ap (fun s : PFam A x S => s.1 m f h) e.

  (** [t] moved to a line [x'] with the same points. *)
  Definition pfam_repoint {c : cart_cube} {x x' : GenEl c}
    (p : forall (m : cart_cube) (f : hom m c), x m f = x' m f) {S : DSieve c} (t : PFam A x S)
    : PFam A x' S.
  Proof.
    exists (fun m f h => transport (fun w => El (cpsh_ob A (m; w))) (p m f) (t.1 m f h)).
    intros m k g f f' h h' e q.
    refine (cpsh_mor_transport g (p m f) (p k f') (ap (fmor Γ g) (p m f) @ e @ (p k f')^) e _
            @ _).
    apply ap. apply t.2. exact q.
  Defined. (* data: the moved values are computed with *)

  Example pfam_repoint_value {c : cart_cube} {x x' : GenEl c}
    (p : forall (m : cart_cube) (f : hom m c), x m f = x' m f) {S : DSieve c} (t : PFam A x S)
    (m : cart_cube) (f : hom m c) (h : ds_holds S f)
    : (pfam_repoint p t).1 m f h = transport (fun w => El (cpsh_ob A (m; w))) (p m f) (t.1 m f h)
    := idpath.

  (** * 2. Composition along paths of problems *)

  (** Composites of two problems related by paths of points, ends and
      cofibrations are related by the same paths of points. *)
  Lemma kan_comp_shift (K : KanStr A) {n : nat} {x x' : GenEl (cube (S n))}
    (xn : IsNaturalEl x) (xn' : IsNaturalEl x')
    (p : forall (m : cart_cube) (f : hom m (cube (S n))), x m f = x' m f)
    {r1 r2 r1' r2' : dim_term n} (er : r1 = r2) (er' : r1' = r2')
    {φ1 φ2 : DSieve (cube n)} (eφ : φ1 = φ2)
    (t1 : Tube A x φ1) (b1 : Cap A x r1) (a1 : PAgree (A := A) t1 b1)
    (t2 : Tube A x' φ2) (b2 : Cap A x' r2) (a2 : PAgree (A := A) t2 b2)
    (pt : forall m f h h',
          t2.1 m f h' = transport (fun w => El (cpsh_ob A (m; w))) (p m f) (t1.1 m f h))
    (pb : forall m f h h',
          b2.1 m f h' = transport (fun w => El (cpsh_ob A (m; w))) (p m f) (b1.1 m f h))
    (m : cart_cube) (f : hom m (cube (S n))) (h : ds_holds (cap_sieve n r1') f)
    (h' : ds_holds (cap_sieve n r2') f)
    : (kan_comp K x' xn' r2 r2' φ2 t2 b2 a2).1 m f h'
      = transport (fun w => El (cpsh_ob A (m; w))) (p m f)
          ((kan_comp K x xn r1 r1' φ1 t1 b1 a1).1 m f h).
  Proof.
    destruct er, er', eφ.
    pose (P := path_forall _ _ (fun m => path_forall _ _ (p m)) : x = x').
    refine (_ @ transport_point_any idpath (ap10 (apD10 P m) f) idpath (p m f) _).
    assert (pt' : forall m f h h', t2.1 m f h'
              = transport (fun w => El (cpsh_ob A (m; w))) (ap10 (apD10 P m) f) (t1.1 m f h)).
    { intros. exact (pt _ _ _ _ @ transport_point_any idpath _ idpath _ _). }
    assert (pb' : forall m f h h', b2.1 m f h'
              = transport (fun w => El (cpsh_ob A (m; w))) (ap10 (apD10 P m) f) (b1.1 m f h)).
    { intros. exact (pb _ _ _ _ @ transport_point_any idpath _ idpath _ _). }
    clearbody P. clear pt pb p. destruct P. cbn in pt', pb'.
    assert (et : t2 = t1) by (apply path_pfam; intros; apply pt').
    assert (eb : b2 = b1) by (apply path_pfam; intros; apply pb').
    refine (ap (fun c => c.1 m f h') (kan_comp_congr K x xn' xn r1 r1' φ1 et eb a2 a1) @ _).
    exact (ap ((kan_comp K x xn r1 r1' φ1 t1 b1 a1).1 m f) (path_ishprop h' h)).
  Qed.

  (** * 3. The filler *)

  Lemma dim_inst_lift_wk_id (n : nat)
    : cat_comp (dim_inst (S n) (dim_last n)) (cube_lift (cube_wk n)) = cat_id (cube (S n)).
  Proof. apply path_forall. intros [i|[]]; reflexivity. Qed.

  (** The diagonal [⟨id, z/w⟩] lies in the face [w = z] of [[n + 2]]. *)
  Lemma fill_holds {n : nat} {m : cart_cube} (f : hom m (cube (S n)))
    : ds_holds (cap_sieve (S n) (dim_last n)) (cat_comp f (dim_inst (S n) (dim_last n))).
  Proof. apply (snd (ds_holds_eq _ _ _)). reflexivity. Qed.

  Section Fill.

    Context (K : KanStr A) {n : nat} (x : GenEl (cube (S n))) (xn : IsNaturalEl x)
      (r : dim_term n) (φ : DSieve (cube n)) (t : Tube A x φ) (b : Cap A x r)
      (a : PAgree (A := A) t b).

    (** The composite from [r] to [z] of the problem weakened to [[n + 2]]. *)
    Definition fill_comp : Cap A (genel_restrict (cube_lift (cube_wk n)) x) (dim_last n)
      := kan_comp K _ (isnaturalel_restrict _ xn) (dim_subst r (cube_wk n)) (dim_last n)
           (ds_pull φ (cube_wk n)) (tube_restrict (A := A) (cube_wk n) t) (cap_restrict (A := A) (cube_wk n) b)
           (pagree_tube_cap (A := A) (cube_wk n) a).

    Definition fill_point (m : cart_cube) (f : hom m (cube (S n)))
      : genel_restrict (cube_lift (cube_wk n)) x m (cat_comp f (dim_inst (S n) (dim_last n)))
        = x m f
      := ap (x m) ((assoc f _ _)^ @ ap (cat_comp f) (dim_inst_lift_wk_id n) @ id_right f).

    Definition kan_fill : PFam A x (ds_top (cube (S n)))
      := pfam_repoint fill_point
           (pfam_mono (A := A) (S := ds_top (cube (S n)))
              (fun m f _ => fill_holds f
                 : ds_holds (ds_pull (cap_sieve (S n) (dim_last n))
                               (dim_inst (S n) (dim_last n))) f)
              (pfam_restrict (A := A) (dim_inst (S n) (dim_last n)) fill_comp)).

    Example kan_fill_value (m : cart_cube) (f : hom m (cube (S n)))
      (u : ds_holds (ds_top (cube (S n))) f)
      : kan_fill.1 m f u
        = transport (fun w => El (cpsh_ob A (m; w))) (fill_point m f)
            (fill_comp.1 m (cat_comp f (dim_inst (S n) (dim_last n))) (fill_holds f))
      := idpath.

    Lemma kan_fill_tube : PAgree (A := A) t kan_fill.
    Proof.
      intros m f h u. pose (d := dim_inst (S n) (dim_last n)).
      assert (q : cat_comp (cat_comp f d) (cube_lift (cube_wk n)) = f)
        by exact ((assoc f _ _)^ @ ap (cat_comp f) (dim_inst_lift_wk_id n) @ id_right f).
      assert (hd : ds_holds (ds_pull (ds_pull φ (cube_wk n)) (cube_wk (S n))) (cat_comp f d)).
      { change (ds_holds (ds_pull φ (cube_wk n)) (cat_comp (cat_comp f d) (cube_wk (S n)))).
        refine (transport (fun g => ds_holds (ds_pull φ (cube_wk n)) g) _ h).
        exact ((id_right f)^ @ ap (cat_comp f) (dim_inst_wk (S n) (dim_last n))^ @ assoc f _ _). }
      refine (pfam_value_path t q _ h @ _).
      refine (transport_point_any idpath _ idpath (fill_point m f) _ @ _).
      exact (ap (transport (fun w : Γ m => El (cpsh_ob A (m; w))) (fill_point m f))
               (kan_comp_tube K _ (isnaturalel_restrict _ xn) _ _ _
                  (tube_restrict (A := A) (cube_wk n) t) (cap_restrict (A := A) (cube_wk n) b)
                  (pagree_tube_cap (A := A) (cube_wk n) a) m (cat_comp f d) hd (fill_holds f))).
    Qed.

    Lemma kan_fill_cap : PAgree (A := A) b kan_fill.
    Proof.
      intros m f h u. pose (d := dim_inst (S n) (dim_last n)).
      assert (q : cat_comp (cat_comp f d) (cube_lift (cube_wk n)) = f)
        by exact ((assoc f _ _)^ @ ap (cat_comp f) (dim_inst_lift_wk_id n) @ id_right f).
      assert (hd : ds_holds (cap_sieve (S n) (dim_subst r (cube_wk n))) (cat_comp f d)).
      { apply (snd (ds_holds_eq _ _ _)). apply (fst (ds_holds_eq _ _ _)) in h.
        destruct r; exact h. }
      refine (pfam_value_path b q _ h @ _).
      refine (transport_point_any idpath _ idpath (fill_point m f) _ @ _).
      exact (ap (transport (fun w : Γ m => El (cpsh_ob A (m; w))) (fill_point m f))
               (kan_comp_cap K _ (isnaturalel_restrict _ xn) _ _ _
                  (tube_restrict (A := A) (cube_wk n) t) (cap_restrict (A := A) (cube_wk n) b)
                  (pagree_tube_cap (A := A) (cube_wk n) a) m (cat_comp f d) hd (fill_holds f))).
    Qed.

  End Fill.

  (** The filler depends on the tube and the cap, not on the proofs. *)
  Lemma kan_fill_congr (K : KanStr A) {n : nat} (x : GenEl (cube (S n)))
    (xn xn' : IsNaturalEl x) (r : dim_term n) (φ : DSieve (cube n)) {t t' : Tube A x φ}
    (pt : t = t') {b b' : Cap A x r} (pb : b = b') (a : PAgree (A := A) t b)
    (a' : PAgree (A := A) t' b')
    : kan_fill K x xn r φ t b a = kan_fill K x xn' r φ t' b' a'.
  Proof. destruct (path_ishprop xn xn'), pt, pb, (path_ishprop a a'). reflexivity. Qed.

  Lemma cube_lift_lift_wk {j n : nat} (h : hom (cube j) (cube n))
    : cat_comp (cube_lift (cube_lift h)) (cube_lift (cube_wk n))
      = cat_comp (cube_lift (cube_wk j)) (cube_lift h).
  Proof.
    exact ((cube_lift_comp _ _)^ @ ap cube_lift (cube_lift_wk h) @ cube_lift_comp _ _).
  Qed.

  Lemma dim_inst_last_lift {j n : nat} (h : hom (cube j) (cube n))
    : cat_comp (dim_inst (S j) (dim_last j)) (cube_lift (cube_lift h))
      = cat_comp (cube_lift h) (dim_inst (S n) (dim_last n)).
  Proof.
    apply path_forall. intros [[i|[]]|[]]; cbn; [|reflexivity|reflexivity].
    destruct (h i); reflexivity.
  Qed.

  (** The filler of the restricted problem is the restricted filler. *)
  Lemma kan_fill_uniform (K : KanStr A) {j n : nat} (h : hom (cube j) (cube n))
    (x : GenEl (cube (S n))) (xn : IsNaturalEl x) (r : dim_term n) (φ : DSieve (cube n))
    (t : Tube A x φ) (b : Cap A x r) (a : PAgree (A := A) t b) (m : cart_cube)
    (f : hom m (cube (S j))) (u : ds_holds (ds_top (cube (S j))) f)
    (u' : ds_holds (ds_top (cube (S n))) (cat_comp f (cube_lift h)))
    : (kan_fill K (genel_restrict (cube_lift h) x) (isnaturalel_restrict _ xn) (dim_subst r h)
         (ds_pull φ h) (tube_restrict (A := A) h t) (cap_restrict (A := A) h b)
         (pagree_tube_cap (A := A) h a)).1 m f u
      = (kan_fill K x xn r φ t b a).1 m (cat_comp f (cube_lift h)) u'.
  Proof.
    cbn [kan_fill pfam_repoint pfam_mono pfam_restrict pr1].
    pose (Q := fun (m : cart_cube) (g : hom m (cube (S (S j))))
      => (assoc g _ _)^ @ ap (cat_comp g) (cube_lift_lift_wk h) @ assoc g _ _
      : cat_comp (cat_comp g (cube_lift (cube_lift h))) (cube_lift (cube_wk n))
        = cat_comp (cat_comp g (cube_lift (cube_wk j))) (cube_lift h)).
    assert (er : dim_subst (dim_subst r (cube_wk n)) (cube_lift h)
                 = dim_subst (dim_subst r h) (cube_wk j))
      by (destruct r; reflexivity).
    assert (eφ : ds_pull (ds_pull φ (cube_wk n)) (cube_lift h)
                 = ds_pull (ds_pull φ h) (cube_wk j)).
    { apply path_dsieve. intros d g. cbn. apply (ap (ds_mem φ)).
      exact ((assoc g _ _)^ @ ap (cat_comp g) (cube_lift_wk h) @ assoc g _ _). }
    pose (U1 := kan_comp_uniform K (cube_lift h) _ (isnaturalel_restrict _ xn) _ (dim_last n) _
      (tube_restrict (A := A) (cube_wk n) t) (cap_restrict (A := A) (cube_wk n) b)
      (pagree_tube_cap (A := A) (cube_wk n) a)).
    pose (dj := dim_inst (S j) (dim_last j)).
    unfold fill_comp.
    refine (ap (transport (fun w : Γ m => El (cpsh_ob A (m; w))) _)
      (kan_comp_shift K (isnaturalel_restrict (cube_lift (cube_lift h))
             (isnaturalel_restrict (cube_lift (cube_wk n)) xn)) _
         (fun m g => ap (x m) (Q m g)) er idpath eφ
         (tube_restrict (A := A) (cube_lift h) (tube_restrict (A := A) (cube_wk n) t))
         (cap_restrict (A := A) (cube_lift h) (cap_restrict (A := A) (cube_wk n) b))
         (pagree_tube_cap (A := A) (cube_lift h) (pagree_tube_cap (A := A) (cube_wk n) a))
         (tube_restrict (A := A) (cube_wk j) (tube_restrict (A := A) h t))
         (cap_restrict (A := A) (cube_wk j) (cap_restrict (A := A) h b))
         (pagree_tube_cap (A := A) (cube_wk j) (pagree_tube_cap (A := A) h a))
         _ _ m (cat_comp f dj) (fill_holds f) (fill_holds f)) @ _).
    { intros m0 g h0 h'. exact (pfam_value_path t (Q m0 g) _ _). }
    { intros m0 g h0 h'. exact (pfam_value_path b (Q m0 g) _ _). }
    refine (ap (transport (fun w : Γ m => El (cpsh_ob A (m; w))) _)
      (ap (transport (fun w : Γ m => El (cpsh_ob A (m; w))) _)
         (pfam_ap_value U1 m (cat_comp f dj) (fill_holds f))) @ _).
    refine (_ @ ap (transport (fun w : Γ m => El (cpsh_ob A (m; w))) _)
      (pfam_value_path _ ((assoc f _ _)^ @ ap (cat_comp f) (dim_inst_last_lift h) @ assoc f _ _)
         _ _)^).
    apply transport_point_any.
  Qed.

End KanFill.

Arguments transport_point_any {_ U El Γ} A {m γ1 γ2 γ2' γ3} q p q' p' v.
Arguments cpsh_mor_transport {_ U El Γ} A {m k} g {γ γ' δ δ'} p q e e' v.
Arguments pfam_value_path {_ U El Γ A c x S} t {m f f'} q h h'.
Arguments pfam_ap_value {_ U El Γ A c x S t t'} e m f h.
Arguments pfam_repoint {_ U El Γ A c x x'} p {S} t.
Arguments kan_comp_shift {_ U El Γ A} K {n x x'} xn xn' p {r1 r2 r1' r2'} er er' {φ1 φ2} eφ
  t1 b1 a1 t2 b2 a2 pt pb m f h h'.
Arguments fill_comp {_ U El Γ A} K {n} x xn r φ t b a.
Arguments fill_point {_ Γ n} x m f.
Arguments kan_fill {_ U El Γ A} K {n} x xn r φ t b a.
Arguments kan_fill_tube {_ U El Γ A} K {n} x xn r φ t b a _ _ _ _.
Arguments kan_fill_cap {_ U El Γ A} K {n} x xn r φ t b a _ _ _ _.
Arguments kan_fill_congr {_ U El Γ A} K {n} x xn xn' r φ {t t'} pt {b b'} pb a a'.
Arguments kan_fill_uniform {_ U El Γ A} K {j n} h x xn r φ t b a m f u u'.
