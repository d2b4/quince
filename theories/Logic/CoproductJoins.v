(** Joins of subobjects from universal coproducts. A binary coproduct
    [i₁ : a -> q <- b : i₂] is universal ([IsUniversalBinCoproduct])
    when, for every [h : z -> q], two pullback squares of [i₁] and [i₂]
    along [h] make their arrows into [z] a coproduct of [z]. The
    cotuple [[f, g]] ([bc_copair]) is the unique arrow out of a
    coproduct with [i₁ [f, g] = f] and [i₂ [f, g] = g]; an arrow out of
    a coproduct factors through a subobject as soon as its two
    restrictions do ([factors_coproduct]).

    In a regular category with binary coproducts that are universal
    ([UniversalBinCoproducts]), the join [S ∨ T] of two subobjects of
    [c] is the image of the cotuple [[m_S, m_T] : S + T -> c]
    ([cop_join]): an upper bound ([cop_join_l], [cop_join_r]), the least
    one ([cop_join_lub]), and stable under pullback
    ([cop_join_stable]): the pullback of the cotuple along [h] is a
    coproduct of the pullbacks of [S] and [T]'s injections, each of
    which maps into [h^*S] or [h^*T]. So the joins form [SubJoins]
    ([cop_subjoins]), and with a strict initial object the category is
    coherent ([coherent_of_coproducts]). Sets have universal binary
    coproducts ([hset_isbincoproduct_pullbacks],
    [hset_universal_coproducts]): over each [z], exactly one of the two
    pullbacks has a point, the one [h z] lies in; so sets are coherent
    with these joins too ([hset_coherent_coproducts]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Lemma 4.5.2 (p. 266), which Jacobs states without
    proof, and the definition of universal coproducts in section 1.5
    (pp. 58-59). Jacobs's universal coproducts sit in a category with
    finite limits and finite coproducts [(0, +)]; here only binary
    coproducts are asked for, and universality is stated for each
    chosen coproduct. Jacobs notes that universal coproducts make the
    initial object strict (his Exercise 1.5.6); that is not proved
    here, and [coherent_of_coproducts] takes a strict initial object as
    a hypothesis, as Definition 4.5.1 does.

    Contents:
    1. Cotuples
    2. Universal coproducts
    3. Joins as images of cotuples
    4. Coherence
    5. Sets

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Notations.
From Quince.Categories Require Import Category Iso Equalizer BinProduct Terminal.
From Quince.Categories Require Import MonicEpi LimitMonic.
From Quince.Logic Require Import Subobject SubobjectImage SubobjectPullback
  SubobjectStable RegularCategory CoherentCategory HSetCoherent.

Local Open Scope hierarchy_scope.

(** * 1. Cotuples *)

Section Cotuple.

  Context {C : PreCategory} {a b q : C} {i1 : hom a q} {i2 : hom b q}
    (cq : IsBinCoproduct i1 i2).

  (** [[f, g]]: the unique arrow out of the coproduct. *)
  Definition bc_copair {c : C} (f : hom a c) (g : hom b c) : hom q c
    := (@center _ (cq c f g)).1.

  Definition bc_copair_in1 {c : C} (f : hom a c) (g : hom b c)
    : cat_comp i1 (bc_copair f g) = f
    := fst (@center _ (cq c f g)).2.

  Definition bc_copair_in2 {c : C} (f : hom a c) (g : hom b c)
    : cat_comp i2 (bc_copair f g) = g
    := snd (@center _ (cq c f g)).2.

  (** Two arrows out of the coproduct that agree on both injections are
      equal. *)
  Lemma bc_hom_unique {c : C} (u v : hom q c)
    (p1 : cat_comp i1 u = cat_comp i1 v) (p2 : cat_comp i2 u = cat_comp i2 v) : u = v.
  Proof.
    exact (ap pr1 (@path_contr _ (cq c (cat_comp i1 v) (cat_comp i2 v))
                     (u; (p1, p2)) (v; (idpath, idpath)))).
  Qed.

  (** An arrow out of the coproduct factors through [S] when both its
      restrictions do. *)
  Definition factors_coproduct {c : C} (u : hom q c) (S : Subobject c)
    (f1 : FactorsThrough (cat_comp i1 u) S) (f2 : FactorsThrough (cat_comp i2 u) S)
    : FactorsThrough u S.
  Proof.
    exists (bc_copair f1.1 f2.1).
    apply bc_hom_unique.
    - exact (assoc _ _ _ @ ap (fun w => cat_comp w (sub_mor S)) (bc_copair_in1 _ _) @ f1.2).
    - exact (assoc _ _ _ @ ap (fun w => cat_comp w (sub_mor S)) (bc_copair_in2 _ _) @ f2.2).
  Defined. (* data: the factorisation is computed with *)

End Cotuple.

Example bc_copair_unfold {C : PreCategory} {a b q : C} {i1 : hom a q} {i2 : hom b q}
  (cq : IsBinCoproduct i1 i2) {c : C} (f : hom a c) (g : hom b c)
  : bc_copair cq f g = (@center _ (cq c f g)).1 := idpath.

Example factors_coproduct_mor {C : PreCategory} {a b q : C} {i1 : hom a q} {i2 : hom b q}
  (cq : IsBinCoproduct i1 i2) {c : C} (u : hom q c) (S : Subobject c)
  (f1 : FactorsThrough (cat_comp i1 u) S) (f2 : FactorsThrough (cat_comp i2 u) S)
  : (factors_coproduct cq u S f1 f2).1 = bc_copair cq f1.1 f2.1 := idpath.

(** In sets the cotuple is case analysis. *)
Example bc_copair_hset `{Funext} (A B : HSet) {c : HSet} (f : A -> c) (g : B -> c) (x : A)
  : (bc_copair (C := hset_precategory) (isbincoproduct_hset A B) f g : A + B -> c) (inl x) = f x
  := ap10 (bc_copair_in1 (C := hset_precategory) (isbincoproduct_hset A B) f g) x.

(** * 2. Universal coproducts *)

(** Jacobs, pp. 58-59: whenever the two squares
    [x' -> z <- y'] over [a -> q <- b] are pullbacks along [h], the top
    row is a coproduct. *)
Definition IsUniversalBinCoproduct {C : PreCategory} {a b q : C} (i1 : hom a q) (i2 : hom b q)
  : Type
  := forall (z x' y' : C) (h : hom z q) (j1 : hom x' z) (k1 : hom x' a)
       (j2 : hom y' z) (k2 : hom y' b),
       IsPullback h i1 j1 k1 -> IsPullback h i2 j2 k2 -> IsBinCoproduct j1 j2.

(** A chosen binary coproduct of every pair, each universal. *)
Record UniversalBinCoproducts (C : PreCategory) := {
  uc_coproduct : forall a b : C, BinCoproduct a b ;
  uc_universal : forall a b : C,
    IsUniversalBinCoproduct (bc_in1 a b (uc_coproduct a b)) (bc_in2 a b (uc_coproduct a b)) }.

Arguments Build_UniversalBinCoproducts {C} uc_coproduct uc_universal.
Arguments uc_coproduct {C} _ _ _.
Arguments uc_universal {C} _ _ _ _ _ _ _ _ _ _ _ _ _ _.

Example uc_universal_unfold {C : PreCategory} (U : UniversalBinCoproducts C) (a b : C)
  : IsUniversalBinCoproduct (bc_in1 a b (uc_coproduct U a b)) (bc_in2 a b (uc_coproduct U a b))
  := uc_universal U a b.

(** * 3. Joins as images of cotuples *)

Section Joins.

  Context {C : PreCategory} (PB : Pullbacks C) (IM : Images C) (U : UniversalBinCoproducts C).

  Local Notation sum a b := (uc_coproduct U a b).
  Local Notation cin1 a b := (bc_in1 a b (uc_coproduct U a b)).
  Local Notation cin2 a b := (bc_in2 a b (uc_coproduct U a b)).
  Local Notation cis a b := (bc_is a b (uc_coproduct U a b)).

  (** [[m_S, m_T] : S + T -> c]. *)
  Definition sub_cotuple {c : C} (S T : Subobject c)
    : hom (bc_ob _ _ (sum (sub_dom S) (sub_dom T))) c
    := bc_copair (cis (sub_dom S) (sub_dom T)) (sub_mor S) (sub_mor T).

  (** Jacobs's Lemma 4.5.2: [S ∨ T] the image of the cotuple. *)
  Definition cop_join {c : C} (S T : Subobject c) : Subobject c
    := im_sub (IM _ _ (sub_cotuple S T)).

  Definition cop_join_l {c : C} (S T : Subobject c) : S ≤ cop_join S T
    := transport (fun w => FactorsThrough w (cop_join S T))
         (bc_copair_in1 (cis (sub_dom S) (sub_dom T)) (sub_mor S) (sub_mor T))
         (factors_precomp (cin1 _ _) (im_factor (IM _ _ (sub_cotuple S T)))).

  Definition cop_join_r {c : C} (S T : Subobject c) : T ≤ cop_join S T
    := transport (fun w => FactorsThrough w (cop_join S T))
         (bc_copair_in2 (cis (sub_dom S) (sub_dom T)) (sub_mor S) (sub_mor T))
         (factors_precomp (cin2 _ _) (im_factor (IM _ _ (sub_cotuple S T)))).

  Definition cop_join_lub {c : C} {S T V : Subobject c} (s : S ≤ V) (t : T ≤ V)
    : cop_join S T ≤ V.
  Proof.
    apply (im_least (IM _ _ (sub_cotuple S T))).
    apply (factors_coproduct (cis (sub_dom S) (sub_dom T))).
    - exact (transport (fun w => FactorsThrough w V)
               (bc_copair_in1 (cis (sub_dom S) (sub_dom T)) (sub_mor S) (sub_mor T))^ s).
    - exact (transport (fun w => FactorsThrough w V)
               (bc_copair_in2 (cis (sub_dom S) (sub_dom T)) (sub_mor S) (sub_mor T))^ t).
  Defined. (* data: the factorisation is computed with *)

  Theorem cop_join_stable (st : StableImages PB IM) {c' c : C} (h : hom c' c)
    (S T : Subobject c)
    : sub_pull PB h (cop_join S T) ≤ cop_join (sub_pull PB h S) (sub_pull PB h T).
  Proof.
    refine (sub_le_trans (st _ _ _ h (sub_cotuple S T)) _).
    apply im_least.
    set (P := PB _ _ _ h (sub_cotuple S T)).
    set (Q1 := PB _ _ _ (pb_pr2 P) (cin1 (sub_dom S) (sub_dom T))).
    set (Q2 := PB _ _ _ (pb_pr2 P) (cin2 (sub_dom S) (sub_dom T))).
    pose (cq := uc_universal U (sub_dom S) (sub_dom T) _ _ _ (pb_pr2 P)
                  (pb_pr1 Q1) (pb_pr2 Q1) (pb_pr1 Q2) (pb_pr2 Q2)
                  (pb_ispullback Q1) (pb_ispullback Q2)).
    apply (factors_coproduct cq).
    - refine (factors_le _ (cop_join_l (sub_pull PB h S) (sub_pull PB h T))).
      snrefine (pb_lift (PB _ _ _ h (sub_mor S)) _ (pb_pr2 Q1) _;
                pb_lift_pr1 (PB _ _ _ h (sub_mor S)) _ _ _).
      refine (assoc' _ _ _ @ ap (cat_comp (pb_pr1 Q1)) (pb_square P) @ assoc _ _ _ @ _).
      refine (ap (fun w => cat_comp w (sub_cotuple S T)) (pb_square Q1) @ assoc' _ _ _ @ _).
      exact (ap (cat_comp (pb_pr2 Q1)) (bc_copair_in1 _ _ _)).
    - refine (factors_le _ (cop_join_r (sub_pull PB h S) (sub_pull PB h T))).
      snrefine (pb_lift (PB _ _ _ h (sub_mor T)) _ (pb_pr2 Q2) _;
                pb_lift_pr1 (PB _ _ _ h (sub_mor T)) _ _ _).
      refine (assoc' _ _ _ @ ap (cat_comp (pb_pr1 Q2)) (pb_square P) @ assoc _ _ _ @ _).
      refine (ap (fun w => cat_comp w (sub_cotuple S T)) (pb_square Q2) @ assoc' _ _ _ @ _).
      exact (ap (cat_comp (pb_pr2 Q2)) (bc_copair_in2 _ _ _)).
  Qed.

  Definition cop_subjoins (st : StableImages PB IM) : SubJoins PB
    := {| sub_join := @cop_join ;
          sub_join_l := @cop_join_l ;
          sub_join_r := @cop_join_r ;
          sub_join_lub := @cop_join_lub ;
          sub_join_stable := fun c' c h S T => cop_join_stable st h S T |}.

End Joins.

Example cop_join_unfold {C : PreCategory} (PB : Pullbacks C) (IM : Images C)
  (U : UniversalBinCoproducts C) {c : C} (S T : Subobject c)
  : cop_join IM U S T = im_sub (IM _ _ (sub_cotuple U S T)) := idpath.

Example cop_subjoins_join {C : PreCategory} (PB : Pullbacks C) (IM : Images C)
  (U : UniversalBinCoproducts C) (st : StableImages PB IM) {c : C} (S T : Subobject c)
  : sub_join (cop_subjoins PB IM U st) S T = cop_join IM U S T := idpath.

(** * 4. Coherence *)

(** A regular category with universal binary coproducts and a strict
    initial object is coherent. *)
Definition coherent_of_coproducts {C : PreCategory} (R : IsRegular C)
  (U : UniversalBinCoproducts C) {z : C} (hz : IsInitial z)
  (sz : forall (a : C) (f : hom a z), IsIso f) : IsCoherentCategory C
  := Build_IsCoherentCategory R (cop_subjoins _ _ U (reg_stable R)) z hz sz.

Example coherent_of_coproducts_join {C : PreCategory} (R : IsRegular C)
  (U : UniversalBinCoproducts C) {z : C} (hz : IsInitial z)
  (sz : forall (a : C) (f : hom a z), IsIso f) {c : C} (S T : Subobject c)
  : sub_join (coh_joins (coherent_of_coproducts R U hz sz)) S T
    = cop_join (reg_images R) U S T := idpath.

(** * 5. Sets *)

(** Sets have universal binary coproducts: over each [z : Z], exactly
    one of the two pullbacks has a point, the one [h z] lies in. *)
Section Sets.

  Context `{Funext}.

  (** A point of the cospan gives a point of the pullback. *)
  Local Definition hset_pullback_point {A B D P : HSet} {f : A -> D} {g : B -> D}
    {p1 : P -> A} {p2 : P -> B}
    (pb : IsPullback (C := hset_precategory) f g p1 p2) (a : A) (b : B) (e : f a = g b)
    : {x : P & p1 x = a}.
  Proof.
    pose (L := snd pb unit_hset (fun _ => a) (fun _ => b) (path_forall _ _ (fun _ => e))).
    exact ((@center _ L).1 tt; ap10 (fst (@center _ L).2) tt).
  Defined. (* data: the point is computed with *)

  Context {A B Z X Y : HSet} (h : Z -> A + B) (j1 : X -> Z) (k1 : X -> A)
    (j2 : Y -> Z) (k2 : Y -> B)
    (P1 : IsPullback (C := hset_precategory) (h : hom Z (sum_hset A B)) inl j1 k1)
    (P2 : IsPullback (C := hset_precategory) (h : hom Z (sum_hset A B)) inr j2 k2).

  (** The two fibres over [z], one of them a point. *)
  Local Definition hset_cover (z : Z) : Type
    := {x : X & j1 x = z} + {y : Y & j2 y = z}.

  Local Lemma hset_inj1 (x x' : X) : j1 x = j1 x' -> x = x'.
  Proof.
    apply (fst (ismonic_hset j1)), (ismonic_pullback P1).
    apply (snd (ismonic_hset (inl : A -> sum_hset A B))).
    intros a a' p. exact (path_sum_inl B p).
  Qed.

  Local Lemma hset_inj2 (y y' : Y) : j2 y = j2 y' -> y = y'.
  Proof.
    apply (fst (ismonic_hset j2)), (ismonic_pullback P2).
    apply (snd (ismonic_hset (inr : B -> sum_hset A B))).
    intros b b' p. exact (path_sum_inr A p).
  Qed.

  Local Instance ishprop_hset_cover (z : Z) : IsHProp (hset_cover z).
  Proof.
    apply hprop_allpath.
    intros [[x p]|[y q]] [[x' p']|[y' q']].
    - apply ap. srapply path_sigma_hprop. exact (hset_inj1 x x' (p @ p'^)).
    - apply Empty_rec. refine (inl_ne_inr (k1 x) (k2 y') _).
      exact ((ap10 (fst P1) x)^ @ ap h (p @ q'^) @ ap10 (fst P2) y').
    - apply Empty_rec. refine (inl_ne_inr (k1 x') (k2 y) _).
      exact ((ap10 (fst P1) x')^ @ ap h (p' @ q^) @ ap10 (fst P2) y).
    - apply ap. srapply path_sigma_hprop. exact (hset_inj2 y y' (q @ q'^)).
  Qed.

  Local Definition hset_cover_point (z : Z) : hset_cover z
    := match h z as s return h z = s -> hset_cover z with
       | inl a => fun e => inl (hset_pullback_point P1 z a e)
       | inr b => fun e => inr (hset_pullback_point P2 z b e)
       end idpath.

  Local Definition hset_cover_sel {c : HSet} (f1 : X -> c) (f2 : Y -> c) {z : Z}
    (w : hset_cover z) : c
    := match w with inl s => f1 s.1 | inr s => f2 s.1 end.

  Lemma hset_isbincoproduct_pullbacks
    : IsBinCoproduct (C := hset_precategory) (q := Z) j1 j2.
  Proof.
    intros c f1 f2.
    pose (g := fun z => hset_cover_sel f1 f2 (hset_cover_point z)).
    snapply Build_Contr.
    - exists g. split.
      + apply path_forall. intro x.
        exact (ap (hset_cover_sel f1 f2) (path_ishprop (hset_cover_point (j1 x)) (inl (x; idpath)))).
      + apply path_forall. intro y.
        exact (ap (hset_cover_sel f1 f2) (path_ishprop (hset_cover_point (j2 y)) (inr (y; idpath)))).
    - intros [g' [q1 q2]]. srapply path_sigma_hprop. cbn.
      apply path_forall. intro z. unfold g.
      destruct (hset_cover_point z) as [[x p]|[y p]]; cbn; destruct p.
      + exact (ap10 q1 x)^.
      + exact (ap10 q2 y)^.
  Qed.

End Sets.

(** Jacobs, pp. 58-59: coproducts of sets are universal. *)
Definition hset_universal_coproducts `{Funext} : UniversalBinCoproducts hset_precategory
  := @Build_UniversalBinCoproducts hset_precategory
       (fun A B : HSet => @Build_BinCoproduct hset_precategory A B (sum_hset A B) inl inr
                      (isbincoproduct_hset A B))
       (fun (A B Z X Y : HSet) h j1 k1 j2 k2 P1 P2 => hset_isbincoproduct_pullbacks h j1 k1 j2 k2 P1 P2).

(** Sets coherent once more, now with Lemma 4.5.2's joins. *)
Definition hset_coherent_coproducts `{Funext} : IsCoherentCategory hset_precategory
  := coherent_of_coproducts hset_regular hset_universal_coproducts isinitial_empty hset_strict.

(** The cotuple of two subsets of [B] sends [inl s] to [S]'s point. *)
Example hset_sub_cotuple_inl `{Funext} {B : HSet} (S T : @Subobject hset_precategory B)
  (s : sub_dom S)
  : (sub_cotuple hset_universal_coproducts S T : sub_dom S + sub_dom T -> B) (inl s)
    = sub_mor S s
  := ap10 (bc_copair_in1 (C := hset_precategory) (isbincoproduct_hset _ _) _ _) s.

Example hset_isuniversal_sum `{Funext} (A B : HSet)
  : IsUniversalBinCoproduct (C := hset_precategory) (q := sum_hset A B) inl inr
  := uc_universal hset_universal_coproducts A B.

Example hset_coherent_coproducts_join `{Funext} {B : HSet} (S T : @Subobject hset_precategory B)
  : sub_join (coh_joins hset_coherent_coproducts) S T
    = cop_join hset_images hset_universal_coproducts S T := idpath.
