(** Maximal normal subgroups of any group, and its subgroups as a
    Jordan–Hölder lattice. In the complete lattice [Subgroups] of the
    subgroups of a group ([SubgroupCompleteLattice]), under Univalence,
    [s] is normal in [t] when it lies in [t] and every element of [t]
    is in the normaliser of [s] ([Normaliser]), and maximal normal when
    besides [s <> t] the only subgroups normal in [t] above [s] are [s]
    and [t]. An element normalising two subgroups normalises their join
    ([normaliser_join]), so the normaliser of a subgroup contains the
    join of any two subgroups it contains. The three axioms of a
    Jordan–Hölder lattice hold for maximal normality, by the proof
    [MaximalNormal] gives for a finite group, with [join_products]
    ([NormaliserSecondIso]) for the products of [w] and [y]: two
    distinct maximal normal subgroups of [z] join to [z]; and for [x]
    and [y] maximal normal in [x ⊔ y], [x ⊓ y] is maximal normal in
    [x]. No finiteness or decidability is assumed.

    [MaximalNormal] is the case of a finite group, with subgroups as
    maps to [Bool]; this file is its form for any group, not a second
    definition of the same structure: [SubgroupBool] and [Subgroups]
    are different types, and [SubgroupNormalising]'s [sb_product] and
    [join_in_product] are the [Bool] forms of [join_products].

    Original; the axioms are Mathlib's [JordanHolderLattice]
    (Order/JordanHolder.lean, at commit [56a00585]), whose TODO notes
    that Mathlib gives no instance for subgroups; nothing is copied.

    Contents:
    1. Normalisers and joins
    2. Maximal normal subgroups
    3. The Jordan–Hölder lattice

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Lattice LatticeOrder Monoid
  AlgebraStructures.
From Quince.Algebra Require Import Subgroup NormalSubgroup SubgroupGenerated NormalClosure Normaliser
  SubgroupCompleteLattice NormaliserSecondIso JordanHolderLattice.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.

Section MaximalNormalSubgroups.
  Context `{Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv}.

  Local Notation SG := (Subgroups (op := op) (e := e) (inv := inv)).
  Local Notation conj := (conj_by (op := op) (inv := inv)).
  Local Notation nrm s := (normaliser (op := op) (inv := inv) (pr1 s)).

  #[local] Instance issubgroup_pr1 (s : SG) : IsSubgroup op e inv s.1 := s.2.

  (** * 1. Normalisers and joins *)

  (** Conjugation by an element normalising [s] and [t] keeps [s ⊔ t]. *)
  Lemma conj_join_in (g : A) (s t : SG) (hs : nrm s g) (ht : nrm t g) (x : A)
    (hx : (s ⊔ t).1 x)
    : (s ⊔ t).1 (conj g x).
  Proof.
    pose (j := s ⊔ t). change (j.1 x) in hx. change (j.1 (conj g x)).
    assert (IsSubgroup op e inv (fun y => j.1 (conj g y))).
    { snapply Build_IsSubgroup; [exact _ | | |].
      - refine (transport j.1 _ (subgroup_unit j.1)). unfold conj_by. group_paths op e inv.
      - intros a b ha hb. refine (transport j.1 _ (subgroup_op j.1 _ _ ha hb)).
        unfold conj_by. group_paths op e inv.
      - intros a ha. refine (transport j.1 _ (subgroup_inv j.1 _ ha)).
        unfold conj_by. group_paths op e inv. }
    revert x hx. apply (generated_rec _ (fun y => j.1 (conj g y))). intros y [hy | hy].
    - exact (generated_in _ _ (inl (snd (hs y) hy))).
    - exact (generated_in _ _ (inr (snd (ht y) hy))).
  Qed.

  (** An element normalising [s] and [t] normalises [s ⊔ t]. *)
  Lemma normaliser_join (g : A) (s t : SG) (hs : nrm s g) (ht : nrm t g) : nrm (s ⊔ t) g.
  Proof.
    intro x. split.
    - intro c.
      pose proof (conj_join_in (inv g) s t (subgroup_inv _ g hs) (subgroup_inv _ g ht) _ c) as d.
      refine (transport (s ⊔ t).1 _ d). unfold conj_by. group_paths op e inv.
    - exact (conj_join_in g s t hs ht x).
  Qed.

  (** A subgroup inside the normaliser of [w] on [s] and on [t] is
      inside it on [s ⊔ t]. *)
  Lemma normaliser_of_join (w s t : SG) (hs : forall g, s.1 g -> nrm w g)
    (ht : forall g, t.1 g -> nrm w g) (g : A) (hg : (s ⊔ t).1 g)
    : nrm w g.
  Proof.
    revert g hg. apply (generated_rec _ (nrm w)). intros y [hy | hy].
    - exact (hs y hy).
    - exact (ht y hy).
  Qed.

  (** * 2. Maximal normal subgroups *)

  (** [s] is normal in [t]: inside it and normalised by it. *)
  Definition IsNormalInAny (s t : SG) : Type
    := (forall x, s.1 x -> t.1 x) * (forall g, t.1 g -> nrm s g).

  Example isnormalin_refl_any (s : SG) : IsNormalInAny s s
    := (fun _ h => h, fun g hg => subgroup_normaliser _ g hg).

  Global Instance ishprop_isnormalin_any (s t : SG) : IsHProp (IsNormalInAny s t).
  Proof. unfold IsNormalInAny. exact _. Qed.

  (** [s] is normal in [t], not [t], and maximal among such. *)
  Definition IsMaximalNormalAny (s t : SG) : Type
    := IsNormalInAny s t * (s <> t) * (forall u, IsNormalInAny u t -> s ≤ u -> (u = s) + (u = t)).

  Example ismaximalnormal_at_any (s t : SG)
    : IsMaximalNormalAny s t
      = (IsNormalInAny s t * (s <> t)
         * (forall u, IsNormalInAny u t -> s ≤ u -> (u = s) + (u = t)))
    := idpath.

  Lemma join_le_any (s t u : SG) (hs : s ≤ u) (ht : t ≤ u) : s ⊔ t ≤ u.
  Proof.
    intros x. apply (generated_rec _ u.1). intros y [hy | hy].
    - exact (hs y hy).
    - exact (ht y hy).
  Qed.

  Lemma join_le_l_any (s t : SG) : s ≤ s ⊔ t.
  Proof. intros x hx. exact (generated_in _ x (inl hx)). Qed.

  Lemma join_le_r_any (s t : SG) : t ≤ s ⊔ t.
  Proof. intros x hx. exact (generated_in _ x (inr hx)). Qed.

  (** Two distinct maximal normal subgroups of [z] join to [z]. *)
  Lemma maximalnormal_join_any (x y z : SG) (hx : IsMaximalNormalAny x z) (hy : IsMaximalNormalAny y z)
    (n : x <> y)
    : x ⊔ y = z.
  Proof.
    destruct hx as [[[sx cx] nx] mx], hy as [[[sy cy] ny] my].
    assert (j : IsNormalInAny (x ⊔ y) z).
    { split.
      - exact (join_le_any x y z sx sy).
      - intros g hg. exact (normaliser_join g x y (cx g hg) (cy g hg)). }
    destruct (mx _ j (join_le_l_any x y)) as [p | p]; [| exact p].
    destruct (my x (sx, cx) (transport (fun u => y ≤ u) p (join_le_r_any x y))) as [q | q].
    - elim (n q).
    - elim (nx q).
  Qed.

  Section Meet.
    Context (x y : SG) (hx : IsMaximalNormalAny x (x ⊔ y)) (hy : IsMaximalNormalAny y (x ⊔ y)).

    Let cx : forall g, (x ⊔ y).1 g -> nrm x g := snd (fst (fst hx)).
    Let cy : forall g, (x ⊔ y).1 g -> nrm y g := snd (fst (fst hy)).

    Lemma normalin_meet_any : IsNormalInAny (x ⊓ y) x.
    Proof.
      split.
      - intros k hk. exact (fst hk).
      - intros g hg k. split.
        + intros [h1 h2]. split.
          * exact (fst (subgroup_normaliser _ g hg k) h1).
          * exact (fst (cy g (join_le_l_any x y g hg) k) h2).
        + intros [h1 h2]. split.
          * exact (snd (subgroup_normaliser _ g hg k) h1).
          * exact (snd (cy g (join_le_l_any x y g hg) k) h2).
    Qed.

    Lemma meet_ne_any : x ⊓ y <> x.
    Proof.
      intro p.
      assert (sxy : x ≤ y).
      { intros k hk. exact (snd (transport (fun u : SG => u.1 k) p^ hk)). }
      apply (snd (fst hy)). apply path_subgroups. intro k. split.
      - exact (join_le_r_any x y k).
      - exact (join_le_any x y y sxy (fun _ h => h) k).
    Qed.

    Context (w : SG) (hw : IsNormalInAny w x) (hsub : x ⊓ y ≤ w).

    (** An element [g] of [y] normalises [w]: for [k] in [w],
        [k⁻¹ (g k g⁻¹)] lies in [x] and in [y], so in [w]. *)
    Lemma conj_right_in (g : A) (hg : y.1 g) (k : A) (hk : w.1 k) : w.1 (conj g k).
    Proof.
      pose proof (fst hw k hk) as kx.
      assert (c : w.1 (op (inv k) (conj g k))).
      { apply hsub. split.
        - exact (subgroup_op _ _ _ (subgroup_inv _ _ kx)
                   (snd (cx g (join_le_r_any x y g hg) k) kx)).
        - refine (transport y.1 _
                    (subgroup_op _ _ _
                       (snd (cy (inv k) (join_le_l_any x y _ (subgroup_inv _ _ kx)) g) hg)
                       (subgroup_inv _ _ hg))).
          unfold conj_by. group_paths op e inv. }
      refine (transport w.1 _ (subgroup_op _ _ _ hk c)). group_paths op e inv.
    Qed.

    Lemma normaliser_of_right (g : A) (hg : y.1 g) : nrm w g.
    Proof.
      intro k. split.
      - intro c. pose proof (conj_right_in (inv g) (subgroup_inv _ _ hg) _ c) as d.
        refine (transport w.1 _ d). unfold conj_by. group_paths op e inv.
      - exact (conj_right_in g hg k).
    Qed.

    (** [w ⊔ y] is normal in [x ⊔ y], so it is [y] or [x ⊔ y]. *)
    Lemma maximal_meet_step_any : (w = x ⊓ y) + (w = x).
    Proof.
      pose (cw := normaliser_of_join w x y (snd hw) normaliser_of_right).
      assert (j : IsNormalInAny (w ⊔ y) (x ⊔ y)).
      { split.
        - exact (join_le_any w y _ (fun k hk => join_le_l_any x y k (fst hw k hk)) (join_le_r_any x y)).
        - intros g hg. exact (normaliser_join g w y (cw g hg) (cy g hg)). }
      destruct (snd hy _ j (join_le_r_any w y)) as [p | p].
      - left. apply path_subgroups. intro k. split; [| exact (hsub k)].
        intro hk. exact (fst hw k hk, transport (fun u : SG => u.1 k) p (join_le_l_any w y k hk)).
      - right. apply path_subgroups. intro a. split; [exact (fst hw a) |].
        intro ha.
        pose proof (fst (join_products w y
                          (fun k hk => cy k (join_le_l_any x y k (fst hw k hk))) a)
                      (transport (fun u : SG => u.1 a) p^ (join_le_l_any x y a ha))) as q.
        revert q; apply Trunc_rec; intros [k [h [[hk hh] q]]].
        assert (hx' : w.1 (op (inv k) a)).
        { apply hsub. split.
          - exact (subgroup_op _ _ _ (subgroup_inv _ _ (fst hw k hk)) ha).
          - refine (transport y.1 _ hh). rewrite q. group_paths op e inv. }
        refine (transport w.1 _ (subgroup_op _ _ _ hk hx')). group_paths op e inv.
    Qed.

  End Meet.

  Lemma maximalnormal_meet_any (x y : SG) (hx : IsMaximalNormalAny x (x ⊔ y))
    (hy : IsMaximalNormalAny y (x ⊔ y))
    : IsMaximalNormalAny (x ⊓ y) x.
  Proof.
    refine (normalin_meet_any x y hy, meet_ne_any x y hy, _).
    intros w hw hsub. exact (maximal_meet_step_any x y hx hy w hw hsub).
  Qed.

  (** * 3. The Jordan–Hölder lattice *)

  Global Instance isjordanholder_subgroups : IsJordanHolder SG IsMaximalNormalAny.
  Proof.
    snapply Build_IsJordanHolder.
    - exact _.
    - intros s t h. exact (fst (subgroups_le_iff_meet s t) (fst (fst (fst h)))).
    - intros s t h. exact (snd (fst h)).
    - exact maximalnormal_join_any.
    - exact maximalnormal_meet_any.
  Defined. (* data: an instance whose fields are computed with *)

End MaximalNormalSubgroups.
