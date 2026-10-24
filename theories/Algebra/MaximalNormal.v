(** Maximal normal subgroups of a finite group, and the subgroups as a
    Jordan–Hölder lattice. In the lattice [SubgroupLattice] of the
    subgroups of a finite group, [s] is normal in [t] when it lies in
    [t] and every element of [t] normalises it ([SubgroupNormalising]),
    and maximal normal when besides [s <> t] the only subgroups normal
    in [t] above [s] are [s] and [t]. The three axioms of a
    Jordan–Hölder lattice hold for maximal normality: it implies
    inclusion and inequality; two distinct maximal normal subgroups of
    [z] join to [z]; and for [x] and [y] maximal normal in [x ⊔ y],
    [x ⊓ y] is maximal normal in [x], since a [w] normal in [x] above
    [x ⊓ y] is normalised by [x ⊔ y], so [w ⊔ y] is [y] or [x ⊔ y], and
    [w] is [x ⊓ y] or, [w ⊔ y] being the products of [w] and [y], [x].

    Original; the axioms are Mathlib's [JordanHolderLattice]
    (Order.JordanHolder), and the instance for groups follows the
    textbook proof that composition factors are well defined; nothing
    is copied.

    Contents:
    1. Maximal normal subgroups
    2. The Jordan–Hölder lattice

    Layer: Algebra.
    Dependencies: Subgroup, NormalSubgroup, NormalClosure, SylowSet,
    SubgroupLattice, SubgroupNormalising, JordanHolderLattice;
    Combinatorics FiniteTypes; Hierarchy Operations, Notations, Orders,
    Lattice, LatticeOrder, Monoid, AlgebraStructures; HoTT Basics, Types,
    Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Lattice LatticeOrder Monoid
  AlgebraStructures.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Algebra Require Import Subgroup NormalSubgroup SylowSet SubgroupLattice
  NormalClosure SubgroupNormalising JordanHolderLattice.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.
Section MaximalNormal.
  Context `{Funext} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} `{!Finite A}.

  Local Notation SB := (@SubgroupBool A op e inv).
  Local Notation conj := (conj_by (op := op) (inv := inv)).

  (** * 1. Maximal normal subgroups *)

  Definition IsNormalIn (s t : SB) : Type
    := sb_sub s t * (forall g, bool_pred t.1 g -> Normalises g s).

  Example isnormalin_at (s t : SB)
    : IsNormalIn s t = (sb_sub s t * (forall g, bool_pred t.1 g -> Normalises g s))
    := idpath.

  (** [s] is normal in [t], not [t], and maximal among such. *)
  Definition IsMaximalNormal (s t : SB) : Type
    := IsNormalIn s t * (s <> t) * (forall u, IsNormalIn u t -> sb_sub s u -> (u = s) + (u = t)).

  Example ismaximalnormal_at (s t : SB)
    : IsMaximalNormal s t
      = (IsNormalIn s t * (s <> t)
         * (forall u, IsNormalIn u t -> sb_sub s u -> (u = s) + (u = t)))
    := idpath.

  (** Two distinct maximal normal subgroups of [z] join to [z]. *)
  Lemma maximalnormal_join (x y z : SB) (hx : IsMaximalNormal x z) (hy : IsMaximalNormal y z)
    (n : x <> y)
    : x ⊔ y = z.
  Proof.
    destruct hx as [[[sx cx] nx] mx], hy as [[[sy cy] ny] my].
    assert (j : IsNormalIn (x ⊔ y) z).
    { split.
      - exact (sb_join_least x y z sx sy).
      - intros g hg. exact (normalises_join g x y (cx g hg) (cy g hg)). }
    destruct (mx _ j (sb_sub_join_l x y)) as [p | p]; [| exact p].
    destruct (my x (sx, cx) (transport (sb_sub y) p (sb_sub_join_r x y))) as [q | q].
    - elim (n q).
    - elim (nx q).
  Qed.

  Section Meet.
    Context (x y : SB) (hx : IsMaximalNormal x (x ⊔ y)) (hy : IsMaximalNormal y (x ⊔ y)).

    Let cx : forall g, bool_pred (x ⊔ y).1 g -> Normalises g x := snd (fst (fst hx)).
    Let cy : forall g, bool_pred (x ⊔ y).1 g -> Normalises g y := snd (fst (fst hy)).

    Lemma normalin_meet : IsNormalIn (x ⊓ y) x.
    Proof.
      split.
      - intros k hk. exact (fst (fst (bool_pred_meet x y k) hk)).
      - intros g hg k hk. apply (bool_pred_meet x y k) in hk. apply bool_pred_meet. split.
        + unfold conj_by. exact (subgroup_op _ _ _ hg (subgroup_op _ _ _ (fst hk) (subgroup_inv _ _ hg))).
        + exact (cy g (sb_sub_join_l x y g hg) k (snd hk)).
    Qed.

    Lemma meet_ne : x ⊓ y <> x.
    Proof.
      intro p.
      assert (sxy : sb_sub x y).
      { intros k hk. exact (snd (fst (bool_pred_meet x y k) (transport (fun u => bool_pred u.1 k) p^ hk))). }
      apply (snd (fst hy)). apply path_subgroupbool.
      - exact (sb_sub_join_r x y).
      - exact (sb_join_least x y y sxy (fun _ h => h)).
    Qed.

    Context (w : SB) (hw : IsNormalIn w x) (hsub : sb_sub (x ⊓ y) w).

    (** An element [g] of [y] normalises [w]: for [k] in [w],
        [k⁻¹ (g k g⁻¹)] lies in [x] and in [y], so in [w]. *)
    Lemma normalises_of_right (g : A) (hg : bool_pred y.1 g) : Normalises g w.
    Proof.
      intros k hk.
      pose proof (fst hw k hk) as kx.
      assert (c : bool_pred w.1 (op (inv k) (conj g k))).
      { apply hsub, bool_pred_meet. split.
        - exact (subgroup_op _ _ _ (subgroup_inv _ _ kx) (cx g (sb_sub_join_r x y g hg) k kx)).
        - refine (transport (bool_pred y.1) _
                    (subgroup_op _ _ _ (cy (inv k) (sb_sub_join_l x y _ (subgroup_inv _ _ kx)) g hg)
                       (subgroup_inv _ _ hg))).
          group_paths op e inv. }
      refine (transport (bool_pred w.1) _ (subgroup_op _ _ _ hk c)). group_paths op e inv.
    Qed.

    Lemma normalises_of_join (g : A) (hg : bool_pred (x ⊔ y).1 g) : Normalises g w.
    Proof.
      refine (fst (fst (bool_of_iff (normaliser_pred w) g)
                     (sb_join_least x y (sb_normaliser w) _ _ g hg))).
      - intros a ha. apply bool_of_iff. exact (snd hw a ha, snd hw _ (subgroup_inv _ _ ha)).
      - intros a ha. apply bool_of_iff.
        exact (normalises_of_right a ha, normalises_of_right _ (subgroup_inv _ _ ha)).
    Qed.

    (** [w ⊔ y] is normal in [x ⊔ y], so it is [y] or [x ⊔ y]. *)
    Lemma maximal_meet_step : (w = x ⊓ y) + (w = x).
    Proof.
      assert (j : IsNormalIn (w ⊔ y) (x ⊔ y)).
      { split.
        - exact (sb_join_least w y _ (fun k hk => sb_sub_join_l x y k (fst hw k hk))
                   (sb_sub_join_r x y)).
        - intros g hg. exact (normalises_join g w y (normalises_of_join g hg) (cy g hg)). }
      destruct (snd hy _ j (sb_sub_join_r w y)) as [p | p].
      - left. apply path_subgroupbool; [| exact hsub].
        intros k hk. apply bool_pred_meet.
        exact (fst hw k hk, transport (sb_sub w) p (sb_sub_join_l w y) k hk).
      - right. apply path_subgroupbool; [exact (fst hw) |].
        intros a ha.
        pose proof (join_in_product w y (fun k hk => cy k (sb_sub_join_l x y k (fst hw k hk))) a
                      (transport (fun u => bool_pred u.1 a) p^ (sb_sub_join_l x y a ha))) as q.
        strip_truncations. destruct q as [k [hk hh]].
        assert (hx' : bool_pred w.1 (op (inv k) a)).
        { apply hsub, bool_pred_meet.
          exact (subgroup_op _ _ _ (subgroup_inv _ _ (fst hw k hk)) ha, hh). }
        refine (transport (bool_pred w.1) _ (subgroup_op _ _ _ hk hx')). group_paths op e inv.
    Qed.

  End Meet.

  Lemma maximalnormal_meet (x y : SB) (hx : IsMaximalNormal x (x ⊔ y))
    (hy : IsMaximalNormal y (x ⊔ y))
    : IsMaximalNormal (x ⊓ y) x.
  Proof.
    refine (normalin_meet x y hy, meet_ne x y hy, _).
    intros w hw hsub. exact (maximal_meet_step x y hx hy w hw hsub).
  Qed.

  (** * 2. The Jordan–Hölder lattice *)

  Global Instance isjordanholder_subgroupbool : IsJordanHolder SB IsMaximalNormal.
  Proof.
    snapply Build_IsJordanHolder.
    - exact _.
    - intros s t h. exact (fst (sb_sub_iff_le s t) (fst (fst (fst h)))).
    - intros s t h. exact (snd (fst h)).
    - exact maximalnormal_join.
    - exact maximalnormal_meet.
  Defined. (* data: an instance whose fields are computed with *)

End MaximalNormal.
