(** Normalising elements and products of subgroups of a finite group.
    In the lattice [SubgroupLattice] of the subgroups of a finite group,
    [g] normalises [s] when [g s g⁻¹] lies in [s]. An element
    normalising two subgroups normalises their join, since the
    conjugate of the join contains both; the [g] with [g] and [g⁻¹]
    normalising [w] form a subgroup, its normaliser; and the join of [w]
    with a subgroup [y] that every element of [w] normalises is the set
    of products [k h], [k] in [w] and [h] in [y], which is a subgroup
    above both. The normaliser and the conjugate are those of
    [Normaliser] and [ConjugateSubgroup], read through [bool_pred]
    ([normaliser_pred_iff], [sb_conj_iff]).

    Original; the statements are Mathlib's [Subgroup.normalizer]
    (Algebra.Group.Subgroup.Defs) and [Subgroup.mul_normal]
    (Algebra.Group.Subgroup.Pointwise), here over the subgroups of a
    finite group and with [y] normalised only by [w]; nothing is
    copied.

    Contents:
    1. Normalising elements
    2. Products

    Layer: Algebra.
    Dependencies: Subgroup, NormalSubgroup, SylowSet, SubgroupLattice,
    NormalClosure, Normaliser, ConjugateSubgroup; Combinatorics
    FiniteTypes, FiniteSumTypes; Hierarchy Operations, Notations, Orders, Lattice,
    LatticeOrder, Monoid, AlgebraStructures; HoTT Basics, Types,
    Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Lattice LatticeOrder Monoid
  AlgebraStructures.
From Quince.Combinatorics Require Import FiniteTypes FiniteSumTypes.
From Quince.Algebra Require Import Subgroup NormalSubgroup SylowSet SubgroupLattice NormalClosure
  Normaliser ConjugateSubgroup.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.
Section Normalising.
  Context `{Funext} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} `{!Finite A}.

  Local Notation SB := (@SubgroupBool A op e inv).
  Local Notation conj := (conj_by (op := op) (inv := inv)).

  (** * 1. Normalising elements *)

  (** [g s g⁻¹] lies in [s]. *)
  Definition Normalises (g : A) (s : SB) : Type
    := forall k, bool_pred s.1 k -> bool_pred s.1 (conj g k).

  Example normalises_at (g : A) (s : SB)
    : Normalises g s = forall k, s.1 k = true -> s.1 (conj g k) = true := idpath.

  Lemma normalises_path (g g' : A) (p : g = g') (s : SB) (h : Normalises g s)
    : Normalises g' s.
  Proof. destruct p. exact h. Qed.

  Lemma normalises_op (g h : A) (s : SB) (hg : Normalises g s) (hh : Normalises h s)
    : Normalises (op g h) s.
  Proof.
    intros k hk. refine (transport (bool_pred s.1) _ (hg _ (hh k hk))). unfold conj_by; group_paths op e inv.
  Qed.

  (** The conjugate [g⁻¹ s g], the [k] with [g k g⁻¹] in [s]. *)
  Definition sb_conj (g : A) (s : SB) : SB.
  Proof.
    refine (fun k => s.1 (conj g k); _).
    snapply Build_IsSubgroup; [exact _ | | |]; unfold bool_pred.
    - refine (transport (fun a => s.1 a = true) _ (subgroup_unit (bool_pred s.1))).
      unfold conj_by; group_paths op e inv.
    - intros x y hx hy.
      refine (transport (fun a => s.1 a = true) _ (subgroup_op (bool_pred s.1) _ _ hx hy)).
      unfold conj_by; group_paths op e inv.
    - intros x hx.
      refine (transport (fun a => s.1 a = true) _ (subgroup_inv (bool_pred s.1) _ hx)).
      unfold conj_by; group_paths op e inv.
  Defined. (* data: the subgroup *)

  Example sb_conj_at (g : A) (s : SB) (k : A) : (sb_conj g s).1 k = s.1 (conj g k) := idpath.

  (** An element normalising [s] and [t] normalises [s ⊔ t]: the
      conjugate of [s ⊔ t] contains both. *)
  Lemma normalises_join (g : A) (s t : SB) (hs : Normalises g s) (ht : Normalises g t)
    : Normalises g (s ⊔ t).
  Proof.
    intros k hk.
    refine (sb_join_least s t (sb_conj g (s ⊔ t)) _ _ k hk).
    - intros a ha. exact (sb_sub_join_l s t _ (hs a ha)).
    - intros a ha. exact (sb_sub_join_r s t _ (ht a ha)).
  Qed.

  (** The elements [g] with [g] and [g⁻¹] normalising [w]. *)
  Definition normaliser_pred (w : SB) (g : A) : Type
    := Normalises g w * Normalises (inv g) w.

  Global Instance decidable_normaliser_pred (w : SB) (g : A)
    : Decidable (normaliser_pred w g).
  Proof. unfold normaliser_pred, Normalises, bool_pred. exact _. Defined. (* computes: the decision *)

  Definition sb_normaliser (w : SB) : SB.
  Proof.
    refine (bool_of (normaliser_pred w); _).
    snapply Build_IsSubgroup; [exact _ | | |].
    - apply bool_of_iff. split.
      + intros k hk. refine (transport (bool_pred w.1) _ hk). unfold conj_by; group_paths op e inv.
      + intros k hk. refine (transport (bool_pred w.1) _ hk). unfold conj_by; group_paths op e inv.
    - intros g h hg hh. apply bool_of_iff in hg, hh. apply bool_of_iff. split.
      + exact (normalises_op g h w (fst hg) (fst hh)).
      + refine (normalises_path _ _ _ w (normalises_op _ _ w (snd hh) (snd hg))).
        unfold conj_by; group_paths op e inv.
    - intros g hg. apply bool_of_iff in hg. apply bool_of_iff. split.
      + exact (snd hg).
      + refine (normalises_path g _ _ w (fst hg)). unfold conj_by; group_paths op e inv.
  Defined. (* data: the subgroup *)

  Example sb_normaliser_at (w : SB) : (sb_normaliser w).1 = bool_of (normaliser_pred w)
    := idpath.

  (** [normaliser_pred] is [Normaliser]'s [normaliser] of [bool_pred w.1]:
      the inclusion for [g⁻¹] gives the converse inclusion for [g]. *)
  Lemma normaliser_pred_iff (w : SB) (g : A)
    : normaliser_pred w g <-> normaliser (op := op) (inv := inv) (bool_pred w.1) g.
  Proof.
    split.
    - intros [n m] x. split.
      + intro c. refine (transport (bool_pred w.1) _ (m _ c)). exact (conj_inv_l g x).
      + exact (n x).
    - intro n. split.
      + intros k hk. exact (snd (n k) hk).
      + intros k hk. apply (fst (n (conj (inv g) k))).
        exact (transport (bool_pred w.1) (conj_inv_r g k)^ hk).
  Qed.

  (** [sb_conj g s] is [ConjugateSubgroup]'s [conj_subgroup] of
      [bool_pred s.1] at [g⁻¹]. *)
  Lemma sb_conj_iff (g : A) (s : SB) (k : A)
    : bool_pred (sb_conj g s).1 k <-> conj_subgroup (op := op) (inv := inv) (inv g) (bool_pred s.1) k.
  Proof.
    assert (p : conj g k = op (inv (inv g)) (op k (inv g))) by (unfold conj_by; group_paths op e inv).
    exact (transport (bool_pred s.1) p, transport (bool_pred s.1) p^).
  Qed.

  (** * 2. Products *)

  (** [a] is [k h] for some [k] in [w] and [h] in [y]. *)
  Definition in_product (w y : SB) (a : A) : Type
    := merely {k : A & bool_pred w.1 k * bool_pred y.1 (op (inv k) a)}.

  Global Instance decidable_in_product (w y : SB) (a : A) : Decidable (in_product w y a).
  Proof. unfold in_product, bool_pred. exact (decidable_merely_finite _). Defined. (* computes: the decision *)

  (** The products form a subgroup when [w] normalises [y]. *)
  Definition sb_product (w y : SB) (n : forall k, bool_pred w.1 k -> Normalises k y) : SB.
  Proof.
    refine (bool_of (in_product w y); _).
    snapply Build_IsSubgroup; [exact _ | | |].
    - apply bool_of_iff. refine (tr (e; (subgroup_unit _, _))).
      refine (transport (bool_pred y.1) _ (subgroup_unit (bool_pred y.1))). unfold conj_by; group_paths op e inv.
    - intros a b ha hb. apply bool_of_iff in ha, hb. apply bool_of_iff.
      strip_truncations. destruct ha as [k [hk ha]], hb as [k' [hk' hb]].
      refine (tr (op k k'; (subgroup_op _ _ _ hk hk', _))).
      refine (transport (bool_pred y.1) _
                (subgroup_op _ _ _ (n (inv k') (subgroup_inv _ _ hk') _ ha) hb)).
      unfold conj_by; group_paths op e inv.
    - intros a ha. apply bool_of_iff in ha. apply bool_of_iff.
      strip_truncations. destruct ha as [k [hk ha]].
      refine (tr (inv k; (subgroup_inv _ _ hk, _))).
      refine (transport (bool_pred y.1) _ (n k hk _ (subgroup_inv _ _ ha))).
      unfold conj_by; group_paths op e inv.
  Defined. (* data: the subgroup *)

  Example sb_product_at (w y : SB) (n : forall k, bool_pred w.1 k -> Normalises k y)
    : (sb_product w y n).1 = bool_of (in_product w y) := idpath.

  (** The join of [w] and a subgroup [y] it normalises is their product. *)
  Lemma join_in_product (w y : SB) (n : forall k, bool_pred w.1 k -> Normalises k y) (a : A)
    (ha : bool_pred (w ⊔ y).1 a)
    : in_product w y a.
  Proof.
    apply (bool_of_iff (in_product w y)).
    refine (sb_join_least w y (sb_product w y n) _ _ a ha).
    - intros k hk. apply bool_of_iff. refine (tr (k; (hk, _))).
      refine (transport (bool_pred y.1) _ (subgroup_unit (bool_pred y.1))). unfold conj_by; group_paths op e inv.
    - intros h hh. apply bool_of_iff. refine (tr (e; (subgroup_unit _, _))).
      refine (transport (bool_pred y.1) _ hh). unfold conj_by; group_paths op e inv.
  Qed.

End Normalising.
