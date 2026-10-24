(** The lattice of subgroups of a finite group. Over a finite group a
    subgroup is a map [b : A -> Bool] whose predicate [b x = true] is a
    subgroup ([SylowSet]); these form a finite set [SubgroupBool] with
    decidable paths, ordered by inclusion. The meet of two is their
    intersection, [x ↦ b x && c x]; the join is the least subgroup
    containing both, [x] lying in it when every subgroup above both
    contains [x], which is decided over the finite set of subgroups.
    With these, inclusion is a lattice order, and the subgroups a
    lattice whose order [s ⊓ t = s] is inclusion.

    Original; the lattice is Mathlib's [CompleteLattice (Subgroup G)]
    (Algebra.Group.Subgroup.Lattice), whose join is the closure of the
    union, here the meet of the subgroups above both, over a finite
    group; nothing is copied.

    Contents:
    1. Subgroups as maps to [Bool]
    2. The meet
    3. The join
    4. The lattice

    Layer: Algebra.
    Dependencies: Subgroup, SylowSet; Hierarchy Operations, Notations,
    Orders, Lattice, LatticeOrder, LatticeOfOrder, Monoid,
    AlgebraStructures; Combinatorics FiniteTypes; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders Lattice LatticeOrder LatticeOfOrder Monoid
  AlgebraStructures.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Algebra Require Import Subgroup SylowSet.

Local Open Scope hierarchy_scope.

(** * 1. Subgroups as maps to [Bool] *)

Section SubgroupLattice.
  Context `{Funext} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} `{!Finite A}.

  Definition SubgroupBool : Type := {b : A -> Bool & IsSubgroup op e inv (bool_pred b)}.

  Global Instance issubgroup_subgroupbool (s : SubgroupBool)
    : IsSubgroup op e inv (bool_pred s.1)
    := s.2.

  Global Instance finite_subgroupbool : Finite SubgroupBool.
  Proof. unfold SubgroupBool. exact _. Defined. (* data: an instance computed with *)

  Global Instance decidablepaths_subgroupbool : DecidablePaths SubgroupBool := _.

  (** The whole group. *)
  Definition subgroup_top : SubgroupBool.
  Proof.
    refine (fun _ => true; Build_IsSubgroup _ _ _ _ _ _ _ _ _).
    1-3: intros; reflexivity.
  Defined. (* data: the subgroup *)

  Example subgroup_top_at (x : A) : subgroup_top.1 x = true := idpath.

  (** Inclusion of subgroups. *)
  Definition sb_sub (s t : SubgroupBool) : Type
    := forall x : A, bool_pred s.1 x -> bool_pred t.1 x.

  Example sb_sub_top (s : SubgroupBool) : sb_sub s subgroup_top := fun _ _ => idpath.

  Global Instance ishprop_sb_sub (s t : SubgroupBool) : IsHProp (sb_sub s t).
  Proof. unfold sb_sub, bool_pred. exact _. Qed.

  Global Instance decidable_sb_sub (s t : SubgroupBool) : Decidable (sb_sub s t).
  Proof. unfold sb_sub, bool_pred. exact _. Defined. (* computes: the decision *)

  Lemma path_subgroupbool (s t : SubgroupBool) (h : sb_sub s t) (h' : sb_sub t s) : s = t.
  Proof. apply path_sigma_hprop. exact (path_bool_pred _ _ (fun x => (h x, h' x))). Qed.

  (** * 2. The meet *)

  Lemma andb_true_iff (b c : Bool) : andb b c = true <-> (b = true) * (c = true).
  Proof.
    destruct b, c; split; intro h; try exact (idpath, idpath); try reflexivity;
      try exact (Empty_rec (false_ne_true h)).
    - exact (Empty_rec (false_ne_true (snd h))).
    - exact (Empty_rec (false_ne_true (fst h))).
    - exact (Empty_rec (false_ne_true (fst h))).
  Qed.

  Global Instance meet_subgroupbool : Meet SubgroupBool.
  Proof.
    intros s t. refine (fun x => andb (s.1 x) (t.1 x); _).
    snapply Build_IsSubgroup; [exact _ | | |]; unfold bool_pred.
    - apply andb_true_iff. exact (subgroup_unit (bool_pred s.1), subgroup_unit (bool_pred t.1)).
    - intros x y hx hy. apply andb_true_iff in hx, hy. apply andb_true_iff.
      exact (subgroup_op (bool_pred s.1) x y (fst hx) (fst hy),
             subgroup_op (bool_pred t.1) x y (snd hx) (snd hy)).
    - intros x hx. apply andb_true_iff in hx. apply andb_true_iff.
      exact (subgroup_inv (bool_pred s.1) x (fst hx), subgroup_inv (bool_pred t.1) x (snd hx)).
  Defined. (* data: the meet *)

  Example meet_subgroupbool_at (s t : SubgroupBool) (x : A)
    : (s ⊓ t).1 x = andb (s.1 x) (t.1 x) := idpath.

  Lemma bool_pred_meet (s t : SubgroupBool) (x : A)
    : bool_pred (s ⊓ t).1 x <-> bool_pred s.1 x * bool_pred t.1 x.
  Proof. exact (andb_true_iff (s.1 x) (t.1 x)). Qed.

  (** * 3. The join *)

  (** [x] lies in every subgroup above [s] and [t]. *)
  Definition in_all_above (s t : SubgroupBool) (x : A) : Type
    := forall u : SubgroupBool, sb_sub s u -> sb_sub t u -> bool_pred u.1 x.

  Global Instance decidable_in_all_above (s t : SubgroupBool) (x : A)
    : Decidable (in_all_above s t x).
  Proof. unfold in_all_above, bool_pred. exact _. Defined. (* computes: the decision *)

  Global Instance join_subgroupbool : Join SubgroupBool.
  Proof.
    intros s t. refine (bool_of (in_all_above s t); _).
    snapply Build_IsSubgroup; [exact _ | | |].
    - apply bool_of_iff. intros u _ _. exact (subgroup_unit (bool_pred u.1)).
    - intros x y hx hy. apply bool_of_iff in hx, hy. apply bool_of_iff. intros u hs ht.
      exact (subgroup_op (bool_pred u.1) x y (hx u hs ht) (hy u hs ht)).
    - intros x hx. apply bool_of_iff in hx. apply bool_of_iff. intros u hs ht.
      exact (subgroup_inv (bool_pred u.1) x (hx u hs ht)).
  Defined. (* data: the join *)

  Example join_subgroupbool_at (s t : SubgroupBool)
    : (s ⊔ t).1 = bool_of (in_all_above s t) := idpath.

  Lemma sb_sub_join_l (s t : SubgroupBool) : sb_sub s (s ⊔ t).
  Proof. intros x hx. apply bool_of_iff. intros u hs _. exact (hs x hx). Qed.

  Lemma sb_sub_join_r (s t : SubgroupBool) : sb_sub t (s ⊔ t).
  Proof. intros x hx. apply bool_of_iff. intros u _ ht. exact (ht x hx). Qed.

  Lemma sb_join_least (s t u : SubgroupBool) (hs : sb_sub s u) (ht : sb_sub t u)
    : sb_sub (s ⊔ t) u.
  Proof. intros x hx. apply bool_of_iff in hx. exact (hx u hs ht). Qed.

  (** * 4. The lattice *)

  Definition islatticeorder_subgroupbool : @IsLatticeOrder SubgroupBool sb_sub _ _.
  Proof.
    snapply Build_IsLatticeOrder.
    - snapply Build_IsPartialOrder.
      + snapply Build_IsPreOrder.
        * exact ishprop_sb_sub.
        * intros s x h. exact h.
        * intros s t u h h' x hx. exact (h' x (h x hx)).
      + intros s t h h'. exact (path_subgroupbool s t h h').
    - intros s t x hx. exact (fst (fst (bool_pred_meet s t x) hx)).
    - intros s t x hx. exact (snd (fst (bool_pred_meet s t x) hx)).
    - intros s t u hs ht x hx. exact (snd (bool_pred_meet s t x) (hs x hx, ht x hx)).
    - exact sb_sub_join_l.
    - exact sb_sub_join_r.
    - exact sb_join_least.
  Defined. (* data: the order's proofs, used by the lattice *)

  Global Instance islattice_subgroupbool : IsLattice SubgroupBool
    := @islattice_latticeorder SubgroupBool sb_sub _ _ islatticeorder_subgroupbool.

  (** The lattice's order, [s ⊓ t = s], is inclusion. *)
  Lemma sb_sub_iff_le (s t : SubgroupBool) : sb_sub s t <-> s ≤ t.
  Proof.
    exact (@lo_le_iff_meet SubgroupBool sb_sub _ _ islatticeorder_subgroupbool s t).
  Qed.

End SubgroupLattice.
