(** Compactness by open covers. A family [U : I -> X -> HProp] covers
    a subset [K] ([covers U K]) when each point of [K] lies in some
    [U i], and a list [l] of indices covers [K] ([covers_list U l K])
    when each point of [K] lies in some [U i] with [i] in [l]. A subset
    [K] of a space is compact ([IsCompact K]) when every cover of [K]
    by a type-indexed family of opens has a finite subcover, given as
    a list of indices. The empty subset and the points are compact,
    the join of two compact subsets is compact, and the image of a
    compact subset under a continuous map is compact. A subset is
    closed when its complement is open; under [ExcludedMiddle] the
    meet of a compact subset with a closed one is compact.

    Original over Space; the definitions and statements are the
    textbook ones (Munkres, Topology, section 26), with Mathlib's
    Topology.Compactness.Compact ([isCompact_empty],
    [isCompact_singleton], [IsCompact.union], [IsCompact.image],
    [IsCompact.inter_right]) read for the statement shapes. The covers
    are indexed by types, as Space's unions are, so that no resizing is
    needed.

    Contents:
    1. Covers and compact subsets
    2. Closed subsets
    3. Small compact subsets and joins
    4. Continuous images
    5. Closed parts of compact subsets
    6. Examples

    Layer: Topology.
    Dependencies: Space; Hierarchy Operations, Notations, HPropLattice,
    Subsets; HoTT Basics, Types, Truncations, Universes.TruncType,
    ExcludedMiddle, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Topology Require Import Space.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Covers and compact subsets *)

Definition covers {X I : Type} (U : I -> X -> HProp) (K : X -> HProp) : Type
  := forall x, K x -> merely {i : I & U i x}.

Definition covers_list {X I : Type} (U : I -> X -> HProp) (l : list I) (K : X -> HProp)
  : Type
  := forall x, K x -> merely {i : I & (InList i l * U i x)%type}.

Definition IsCompact {X : Type} `{Open X} (K : X -> HProp) : Type
  := forall (I : Type) (U : I -> X -> HProp), (forall i, is_open (U i)) -> covers U K
     -> merely {l : list I & covers_list U l K}.

Example covers_at {X I : Type} (U : I -> X -> HProp) (K : X -> HProp)
  : covers U K = forall x, K x -> merely {i : I & U i x}
  := idpath.

Example covers_list_nil {X I : Type} (U : I -> X -> HProp) (K : X -> HProp)
  : covers_list U nil K = forall x, K x -> merely {i : I & (Empty * U i x)%type}
  := idpath.

Example covers_list_cons {X I : Type} (U : I -> X -> HProp) (i : I) (K : X -> HProp)
  : covers_list U [i] K = forall x, K x -> merely {j : I & (((i = j) + Empty) * U j x)%type}
  := idpath.

Example iscompact_at {X : Type} `{Open X} (K : X -> HProp)
  : IsCompact K = forall (I : Type) (U : I -> X -> HProp), (forall i, is_open (U i))
                  -> covers U K -> merely {l : list I & covers_list U l K}
  := idpath.

Global Instance ishprop_iscompact `{Funext} {X : Type} `{Open X} (K : X -> HProp)
  : IsHProp (IsCompact K).
Proof. unfold IsCompact. exact _. Defined.

(** A list of indices covering a subset covers each smaller one. *)

Definition covers_list_subset {X I : Type} (U : I -> X -> HProp) (l : list I)
  (K L : X -> HProp) (p : subset L K) (c : covers_list U l K)
  : covers_list U l L
  := fun x u => c x (p x u).

(** * 2. Closed subsets *)

Definition complement `{Funext} {X : Type} (K : X -> HProp) : X -> HProp
  := fun x => Build_HProp (~ K x).

Definition closed `{Funext} {X : Type} `{Open X} (K : X -> HProp) : Type
  := is_open (complement K).

Example complement_at `{Funext} {X : Type} (K : X -> HProp) (x : X)
  : complement K x = Build_HProp (~ K x) := idpath.

Example closed_at `{Funext} {X : Type} `{Open X} (K : X -> HProp)
  : closed K = is_open (fun x => Build_HProp (~ K x)) := idpath.

(** * 3. Small compact subsets and joins *)

Section Compact.

  Context {X : Type} `{Open X}.

  Definition compact_bot : IsCompact (⊥ : X -> HProp)
    := fun I U _ _ => tr (nil; fun x e => Empty_rec e).

  Lemma compact_point (x : X) : IsCompact (fun y => Build_HProp (merely (y = x))).
  Proof.
    intros I U _ c. pose proof (c x (tr idpath)) as i. strip_truncations. destruct i as [i u].
    refine (tr ([i]; _)). intros y p. strip_truncations. destruct p.
    exact (tr (i; (inl idpath, u))).
  Qed.

  Lemma compact_join (K L : X -> HProp) (cK : IsCompact K) (cL : IsCompact L)
    : IsCompact (K ⊔ L).
  Proof.
    intros I U oU c.
    pose proof (cK I U oU (fun x k => c x (tr (inl k)))) as a.
    pose proof (cL I U oU (fun x k => c x (tr (inr k)))) as b.
    strip_truncations. destruct a as [l a], b as [m b].
    refine (tr (l ++ m; _)). intros x k. strip_truncations. destruct k as [k | k].
    - pose proof (a x k) as e. strip_truncations. destruct e as [i [h u]].
      exact (tr (i; (equiv_inlist_app l m i (inl h), u))).
    - pose proof (b x k) as e. strip_truncations. destruct e as [i [h u]].
      exact (tr (i; (equiv_inlist_app l m i (inr h), u))).
  Qed.

  (** * 4. Continuous images *)

  Definition subset_image {Y : Type} (f : X -> Y) (K : X -> HProp) : Y -> HProp
    := fun y => Build_HProp (merely {x : X & (K x * (f x = y))%type}).

  Example subset_image_at {Y : Type} (f : X -> Y) (K : X -> HProp) (y : Y)
    : subset_image f K y = Build_HProp (merely {x : X & (K x * (f x = y))%type})
    := idpath.

  Lemma compact_image {Y : Type} `{Open Y} (f : X -> Y) `{!IsContinuous f} (K : X -> HProp)
    (cK : IsCompact K)
    : IsCompact (subset_image f K).
  Proof.
    intros I V oV c.
    pose proof (cK I (fun i => preimage f (V i)) (fun i => continuous_preimage _ (oV i))
                  (fun x k => c (f x) (tr (x; (k, idpath))))) as a.
    strip_truncations. destruct a as [l a]. refine (tr (l; _)).
    intros y k. strip_truncations. destruct k as [x [k p]]. destruct p. exact (a x k).
  Qed.

End Compact.

(** * 5. Closed parts of compact subsets

    The left entries of a list of a sum type. *)

Fixpoint list_lefts {A B : Type} (l : list (A + B)) : list A
  := match l with
     | nil => nil
     | inl a :: l => a :: list_lefts l
     | inr _ :: l => list_lefts l
     end.

Example list_lefts_example : list_lefts [inl 1%nat, inr tt, inl 2%nat] = [1%nat, 2%nat]
  := idpath.

Lemma inlist_lefts {A B : Type} (a : A) (l : list (A + B))
  : InList (inl a) l -> InList a (list_lefts l).
Proof.
  induction l as [| [b | b] l IH]; cbn.
  - exact idmap.
  - intros [p | h].
    + exact (inl (path_sum_inl B p)).
    + exact (inr (IH h)).
  - intros [p | h].
    + destruct (inr_ne_inl b a p).
    + exact (IH h).
Qed.

(** The complement of the closed subset covers what the cover misses;
    deciding which points it is needed for takes [ExcludedMiddle]. *)

Theorem compact_meet_closed `{ExcludedMiddle} `{Funext} {X : Type} `{Open X}
  (K C : X -> HProp) (cK : IsCompact K) (oC : closed C)
  : IsCompact (K ⊓ C).
Proof.
  intros I U oU c.
  pose (U' := fun j : I + Unit => match j with inl i => U i | inr _ => complement C end).
  assert (cov : covers U' K).
  { intros x k. destruct (LEM (C x) _) as [p | n].
    - pose proof (c x (k, p)) as e. strip_truncations. destruct e as [i u].
      exact (tr (inl i; u)).
    - exact (tr (inr tt; n)). }
  pose proof (cK _ U' (fun j => match j with inl i => oU i | inr _ => oC end) cov) as a.
  strip_truncations. destruct a as [l a]. refine (tr (list_lefts l; _)).
  intros x [k p]. pose proof (a x k) as e. strip_truncations.
  destruct e as [[i | []] [h u]].
  - exact (tr (i; (inlist_lefts i l h, u))).
  - destruct (u p).
Qed.

(** * 6. Examples

    In the discrete topology on [Bool] the whole space is compact: the
    two points are covered by two members of any cover. *)

Example compact_bool : @IsCompact Bool (open_discrete Bool) ⊤.
Proof.
  intros I U _ c. pose proof (c true tt) as a. pose proof (c false tt) as b.
  strip_truncations. destruct a as [i u], b as [j v].
  refine (tr ([i, j]; _)). intros [|] _.
  - exact (tr (i; (inl idpath, u))).
  - exact (tr (j; (inr (inl idpath), v))).
Qed.
