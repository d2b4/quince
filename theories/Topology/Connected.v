(** Connected subsets of a space. A subset [S] is preconnected when
    no two opens split it: if [U] and [V] cover [S] and no point of [S]
    lies in both, then no point of [S] lies in [U] while another lies
    in [V]. It is connected when it is also inhabited. A preconnected
    subset meeting [U] lies inside [U]. The empty subset and the
    points are preconnected, and so is the join of two preconnected
    subsets with a common point. A continuous map sends preconnected
    and connected subsets to preconnected and connected images. A
    continuous map to the discrete [Bool] is constant on a preconnected
    subset, so on a preconnected space.
    Original over Space and Compact; the statement shapes are Mathlib's
    [IsPreconnected], [IsConnectedSubset], [IsPreconnected.union],
    [IsPreconnected.image] and [IsPreconnected.constant] (Mathlib,
    commit 56a005855ea17e0b0958f73ec801ae140b0a1679,
    [Topology.Connected.Basic] and
    [Topology.Connected.TotallyDisconnected]), with
    the negative form of the splitting, so no excluded middle is used.
    Contents:
    1. Preconnected and connected subsets
    2. Points and joins
    3. Continuous images
    4. Maps to the discrete booleans
    Layer: Topology.
    Dependencies: Space, Compact; Hierarchy Operations, Notations,
    HPropLattice, Subsets; HoTT Basics, Types, Truncations.
    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Topology Require Import Space Compact.

Local Open Scope hierarchy_scope.

Section Connected.

  Context {X : Type} `{Open X}.

  (** * 1. Preconnected and connected subsets *)

  Definition IsPreconnected (S : X -> HProp) : Type
    := forall U V : X -> HProp, is_open U -> is_open V -> subset S (U ⊔ V)
       -> (forall x, S x -> U x -> V x -> Empty)
       -> forall x y, S x -> S y -> U x -> V y -> Empty.

  Global Instance ishprop_preconnected `{Funext} (S : X -> HProp) : IsHProp (IsPreconnected S)
    := _.

  Definition IsConnectedSubset (S : X -> HProp) : Type := merely {x : X & S x} * IsPreconnected S.

  Global Instance ishprop_connected `{Funext} (S : X -> HProp) : IsHProp (IsConnectedSubset S) := _.

  (** A preconnected subset that meets one side of a split lies in it. *)
  Lemma preconnected_in (S : X -> HProp) (c : IsPreconnected S) (U V : X -> HProp)
    (oU : is_open U) (oV : is_open V) (cov : subset S (U ⊔ V))
    (disj : forall x, S x -> U x -> V x -> Empty) (x y : X) (sx : S x) (sy : S y) (u : U x)
    : U y.
  Proof.
    pose proof (cov y sy) as w. strip_truncations.
    destruct w as [u' | v]; [exact u' | elim (c U V oU oV cov disj x y sx sy u v)].
  Qed.

  Example preconnected_bot : IsPreconnected ⊥
    := fun _ _ _ _ _ _ x _ e _ _ _ => e.

  (** * 2. Points and joins *)

  Definition point_subset (x0 : X) : X -> HProp := fun x => Build_HProp (merely (x = x0)).

  Example point_subset_center (x0 : X) : point_subset x0 x0 := tr idpath.

  Lemma connected_point (x0 : X) : IsConnectedSubset (point_subset x0).
  Proof.
    refine (tr (x0; tr idpath), _).
    intros U V oU oV cov disj x y sx sy u v. strip_truncations.
    exact (disj x0 (tr idpath) (transport U sx u) (transport V sy v)).
  Qed.

  Theorem preconnected_join (S T : X -> HProp) (x0 : X) (s0 : S x0) (t0 : T x0)
    (cS : IsPreconnected S) (cT : IsPreconnected T)
    : IsPreconnected (S ⊔ T).
  Proof.
    intros U V oU oV cov disj x y sx sy u v.
    pose (covS := fun z (s : S z) => cov z (tr (inl s))).
    pose (covT := fun z (t : T z) => cov z (tr (inr t))).
    pose (disjS := fun z (s : S z) => disj z (tr (inl s))).
    pose (disjT := fun z (t : T z) => disj z (tr (inr t))).
    assert (u0 : U x0).
    { strip_truncations. destruct sx as [s | t].
      - exact (preconnected_in S cS U V oU oV covS disjS x x0 s s0 u).
      - exact (preconnected_in T cT U V oU oV covT disjT x x0 t t0 u). }
    strip_truncations. destruct sy as [s | t].
    - exact (cS U V oU oV covS disjS x0 y s0 s u0 v).
    - exact (cT U V oU oV covT disjT x0 y t0 t u0 v).
  Qed.

  Corollary connected_join (S T : X -> HProp) (x0 : X) (s0 : S x0) (t0 : T x0)
    (cS : IsPreconnected S) (cT : IsPreconnected T)
    : IsConnectedSubset (S ⊔ T).
  Proof. exact (tr (x0; tr (inl s0)), preconnected_join S T x0 s0 t0 cS cT). Qed.

End Connected.

Section Images.

  Context {X Y : Type} `{Open X, Open Y}.

  (** * 3. Continuous images *)

  Theorem preconnected_image (f : X -> Y) `{!IsContinuous f}
    (S : X -> HProp) (c : IsPreconnected S)
    : IsPreconnected (subset_image f S).
  Proof.
    intros U V oU oV cov disj x y sx sy u v. strip_truncations.
    destruct sx as [a [sa pa]], sy as [b [sb pb]].
    exact (c (preimage f U) (preimage f V) (continuous_preimage U oU)
             (continuous_preimage V oV) (fun z sz => cov (f z) (tr (z; (sz, idpath))))
             (fun z sz => disj (f z) (tr (z; (sz, idpath)))) a b sa sb
             (transport U pa^ u) (transport V pb^ v)).
  Qed.

  Corollary connected_image (f : X -> Y) `{!IsContinuous f}
    (S : X -> HProp) (c : IsConnectedSubset S)
    : IsConnectedSubset (subset_image f S).
  Proof.
    refine (_, preconnected_image f S (snd c)).
    pose proof (fst c) as i. strip_truncations. destruct i as [x s].
    exact (tr (f x; tr (x; (s, idpath)))).
  Qed.

End Images.

Section Bool.

  Context {X : Type} `{Open X}.

  (** * 4. Maps to the discrete booleans *)

  (** A continuous map to the discrete booleans is constant on a
      preconnected subset. *)
  Theorem preconnected_bool_const_on (S : X -> HProp) (c : IsPreconnected S) (f : X -> Bool)
    (cf : @IsContinuous X Bool _ (open_discrete Bool) f) (x y : X) (sx : S x) (sy : S y)
    : f x = f y.
  Proof.
    pose (U := preimage f (fun b => Build_HProp (b = true))).
    pose (V := preimage f (fun b => Build_HProp (b = false))).
    assert (cov : subset S (U ⊔ V)).
    { intros z _. unfold U, V, preimage. cbn.
      destruct (f z); [exact (tr (inl idpath)) | exact (tr (inr idpath))]. }
    assert (disj : forall z, S z -> U z -> V z -> Empty).
    { intros z _ p q. exact (true_ne_false (p^ @ q)). }
    assert (key : forall b b' : Bool, f x = b -> f y = b' -> b = b').
    2: exact (key (f x) (f y) idpath idpath).
    intros [] [] ex ey; try reflexivity.
    - elim (c U V (cf _ tt) (cf _ tt) cov disj x y sx sy ex ey).
    - refine (Empty_rec (c V U (cf _ tt) (cf _ tt) _ (fun z s q p => disj z s p q)
                           x y sx sy ex ey)).
      intros z s. pose proof (cov z s) as w. strip_truncations.
      destruct w as [p | q]; [exact (tr (inr p)) | exact (tr (inl q))].
  Qed.

  Corollary preconnected_bool_const (c : IsPreconnected ⊤) (f : X -> Bool)
    (cf : @IsContinuous X Bool _ (open_discrete Bool) f) (x y : X)
    : f x = f y.
  Proof. exact (preconnected_bool_const_on ⊤ c f cf x y tt tt). Qed.

End Bool.
