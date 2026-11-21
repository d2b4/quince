(** Split cleavings and discrete fibrations, for a functor
    [p : E -> B]. An object over [b] is an [e] with a path [p e = b].
    A cleaving is split when the lift of the identity of [p e] is [e]
    itself with the identity, and the lift of [g · f] is the lift of
    [g] at the lift of [f], with the composite of the two lifted maps;
    each up to a path of objects over the base. A functor is a
    discrete fibration when every [f : b -> p e] has exactly one lift:
    the type of objects [e'] over [b] with a map [e' -> e] over [f] is
    contractible; and its objects over each [b] form a set. Two lifts
    of one map in a discrete fibration are then equal. The identity
    functor's cleaving is split.

    Translated from UniMath CategoryTheory.DisplayedCats.Fibrations
    ([is_split_id], [is_split_comp], [is_split], [is_discrete_fibration],
    [unique_lift]) into the Coq-HoTT foundation, for a functor rather
    than a displayed category, as [Fibration] does: an object over [b]
    is a pair of an object and a path, so each equality of objects
    over the base is a path of objects with a condition on the paths to
    the base. UniMath's [is_split] also asks the fibres to be sets;
    [IsSplitCleaving] does not, as Jacobs, "Categorical Logic and Type
    Theory" (1999), Definition 1.4.3 (ii) (p. 50), does not: there the
    canonical [id ⇒ (id)*] and [u*v* ⇒ (v ∘ u)*] are identities.
    Reproved.

    Contents:
    1. Split cleavings
    2. Discrete fibrations
    3. The identity functor

    Layer: Categories.

    Provenance: UniMath; module
    UniMath.CategoryTheory.DisplayedCats.Fibrations (is_split_id,
    is_split_comp, is_split, is_discrete_fibration, unique_lift); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 3053 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Fibration.

(** * 1. Split cleavings *)

Section Split.

  Context {E B : PreCategory} (p : Functor E B) (c : Cleaving p).

  (** The lift of [1 : p e -> p e] is [1 : e -> e]. *)
  Definition IsSplitId : Type
    := forall e : E,
       {k : cl_ob (c e (p e) (cat_id (p e))) = e
        & (ap p k = cl_base (c e (p e) (cat_id (p e))))
          * (cl_mor (c e (p e) (cat_id (p e))) = idtomor k)}.

  (** The map [g : b' -> b] read as a map into the base of the lift of [f]. *)
  Definition split_reindex {e : E} {b b' : B} (f : hom b (p e)) (g : hom b' b)
    : hom b' (p (cl_ob (c e b f)))
    := cat_comp g (idtomor (cl_base (c e b f))^).

  (** The lift of [g · f] is the lift of [g] at the lift of [f]. *)
  Definition IsSplitComp : Type
    := forall (e : E) (b b' : B) (f : hom b (p e)) (g : hom b' b),
       {k : cl_ob (c e b' (cat_comp g f)) = cl_ob (c _ b' (split_reindex f g))
        & (ap p k @ cl_base (c _ b' (split_reindex f g)) = cl_base (c e b' (cat_comp g f)))
          * (cl_mor (c e b' (cat_comp g f))
             = cat_comp (idtomor k) (cat_comp (cl_mor (c _ b' (split_reindex f g)))
                                       (cl_mor (c e b f))))}.

  Definition IsSplitCleaving : Type := IsSplitId * IsSplitComp.

End Split.

(** * 2. Discrete fibrations *)

Section Discrete.

  Context {E B : PreCategory} (p : Functor E B).

  (** The lifts of [f : b -> p e]: an object over [b] with a map to [e]
      over [f]. *)
  Definition Lift (e : E) {b : B} (f : hom b (p e)) : Type
    := {e' : E & {β : p e' = b & {m : hom e' e & fmor p m = cat_comp (idtomor β) f}}}.

  Definition IsDiscreteFibration : Type
    := (forall (e : E) (b : B) (f : hom b (p e)), Contr (Lift e f))
       * (forall b : B, IsHSet {e : E & p e = b}).

  (** UniMath's [unique_lift]: two lifts of one map are equal. *)
  Lemma discrete_lift_unique (D : IsDiscreteFibration) {e : E} {b : B} {f : hom b (p e)}
    (l l' : Lift e f) : l = l'.
  Proof. exact (@path_contr _ (fst D e b f) l l'). Qed.

  (** The lift of [f] in a discrete fibration. *)
  Definition discrete_lift (D : IsDiscreteFibration) (e : E) {b : B} (f : hom b (p e)) : Lift e f
    := @center _ (fst D e b f).

End Discrete.

(** * 3. The identity functor *)

(** The identity functor's cleaving lifts [f] by itself, so it is split. *)
Lemma issplit_cleaving_identity (C : PreCategory) : IsSplitCleaving _ (cleaving_identity C).
Proof.
  split.
  - intro e. exact (idpath; (idpath, idpath)).
  - intros e b b' f g. refine (idpath; (idpath, _)). cbn.
    unfold split_reindex. cbn.
    exact (ap (fun h => cat_comp h f) (id_right g)^ @ (id_left _)^).
Qed.

Example cleaving_identity_split_reindex (C : PreCategory) (e b b' : C) (f : hom b e) (g : hom b' b)
  : split_reindex _ (cleaving_identity C) f g = cat_comp g (cat_id b) := idpath.
