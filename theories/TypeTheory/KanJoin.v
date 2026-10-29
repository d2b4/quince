(** Two partial families that agree where both are defined join into
    one on the union of their sieves. At a map in the union the joined
    family takes the first family's value where the first sieve holds and
    the second's elsewhere; it agrees with each, and a family that agrees
    with both agrees with the join.

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Definition 5.3, (5.4), page 7: compatible partial elements on [φ]
    and [ψ], agreeing wherever both are defined, have a join on
    [φ ∨ ψ] restricting to each; the proof of Theorem 5.15, (5.29),
    page 15, composes over such a join, the tube with the two ends of a
    path.

    Contents:
    1. Cases of a disjunction
    2. The join and its agreement

    Layer: TypeTheory.
    Dependencies: KanFamily, CubeSieve, CartesianCube, PresheafTypes;
    Categories Category, Functor, Presheaf, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve PresheafTypes KanFamily.

Section KanJoin.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  (** * 1. Cases of a disjunction *)

  (** The first disjunct when it holds, else the second. *)
  Definition orb_case (b b' : Bool) : orb b b' = true -> (b = true) + (b' = true)
    := match b as b0 return (orb b0 b' = true -> (b0 = true) + (b' = true)) with
       | true => fun _ => inl idpath
       | false => fun h => inr h
       end.

  Example orb_case_true (b' : Bool) (h : orb true b' = true) : orb_case true b' h = inl idpath
    := idpath.

  Context {Γ : Psh} (A : CodePsh U El (elements Γ)).

  (** * 2. The join and its agreement *)

  Section Join.

    Context {c : cart_cube} {x : GenEl c} {S S' : DSieve c} (t : PFam A x S)
      (t' : PFam A x S') (a : PAgree t t').

    Definition pfam_join_value (m : cart_cube) (f : hom m c) (h : ds_holds (ds_or S S') f)
      : El (cpsh_ob A (m; x m f))
      := match orb_case _ _ h with
         | inl p => t.1 m f p
         | inr p => t'.1 m f p
         end.

    Lemma ds_holds_comp {T : DSieve c} {m k : cart_cube} (g : hom k m) {f : hom m c}
      {f' : hom k c} (q : cat_comp g f = f') (h : ds_holds T f) : ds_holds T f'.
    Proof. exact (transport (fun z => ds_holds T z) q (ds_closed T g f h)). Qed.

    Definition pfam_join : PFam A x (ds_or S S').
    Proof.
      exists pfam_join_value.
      intros m k g f f' h h' e q. unfold pfam_join_value.
      destruct (orb_case _ _ h) as [p|p], (orb_case _ _ h') as [p'|p'].
      - exact (t.2 m k g f f' p p' e q).
      - exact (t.2 m k g f f' p (ds_holds_comp g q p) e q @ a k f' _ p').
      - exact (t'.2 m k g f f' p (ds_holds_comp g q p) e q @ (a k f' p' _)^).
      - exact (t'.2 m k g f f' p p' e q).
    Defined. (* data: the join is a tube that is composed *)

    Example pfam_join_left (m : cart_cube) (f : hom m c) (p : ds_holds S f)
      (h : ds_holds (ds_or S S') f) (e : orb_case _ _ h = inl p)
      : pfam_join.1 m f h = t.1 m f p.
    Proof. exact (ap (fun z => match z with inl p => t.1 m f p | inr p => t'.1 m f p end) e). Qed.

    Lemma pagree_join_l : PAgree t pfam_join.
    Proof.
      intros m f p h. change (t.1 m f p = pfam_join_value m f h). unfold pfam_join_value.
      destruct (orb_case _ _ h) as [p'|p'].
      - exact (ap (t.1 m f) (path_ishprop _ _)).
      - exact (a m f p p').
    Qed.

    Lemma pagree_join_r : PAgree t' pfam_join.
    Proof.
      intros m f p h. change (t'.1 m f p = pfam_join_value m f h). unfold pfam_join_value.
      destruct (orb_case _ _ h) as [p'|p'].
      - exact (a m f p' p)^.
      - exact (ap (t'.1 m f) (path_ishprop _ _)).
    Qed.

    Lemma pagree_join {S'' : DSieve c} {u : PFam A x S''} (b : PAgree t u) (b' : PAgree t' u)
      : PAgree pfam_join u.
    Proof.
      intros m f h h''. change (pfam_join_value m f h = u.1 m f h''). unfold pfam_join_value.
      destruct (orb_case _ _ h) as [p|p]; [exact (b m f p h'') | exact (b' m f p h'')].
    Qed.

  End Join.

  Lemma pagree_sym {c : cart_cube} {x : GenEl c} {S S' : DSieve c} {t : PFam A x S}
    {t' : PFam A x S'} (a : PAgree t t') : PAgree t' t.
  Proof. intros m f h h'. exact (a m f h' h)^. Qed.

End KanJoin.

Arguments pfam_join {_ U El Γ A c x S S'} t t' a.
Arguments pagree_join_l {_ U El Γ A c x S S'} t t' a _ _ _ _.
Arguments pagree_join_r {_ U El Γ A c x S S'} t t' a _ _ _ _.
Arguments pagree_join {_ U El Γ A c x S S'} t t' a {S'' u} b b' _ _ _ _.
Arguments pagree_sym {_ U El Γ A c x S S' t t'} a _ _ _ _.
