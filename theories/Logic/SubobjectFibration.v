(** The subobject fibration. Its total category [sub_total] has as
    objects the pairs [(I, S)] of an object and a subobject of it, and
    as morphisms [(I, S) -> (J, T)] the maps [u : I -> J] along which
    [S] factors through [T], a mere proposition
    ([ishprop_factorsthrough]); the projection [sub_proj] forgets the
    subobject. A morphism over [u] is cartesian exactly when
    [u^*T ≤ S] ([iscartesian_sub_iff]), so the chosen pullbacks
    [sub_pull] give a cleaving ([sub_cleaving]) and the projection is
    a fibration ([isfibration_sub_proj]). The morphisms over the
    identity of [I] are the order [≤] of [Logic/Subobject]
    ([sub_vertical], [sub_le_of_vertical]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), section 1.3, "Monos and subobjects", p. 43: "the
    (restricted) codomain functor Mono(B) → B is a fibration; it will
    be called the fibration of monos (of B). This functor is a
    fibration because a pullback of a mono along an arbitrary map is a
    mono again"; and the subobject fibration of Theorem 4.4.4,
    pp. 258-260, over which that theorem's (ii)-(v) are stated.
    Differences: subobjects are not quotiented, so the total category
    is Jacobs's [Mono(B)], whose fibres are preorders, rather than its
    fibrewise poset reflection [Sub(B)]; a morphism is the base map
    alone, the top map of Jacobs's square being unique since the
    codomain's monic cancels; pullbacks are chosen.

    Contents:
    1. The total category
    2. The projection
    3. Cartesian morphisms
    4. The cleaving
    5. The fibres

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Notations.
From Quince.Categories Require Import Category Functor CartesianMorphism Fibration.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectImage SubobjectStable.
Local Open Scope hierarchy_scope.

(** * 1. The total category *)

Section Total.

  Context {C : PreCategory}.

  (** An object and a subobject of it. *)
  Definition SubPair : Type := {I : C & Subobject I}.

  (** [u : I -> J] along which [S] factors through [T]. *)
  Definition sub_total_hom (X Y : SubPair) : Type
    := {u : hom X.1 Y.1 & FactorsThrough (cat_comp (sub_mor X.2) u) Y.2}.

  Lemma path_sub_total_hom {X Y : SubPair} (m n : sub_total_hom X Y) : m.1 = n.1 -> m = n.
  Proof. exact (path_sigma_hprop m n). Qed.

  Definition sub_total_id (X : SubPair) : sub_total_hom X X
    := (cat_id X.1; (cat_id (sub_dom X.2); id_left _ @ (id_right _)^)).

  Definition sub_total_comp {X Y Z : SubPair} (m : sub_total_hom X Y) (n : sub_total_hom Y Z)
    : sub_total_hom X Z
    := (cat_comp m.1 n.1;
        (cat_comp m.2.1 n.2.1;
         assoc' _ _ _ @ ap (cat_comp m.2.1) n.2.2 @ assoc _ _ _
         @ ap (fun w => cat_comp w n.1) m.2.2 @ assoc' _ _ _)).

  #[local] Instance hom_sub_total : Hom SubPair := sub_total_hom.
  #[local] Instance catid_sub_total : CatId SubPair := sub_total_id.
  #[local] Instance catcomp_sub_total : CatComp SubPair := @sub_total_comp.

  #[local] Instance isprecategory_sub_total : IsPreCategory SubPair.
  Proof.
    snapply Build_IsPreCategory.
    - intros X Y. unfold hom, hom_sub_total, sub_total_hom. exact _.
    - intros X Y m. apply path_sub_total_hom. exact (id_left m.1).
    - intros X Y m. apply path_sub_total_hom. exact (id_right m.1).
    - intros W X Y Z m n r. apply path_sub_total_hom. exact (assoc m.1 n.1 r.1).
  Qed.

  (** Jacobs's [Mono(B)], unquotiented [Sub(B)]. *)
  Definition sub_total : PreCategory := Build_PreCategory SubPair _ _ _ _.

  (** A morphism of the total category from its base map and a
      factorisation. *)
  Definition sub_total_mor {I J : C} {S : Subobject I} {T : Subobject J} (u : hom I J)
    (f : FactorsThrough (cat_comp (sub_mor S) u) T)
    : @hom sub_total _ ((I; S) : SubPair) ((J; T) : SubPair)
    := (u; f).

End Total.

Arguments sub_total C : clear implicits.

Example sub_total_comp_base {C : PreCategory} {X Y Z : sub_total C} (m : hom X Y) (n : hom Y Z)
  : (cat_comp m n).1 = cat_comp m.1 n.1 := idpath.

Example sub_total_id_base {C : PreCategory} (X : sub_total C) : (cat_id X).1 = cat_id X.1
  := idpath.

(** * 2. The projection *)

Definition sub_proj (C : PreCategory) : Functor (sub_total C) C
  := Build_Functor (sub_total C) C pr1 (fun X Y m => m.1) (fun X => idpath)
       (fun X Y Z m n => idpath).

Example sub_proj_fobj {C : PreCategory} (I : C) (S : Subobject I)
  : sub_proj C ((I; S) : sub_total C) = I := idpath.

Example sub_proj_fmor {C : PreCategory} {X Y : sub_total C} (m : hom X Y)
  : fmor (sub_proj C) m = m.1 := idpath.

(** * 3. Cartesian morphisms *)

Section Cartesian.

  Context {C : PreCategory} {I J : C} {S : Subobject I} {T : Subobject J}
    (f : @hom (sub_total C) _ (I; S) (J; T)).

  (** Every map into [I] whose composite with [f.1] factors through [T]
      factors through [S]. *)
  Definition SubCartesian : Type
    := forall (Z : C) (x : hom Z I), FactorsThrough (cat_comp x f.1) T -> FactorsThrough x S.

  Lemma iscartesian_of_subcartesian (H : SubCartesian) : IsCartesian (sub_proj C) f.
  Proof.
    apply build_iscartesian.
    - intros [Z R] g h q. cbn in h, q.
      refine (sub_total_mor h (H _ _ (factors_path g.2 (ap (cat_comp (sub_mor R)) q @ assoc _ _ _)));
              (idpath, _)).
      apply path_sub_total_hom. exact q^.
    - intros z k k' ep ef. apply path_sub_total_hom. exact ep.
  Qed.

  (** A cartesian morphism lifts [x] from the top subobject of [Z]. *)
  Lemma subcartesian_of_iscartesian (Hf : IsCartesian (sub_proj C) f) : SubCartesian.
  Proof.
    intros Z x g.
    pose (gz := @sub_total_mor C Z J (sub_top Z) T (cat_comp x f.1)
                  (factors_path g (id_left _)^)).
    pose (k := cart_factor Hf gz x idpath).
    exact (factors_path k.2 (id_left _ @ cart_factor_over Hf gz x idpath)).
  Qed.

  Theorem iscartesian_sub_iff_factors : IsCartesian (sub_proj C) f <-> SubCartesian.
  Proof.
    split.
    - exact subcartesian_of_iscartesian.
    - exact iscartesian_of_subcartesian.
  Qed.

  (** With pullbacks: cartesian exactly when [f.1^*T ≤ S], so [S] and
      [f.1^*T] are equivalent, since [S ≤ f.1^*T] always holds. *)
  Lemma subcartesian_iff_pull (PB : Pullbacks C) : SubCartesian <-> sub_pull PB f.1 T ≤ S.
  Proof.
    split.
    - intros H. exact (H _ _ (pull_factors PB f.1 (sub_le_refl (sub_pull PB f.1 T)))).
    - intros le Z x g. exact (factors_le (factors_pull PB f.1 g) le).
  Qed.

  Theorem iscartesian_sub_iff (PB : Pullbacks C)
    : IsCartesian (sub_proj C) f <-> sub_pull PB f.1 T ≤ S.
  Proof. exact (iff_compose iscartesian_sub_iff_factors (subcartesian_iff_pull PB)). Qed.

  Lemma sub_le_pull_of_hom (PB : Pullbacks C) : S ≤ sub_pull PB f.1 T.
  Proof. exact (factors_pull PB f.1 f.2). Qed.

End Cartesian.

Example subcartesian_unfold {C : PreCategory} {I J : C} {S : Subobject I} {T : Subobject J}
  (f : @hom (sub_total C) _ (I; S) (J; T)) (H : SubCartesian f) {Z : C} (x : hom Z I)
  (g : FactorsThrough (cat_comp x f.1) T) : FactorsThrough x S
  := H Z x g.

(** * 4. The cleaving *)

Section Cleaving.

  Context {C : PreCategory} (PB : Pullbacks C).

  (** The chosen lift of [u] at [(J, T)]: [u] from [(I, u^*T)]. *)
  Definition sub_pull_hom {I J : C} (u : hom I J) (T : Subobject J)
    : @hom (sub_total C) _ (I; sub_pull PB u T) (J; T)
    := sub_total_mor u (pull_factors PB u (sub_le_refl (sub_pull PB u T))).

  Lemma iscartesian_sub_pull_hom {I J : C} (u : hom I J) (T : Subobject J)
    : IsCartesian (sub_proj C) (sub_pull_hom u T).
  Proof. apply (snd (iscartesian_sub_iff _ PB)). exact (sub_le_refl _). Qed.

  Definition sub_cleaving : Cleaving (sub_proj C).
  Proof.
    intros [J T] I u.
    snapply (Build_CartesianLift _ _ _ _ _ _ ((I; sub_pull PB u T) : sub_total C) idpath
               (sub_pull_hom u T)).
    - exact (id_left u)^.
    - exact (iscartesian_sub_pull_hom u T).
  Defined. (* data: its lifts are the chosen pullbacks *)

  Definition isfibration_sub_proj : IsFibration (sub_proj C)
    := isfibration_cleaving sub_cleaving.

End Cleaving.

Example sub_pull_hom_base {C : PreCategory} (PB : Pullbacks C) {I J : C} (u : hom I J)
  (T : Subobject J) : (sub_pull_hom PB u T).1 = u := idpath.

Example sub_cleaving_ob {C : PreCategory} (PB : Pullbacks C) {I J : C} (u : hom I J)
  (T : Subobject J)
  : cl_ob (sub_cleaving PB ((J; T) : sub_total C) I u) = ((I; sub_pull PB u T) : sub_total C)
  := idpath.

(** The fibration of subsets. *)
Example isfibration_hset_sub `{Funext} : IsFibration (sub_proj hset_precategory)
  := isfibration_sub_proj hset_pullbacks.

(** * 5. The fibres *)

Section Fibres.

  Context {C : PreCategory} {I : C} {S T : Subobject I}.

  (** [S ≤ T] as a morphism over the identity. *)
  Definition sub_vertical (st : S ≤ T) : @hom (sub_total C) _ (I; S) (I; T)
    := sub_total_mor (cat_id I) (factors_path st (id_right _)^).

  (** And back. *)
  Definition sub_le_of_vertical (m : @hom (sub_total C) _ (I; S) (I; T)) (p : m.1 = cat_id I)
    : S ≤ T
    := factors_path m.2 (ap (cat_comp (sub_mor S)) p @ id_right _).

  Theorem sub_vertical_iff
    : {m : @hom (sub_total C) _ (I; S) (I; T) & fmor (sub_proj C) m = cat_id I} <-> S ≤ T.
  Proof.
    split.
    - intros [m p]. exact (sub_le_of_vertical m p).
    - intros st. exact (sub_vertical st; idpath).
  Qed.

End Fibres.

Example sub_vertical_base {C : PreCategory} {I : C} {S T : Subobject I} (st : S ≤ T)
  : fmor (sub_proj C) (sub_vertical st) = cat_id I := idpath.

Example sub_le_of_vertical_mor {C : PreCategory} {I : C} {S T : Subobject I} (st : S ≤ T)
  : (sub_le_of_vertical (sub_vertical st) idpath).1 = st.1 := idpath.
