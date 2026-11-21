(** The Kleisli splitting of a relative monad is initial. Every
    splitting [(E, L, R, φ)] of [T] receives a morphism from the Kleisli
    splitting: the comparison functor sends an object [c] to [L c] and a
    Kleisli map [k : J c -> T d] to [φ⁻¹ k : L c -> L d]. Over a base
    whose objects form a set, every morphism from the Kleisli splitting
    has this functor, so when [C] and [E] have sets of objects too the
    Kleisli splitting is an initial object of the precategory of strict
    splittings.

    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, Theorem
    2.12 and its proof (pages 8-9): "The Kleisli construction is the
    initial ... splitting", with [V X = L X] and [V k = φ_{X,L Y} k]
    (the paper's [φ], the inverse of the equivalence here). The paper's
    uniqueness reads [R_T X = R (V' X)] as an equality of objects; here
    the base's objects form a set, so any two such paths agree.

    Contents:
    1. The Kleisli splitting
    2. The comparison functor
    3. Uniqueness
    4. The Kleisli splitting is initial

    Layer: Categories.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor FunctorPath Terminal StrictCategory
  IdtomorSquare RelativeMonad RelativeKleisli RelativeAdjunction RelativeKleisliAdjunction
  RelativeSplitting.

(** * 1. The Kleisli splitting *)

Definition kleisli_splitting `{Funext} {C D : PreCategory} {J : Functor C D} (T : RelMonad J)
  : RelSplitting T
  := Build_RelSplitting T (rel_kleisli T) (rel_kleisli_left T) (rel_kleisli_right T)
       (kleisli_reladj T) (kleisli_reladj_splits T).

Example kleisli_splitting_cat `{Funext} {C D : PreCategory} {J : Functor C D} (T : RelMonad J)
  : spl_cat (kleisli_splitting T) = rel_kleisli T
  := idpath.

(** The Kleisli category of [T] has a set of objects when [C] does. *)
Global Instance isstrict_rel_kleisli {C D : PreCategory} {J : Functor C D} (T : RelMonad J)
  `{IsStrictCategory C}
  : IsStrictCategory (rel_kleisli T).
Proof.
  refine (istrunc_equiv_istrunc C _).
  exact (equiv_adjointify (@rkl C) (rkl_ob) (fun '(rkl c) => idpath) (fun c => idpath)).
Qed.

(** * 2. The comparison functor *)

Section Comparison.

  Context {C D E : PreCategory} {J : Functor C D} {L : Functor C E} {R : Functor E D}
    (P : RelAdjunction J L R).

  Local Notation φ := (radj_equiv P).

  Definition kleisli_comparison : Functor (rel_kleisli (reladj_relmonad P)) E.
  Proof.
    refine (Build_Functor (rel_kleisli (reladj_relmonad P)) E (fun x => L (rkl_ob x))
               (fun a b k => (φ (rkl_ob a) (L (rkl_ob b)))^-1 k) _ _).
    - intros [x]. exact (eissect _ _).
    - intros [x] [y] [z] k l. exact (radj_inv_post P k _).
  Defined. (* data: the Kleisli morphism's functor, computed with *)

  Example kleisli_comparison_fmor (a b : C) (k : hom (J a) (R (L b)))
    : @fmor _ _ kleisli_comparison (rkl a) (rkl b) k = (φ a (L b))^-1 k
    := idpath.

  Definition kleisli_comparison_issplitmor `{Funext}
    : IsSplitMor (kleisli_splitting (reladj_relmonad P)) (reladj_splitting P) kleisli_comparison.
  Proof.
    snapply Build_IsSplitMor.
    - intro c. exact idpath.
    - intros c c' f. cbn.
      refine (id_right _ @ radj_inv_pre P f _ @ ap (cat_comp _) (eissect _ _) @ _).
      exact (id_right _ @ (id_left _)^).
    - intro e. exact idpath.
    - intros e e' h. exact (id_right _ @ (id_left _)^).
    - intros c e g. cbn.
      exact (ap (φ c _) (id_left _) @ eisretr _ _ @ (id_right _)^).
  Defined. (* data: the morphism's conditions *)

End Comparison.

Definition kleisli_splitmor `{Funext} {C D : PreCategory} {J : Functor C D} {T : RelMonad J}
  (S : RelSplitting T)
  : SplitMor (kleisli_splitting T) S.
Proof.
  destruct S as [E L R P s]. destruct s.
  exact (kleisli_comparison P; kleisli_comparison_issplitmor P).
Defined. (* data: the morphism of Theorem 2.12 *)

Example kleisli_splitmor_reladj `{Funext} {C D E : PreCategory} {J : Functor C D}
  {L : Functor C E} {R : Functor E D} (P : RelAdjunction J L R)
  : (kleisli_splitmor (reladj_splitting P)).1 = kleisli_comparison P
  := idpath.

(** * 3. Uniqueness *)

(** Over a base with a set of objects, a morphism from the Kleisli
    splitting has the comparison functor. *)
Lemma kleisli_splitmor_unique `{Funext} {C D : PreCategory} {J : Functor C D}
  {T : RelMonad J} `{IsStrictCategory D} (S : RelSplitting T)
  (m : SplitMor (kleisli_splitting T) S)
  : m.1 = (kleisli_splitmor S).1.
Proof.
  destruct S as [E L R P s]. destruct s. destruct m as [V v]. cbn.
  refine (path_functor V (kleisli_comparison P) (fun x => sm_left_ob v (rkl_ob x)) _).
  intros [a] [b] k. apply idtomor_square_inv. cbn.
  apply (equiv_inj (radj_equiv P a (V (rkl b)))).
  refine (sm_equiv v (c := a) (e := rkl b) k @ _ @ (radj_post P _ _)^).
  rewrite eisretr, fmor_idtomor. cbn.
  (* the two paths [R (L b) = R (V b)] agree: the base is strict *)
  exact (ap _ (ap idtomor (path_ishprop _ _))).
Qed.

(** * 4. The Kleisli splitting is initial *)

(** Altenkirch, Chapman and Uustalu's Theorem 2.12, its Kleisli half. *)
Theorem kleisli_splitting_initial `{Funext} {C D : PreCategory} {J : Functor C D}
  (T : RelMonad J) `{IsStrictCategory C} `{IsStrictCategory D}
  : IsInitial (C := relsplit_precategory T) (Build_StrictSplitting (kleisli_splitting T) _).
Proof.
  intros [S hS].
  apply (Build_Contr _ (kleisli_splitmor S)). intro m.
  exact (path_splitmor _ _ (kleisli_splitmor_unique S m)^).
Qed.
