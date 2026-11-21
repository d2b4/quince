(** Functoriality of the smash product (its symmetry is [SmashSym]). Two maps out of
    [Smash A B] are homotopic when they agree on the points and on the
    glue paths ([Smash_ind_FlFr]). Pointed maps [f], [g] give
    [functor_smash f g : Smash A B ->* Smash X Y], which respects
    identities, composition and pointed homotopies, so [Smash] is a
    1-bifunctor on pointed types ([is1bifunctor_smash]).

    Adapted from Coq-HoTT (commit fd312335), module Homotopy.Smash
    (lines 220-372); the Coq-HoTT contributors. The module is outside
    the closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here, with upstream's proofs, onto Categories' wild
    categories and [WildPType]'s instances for pointed types.
    Maps are typed [->*] and composed by [o*], the kernel's pointed
    maps, which [WildPType] makes the morphisms of [pType], so that
    the kernel's [pointed_reduce] sees them.

    Contents:
    1. Homotopies between maps out of a smash product
    2. Functoriality
    3. The smash product as a bifunctor

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Smash (lines 220–372:
    Smash_ind_FlFr, Smash_ind_FFlr, functor_smash and its laws,
    is0bifunctor_smash, is1bifunctor_smash); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 143 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types
  Pointed.Core.
From Quince.Categories Require Import WildCore WildProd
  WildBifunctor WildPType.
From Quince.SyntheticHomotopy Require Import Smash.

Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope wild_scope.

(** * 1. Homotopies between maps out of a smash product *)

(** A version of [Smash_ind] specifically for proving that two functions from a [Smash] are homotopic. *)
Definition Smash_ind_FlFr {A B : pType} {P : Type} (f g : Smash A B -> P)
  (Hsm : forall a b, f (sm a b) = g (sm a b))
  (Hl : f auxl = g auxl) (Hr : f auxr = g auxr)
  (Hgluel : forall a, ap f (gluel a) @ Hl = Hsm a pt @ ap g (gluel a))
  (Hgluer : forall b, ap f (gluer b) @ Hr = Hsm pt b @ ap g (gluer b))
  : f == g.
Proof.
  snapply (Smash_ind Hsm Hl Hr).
  - intros a.
    transport_paths FlFr.
    exact (Hgluel a).
  - intros b.
    transport_paths FlFr.
    exact (Hgluer b).
Defined. (* data: a map, a homotopy or a path, computed with *)

(** A version of [Smash_ind] specifically for proving that the composition of two functions is the identity map. *)
Definition Smash_ind_FFlr {A B : pType} {P : Type}
  (f : Smash A B -> P) (g : P -> Smash A B)
  (Hsm : forall a b, g (f (sm a b)) = sm a b)
  (Hl : g (f auxl) = auxl) (Hr : g (f auxr) = auxr)
  (Hgluel : forall a, ap g (ap f (gluel a)) @ Hl = Hsm a pt @ gluel a)
  (Hgluer : forall b, ap g (ap f (gluer b)) @ Hr = Hsm pt b @ gluer b)
  : g o f == idmap.
Proof.
  snapply (Smash_ind Hsm Hl Hr).
  - intros a; cbn beta.
    transport_paths FFlr.
    exact (Hgluel a).
  - intros b; cbn beta.
    transport_paths FFlr.
    exact (Hgluer b).
Defined. (* data: a map, a homotopy or a path, computed with *)

(** * 2. Functoriality *)

Definition functor_smash {A B X Y : pType} (f : A ->* X) (g : B ->* Y)
  : Smash A B ->* Smash X Y.
Proof.
  srapply Build_pMap.
  - snapply (Smash_rec (fun a b => sm (f a) (g b)) auxl auxr).
    + intro a; cbn beta.
      rhs_V napply (gluel (f a)).
      exact (ap011 _ 1 (point_eq g)).
    + intro b; cbn beta.
      rhs_V napply (gluer (g b)).
      exact (ap011 _ (point_eq f) 1).
  - exact (ap011 _ (point_eq f) (point_eq g)).
Defined. (* data: a map, a homotopy or a path, computed with *)

Example functor_smash_sm {A B X Y : pType} (f : A ->* X) (g : B ->* Y)
  (a : A) (b : B)
  : functor_smash f g (sm a b) = sm (f a) (g b)
  := idpath.

Definition functor_smash_idmap (X Y : pType)
  : functor_smash (@pmap_idmap X) (@pmap_idmap Y) $== pmap_idmap.
Proof.
  snapply Build_pHomotopy.
  { snapply Smash_ind_FlFr.
    1-3: reflexivity.
    - intros x.
      apply equiv_p1_1q.
      rhs napply ap_idmap.
      lhs napply Smash_rec_beta_gluel.
      apply concat_1p.
    - intros y.
      apply equiv_p1_1q.
      rhs napply ap_idmap.
      lhs napply Smash_rec_beta_gluer.
      apply concat_1p. }
  reflexivity.
Defined. (* data: a map, a homotopy or a path, computed with *)

Definition functor_smash_compose {X Y A B C D : pType}
  (f : X ->* A) (g : Y ->* B) (h : A ->* C) (k : B ->* D)
  : functor_smash (h o* f) (k o* g) $== functor_smash h k o* functor_smash f g.
Proof.
  pointed_reduce.
  snapply Build_pHomotopy.
  { snapply Smash_ind_FlFr.
    1-3: reflexivity.
    - intros x.
      apply equiv_p1_1q.
      lhs napply Smash_rec_beta_gluel.
      symmetry.
      lhs napply (ap_compose (functor_smash _ _) _ (gluel x)).
      lhs napply ap.
      2: napply Smash_rec_beta_gluel.
      lhs napply Smash_rec_beta_gluel.
      apply concat_1p.
    - intros y.
      apply equiv_p1_1q.
      lhs napply Smash_rec_beta_gluer.
      symmetry.
      lhs napply (ap_compose (functor_smash _ _) _ (gluer y)).
      lhs napply ap.
      2: napply Smash_rec_beta_gluer.
      lhs napply Smash_rec_beta_gluer.
      apply concat_1p. }
  reflexivity.
Defined. (* data: a map, a homotopy or a path, computed with *)

Definition functor_smash_homotopic {X Y A B : pType}
  {f h : X ->* A} {g k : Y ->* B}
  (p : f ==* h) (q : g ==* k)
  : functor_smash f g $== functor_smash h k.
Proof.
  pointed_reduce.
  snapply Build_pHomotopy.
  { snapply Smash_ind_FlFr.
    1: exact (fun x y => ap011 _ (p x) (q y)).
    1,2: reflexivity.
    - intros x.
      lhs napply concat_p1.
      lhs napply Smash_rec_beta_gluel.
      rhs napply whiskerL.
      2: napply Smash_rec_beta_gluel.
      simpl; induction (p x); simpl.
      rhs_V napply concat_pp_p.
      apply whiskerR.
      napply ap_pp.
    - intros y.
      lhs napply concat_p1.
      lhs napply Smash_rec_beta_gluer.
      rhs napply whiskerL.
      2: napply Smash_rec_beta_gluer.
      simpl; induction (q y); simpl.
      rhs_V napply concat_pp_p.
      apply whiskerR.
      exact (ap011_pp _ _ _ 1 1). }
  exact (ap022 _ (concat_p1 (p pt))^ (concat_p1 (q pt))^ @ (concat_p1 _)^).
Defined. (* data: a map, a homotopy or a path, computed with *)

(** * 3. The smash product as a bifunctor *)

Global Instance is0functor_smash_uncurried : Is0Functor (uncurry Smash)
  := fun '(X, Y) '(A, B) '(f, g) => functor_smash f g.

Global Instance is0bifunctor_smash : Is0Bifunctor Smash
  := Build_Is0Bifunctor' Smash.

Example fmap11_smash_sm {A B X Y : pType} (f : A ->* X) (g : B ->* Y)
  (a : A) (b : B)
  : fmap11 Smash (a0 := A) (b0 := B) f g (sm a b) = sm (f a) (g b)
  := idpath.

Global Instance is1functor_smash_uncurried : Is1Functor (uncurry Smash).
Proof.
  snapply Build_Is1Functor.
  - intros [X Y] [A B] [f g] [h i] [p q].
    exact (functor_smash_homotopic p q).
  - intros [X Y].
    exact (functor_smash_idmap X Y).
  - intros [X Y] [A B] [C D] [f g] [h i].
    exact (functor_smash_compose f g h i).
Defined. (* data: a wild-category structure or cell *)

Global Instance is1bifunctor_smash : Is1Bifunctor Smash
  := Build_Is1Bifunctor' Smash.
