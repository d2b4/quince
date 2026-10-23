(** Symmetry of the smash product. The swap
    [pswap X Y : Smash X Y ->* Smash Y X], [sm x y |-> sm y x], is its
    own inverse ([pswap_pswap]), so a pointed equivalence
    ([pequiv_pswap]), and it is natural in both variables
    ([pswap_natural]).

    Adapted from Coq-HoTT (commit fd312335), module Homotopy.Smash
    (lines 373-439); the Coq-HoTT contributors. The module is outside
    the closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here, with upstream's proofs, onto Categories' wild
    categories and [WildPType]'s instances for pointed types. Maps are
    typed [->*] and composed by [o*], so that the kernel's
    [pointed_reduce] sees them.

    Layer: SyntheticHomotopy.
    Dependencies: Quince Categories Category, WildCore, WildEquiv,
    WildPType, WildPTypeEquiv; SyntheticHomotopy Smash, SmashFunctor;
    HoTT Basics, Types, Colimits.Pushout, Pointed.Core.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Pushout Pointed.Core.
From Quince.Categories Require Import Category WildCore WildEquiv
  WildPType WildPTypeEquiv.
From Quince.SyntheticHomotopy Require Import Smash SmashFunctor.

Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope wild_scope.

(** * The swap *)

Definition pswap (X Y : pType) : Smash X Y ->* Smash Y X
  := Build_pMap (Smash_rec (flip sm) auxr auxl gluer gluel) 1.

Example pswap_sm (X Y : pType) (x : X) (y : Y)
  : pswap X Y (sm x y) = sm y x
  := idpath.

Definition pswap_pswap {X Y : pType}
  : pswap X Y o* pswap Y X $== pmap_idmap.
Proof.
  snapply Build_pHomotopy.
  - snapply Smash_ind_FFlr.
    1-3: reflexivity.
    + intros y.
      apply equiv_p1_1q.
      lhs napply ap.
      1: apply Smash_rec_beta_gluel.
      napply Smash_rec_beta_gluer.
    + intros x.
      apply equiv_p1_1q.
      lhs napply ap.
      1: apply Smash_rec_beta_gluer.
      napply Smash_rec_beta_gluel.
  - reflexivity.
Defined. (* data: a map, a homotopy or a path, computed with *)

Definition pequiv_pswap {X Y : pType} : Smash X Y $<~> Smash Y X.
Proof.
  snapply cate_adjointify.
  1,2: exact (pswap _ _).
  1,2: exact pswap_pswap.
Defined. (* data: a map, a homotopy or a path, computed with *)

Definition pswap_natural {A B X Y : pType} (f : A ->* X) (g : B ->* Y)
  : pswap X Y o* functor_smash f g $== functor_smash g f o* pswap A B.
Proof.
  pointed_reduce.
  snapply Build_pHomotopy.
  - snapply Smash_ind_FlFr.
    1-3: reflexivity.
    + intros a.
      apply equiv_p1_1q.
      rhs napply (ap_compose (pswap _ _) _ (gluel a)).
      rhs napply ap.
      2: apply Smash_rec_beta_gluel.
      rhs napply Smash_rec_beta_gluer.
      lhs napply (ap_compose (functor_smash _ _) (pswap _ _) (gluel a)).
      lhs napply ap.
      1: apply Smash_rec_beta_gluel.
      simpl.
      lhs napply ap.
      1: apply concat_1p.
      rhs napply concat_1p.
      napply Smash_rec_beta_gluel.
    + intros b.
      apply equiv_p1_1q.
      rhs napply (ap_compose (pswap _ _) (functor_smash _ _) (gluer b)).
      rhs napply ap.
      2: apply Smash_rec_beta_gluer.
      rhs napply Smash_rec_beta_gluel.
      lhs napply (ap_compose (functor_smash _ _) (pswap _ _) (gluer b)).
      lhs napply ap.
      1: apply Smash_rec_beta_gluer.
      lhs napply ap.
      1: apply concat_1p.
      rhs napply concat_1p.
      napply Smash_rec_beta_gluer.
  - reflexivity.
Defined. (* data: a map, a homotopy or a path, computed with *)
