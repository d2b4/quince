(** Restricting a map out of [TriJoin A B C] to its recursion data is a
    natural equivalence of 0-groupoids ([trijoin_rec_inv_natequiv]),
    from the 0-groupoid of maps [TriJoin A B C -> P] under homotopy; its
    inverse is [trijoin_rec]. So [trijoin_rec] carries paths of data to
    homotopies and is natural in the codomain ([trijoin_rec_nat]), all
    without function extensionality.

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.Join.TriJoin (lines 651-716); the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md) and imports Coq-HoTT's WildCat, above
    the kernel line, so it is re-proved here onto Quince's wild
    categories, with upstream's proofs, as JoinRecGpd is for the
    two-variable case. Upstream's [NatTrans] is [WildNatTrans].

    Contents:
    1. [trijoin_rec] as a natural equivalence of 0-groupoids

    Layer: SyntheticHomotopy.
    Dependencies: Quince Categories Category, WildCore, WildStrong,
    WildUniverse, WildEquiv, WildNatTrans, WildFunctorCat, WildEquivGpd,
    WildZeroGpd, WildYonedaZeroGpd, WildNatEquiv; SyntheticHomotopy
    TriJoinInd, TriJoinRec, TriJoinRecPath, TriJoinPrism,
    TriJoinRecGpd; HoTT Basics, Types.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildStrong WildUniverse
  WildEquiv WildNatTrans WildFunctorCat WildEquivGpd WildZeroGpd
  WildYonedaZeroGpd WildNatEquiv.
From Quince.SyntheticHomotopy Require Import TriJoinInd TriJoinRec
  TriJoinRecPath TriJoinPrism TriJoinRecGpd.

Local Open Scope path_scope.
Local Open Scope wild_scope.

(** * 1. [trijoin_rec] as a natural equivalence of 0-groupoids *)

(** By the Yoneda lemma, it follows from [TriJoinRecData] being a
    1-functor that given [TriJoinRecData] in [J], we get a map
    [(J -> P) $-> (TriJoinRecData A B C P)] of 0-groupoids which is
    natural in [P]. Below we specialize to the case where [J] is
    [TriJoin A B C] with the canonical [TriJoinRecData]. *)
Definition trijoin_nattrans_recdata {A B C J : Type}
  (f : TriJoinRecData A B C J)
  : WildNatTrans (opyon_0gpd J) (trijoinrecdata_0gpd_fun A B C).
Proof.
  snapply Build_WildNatTrans.
  1: rapply opyoneda_0gpd.
  2: exact _.
  exact f.
Defined. (* data: a natural transformation *)

(** Thus we get a map [(TriJoin A B C -> P) $-> (TriJoinRecData A B C P)]
    of 0-groupoids, natural in [P]. The underlying map is
    [trijoin_rec_inv]. *)
Definition trijoin_rec_inv_nattrans (A B C : Type)
  : WildNatTrans (opyon_0gpd (TriJoin A B C)) (trijoinrecdata_0gpd_fun A B C)
  := trijoin_nattrans_recdata (trijoinrecdata_trijoin A B C).

Example trijoin_rec_inv_nattrans_j2 {A B C P : Type}
  (f : TriJoin A B C -> P) (b : B)
  : j2 (trijoin_rec_inv_nattrans A B C P f) b = f (join2 b)
  := idpath.

(** This natural transformation is in fact a natural equivalence of
    0-groupoids. *)
Definition trijoin_rec_inv_natequiv (A B C : Type)
  : NatEquiv (opyon_0gpd (TriJoin A B C)) (trijoinrecdata_0gpd_fun A B C).
Proof.
  snapply Build_NatEquiv'.
  1: apply trijoin_rec_inv_nattrans.
  intro P.
  apply isequiv_0gpd_issurjinj.
  snapply Build_IsSurjInj.
  - intros f; cbn in f.
    exists (trijoin_rec f).
    apply trijoin_rec_beta.
  - exact (@isinj_trijoin_rec_inv A B C P).
Defined. (* data: an equivalence of 0-groupoids *)

(** It will be handy to name the inverse natural equivalence. *)
Definition trijoin_rec_natequiv (A B C : Type)
  := natequiv_inverse (trijoin_rec_inv_natequiv A B C).

(** [trijoin_rec_natequiv A B C P] is an equivalence of 0-groupoids
    whose underlying function is definitionally [trijoin_rec]. *)
Example trijoin_rec_natequiv_check (A B C P : Type)
  : equiv_fun_0gpd (trijoin_rec_natequiv A B C P) = @trijoin_rec A B C P
  := idpath.

(** It follows that [trijoin_rec A B C P] is a 0-functor. *)
Global Instance is0functor_trijoin_rec (A B C P : Type)
  : Is0Functor (B := hom (TriJoin A B C) P) (@trijoin_rec A B C P).
Proof.
  change (Is0Functor (equiv_fun_0gpd (trijoin_rec_natequiv A B C P))).
  exact _.
Defined. (* data: the action on paths of data *)

(** And that [trijoin_rec A B C] is natural. The [$==] in the statement
    is just [==], but we use wild notation so that we can invert and
    compose these with wild notation. *)
Definition trijoin_rec_nat (A B C : Type) {P Q : Type} (g : P -> Q)
  (f : TriJoinRecData A B C P)
  : (trijoin_rec (trijoinrecdata_fun g f) : hom (TriJoin A B C) Q)
      $== g o trijoin_rec f.
Proof.
  exact (isnat (trijoin_rec_natequiv A B C) g f).
Defined. (* data: a homotopy, composed by later proofs *)

(** It is also useful to record this. *)
Definition issect_trijoin_rec_inv {A B C P : Type} (f : TriJoin A B C -> P)
  : (trijoin_rec (trijoin_rec_inv f) : hom (TriJoin A B C) P) $== f
  := cate_issect (trijoin_rec_inv_natequiv A B C P) f.

(** This comes up a lot as well, and if you inline the proof, you get
    an ugly goal. *)
Definition moveR_trijoin_rec {A B C P : Type} {f : TriJoinRecData A B C P}
  {g : TriJoin A B C -> P}
  (p : f $== trijoin_rec_inv g)
  : trijoin_rec f == g.
Proof.
  exact (moveR_equiv_V_0gpd (trijoin_rec_inv_natequiv A B C P) p).
Defined. (* data: a homotopy, composed by later proofs *)
