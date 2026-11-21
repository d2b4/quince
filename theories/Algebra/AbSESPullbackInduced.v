(** Maps induced on the fibres of pulling back. For [E : AbSES C B] and
    [Y : AbSES C A], [(a, b) ↦ (i a, (0, i b))] is a homomorphism
    [A × B -> E^* Y] into the pullback of [Y] along [E]'s projection.
    A morphism [Q] of the fibre of pulling back along any [f], between
    [(X, x)] and [(Y, y)], carries [y⁻¹] to [x⁻¹]. For a point
    [(Y; Q)] of the fibre of [cxfib'] over [(F; p)], the map
    [(a, b) ↦ Q⁻¹ (pr1 (p⁻¹ (a, b)))] is the first map.

    Re-proved from Coq-HoTT Algebra.AbSES.PullbackFiberSequence
    ([hfiber_cxfib'_induced_map], [abses_pullback_splits_induced_map'],
    [fmap_hfiber_abses_lemma], [induced_map_eq]). Differences: Coq-HoTT's
    local [hfiber_cxfib'_induced_map] is [hfiber_cxfib'_biprod_map]
    here, since [AbSESPullbackExact]'s map of that name goes out of the
    cokernel [F / B]; [induced_map_eq] is proved from
    [AbSESPullbackExact.hfiber_cxfib'_pr1] on the first component, and
    on the second from [Q] and [p] commuting with the projections, where
    Coq-HoTT applies [fmap_hfiber_abses_lemma].

    Contents:
    1. The map [A × B -> E^* Y]
    2. Morphisms of the fibre of pulling back
    3. The map of a point of the fibre of [cxfib']

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbSES.PullbackFiberSequence
    (`hfiber_cxfib'_induced_map`, `abses_pullback_splits_induced_map'`,
    `fmap_hfiber_abses_lemma`, `induced_map_eq`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 402 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.
From Quince.Categories Require Import Category WildCore.
From Quince.Algebra Require Import GroupHom Biproduct GroupPullback AbGroupPath AbSES AbSESWild
  AbSESPullback AbSESPullbackFunctor AbSESPullbackFiber AbSESPullbackFiberSeq AbSESPullbackExact.

Local Open Scope wild_scope.

(** * 1. The map [A × B -> E^* Y] *)

Section Splits.

  Context {A B C : AbGroup} (E : AbSES C B) (Y : AbSES C A).

  (** [b ↦ (0, i b)], over [0 = p (i b)]. *)
  Definition abses_pullback_splits_inr : B -> abses_pullback (abses_projection E) Y
    := grp_pullback_corec (abses_projection Y) (abses_projection E)
         (fun _ => abgroup_unit Y) (abses_inclusion E)
         (fun b => grouphom_unit _ @ (iscomplex_abses E b)^).

  Example abses_pullback_splits_inr_apply (b : B)
    : (abses_pullback_splits_inr b).1 = (abgroup_unit Y, abses_inclusion E b)
    := idpath.

  Global Instance isgrouphom_abses_pullback_splits_inr
    : IsGroupHom (abgroup_op B) (abgroup_op _) abses_pullback_splits_inr.
  Proof.
    unfold abses_pullback_splits_inr; rapply isgrouphom_grp_pullback_corec.
    constructor; intros; exact (monoid_unit_l _)^.
  Defined. (* data: a homomorphism, read by abses_pullback_splits_induced_map' *)

  Definition abses_pullback_splits_induced_map'
    : A * B -> abses_pullback (abses_projection E) Y
    := biprod_rec (opY := abgroup_op _)
         (abses_inclusion (abses_pullback (abses_projection E) Y))
         abses_pullback_splits_inr.

  Global Instance isgrouphom_abses_pullback_splits_induced_map'
    : IsGroupHom (abgroup_op (abses_split B A)) (abgroup_op _) abses_pullback_splits_induced_map'.
  Proof. unfold abses_pullback_splits_induced_map'; rapply isgrouphom_biprod_rec. Defined. (* data: a homomorphism, computed with *)

  Example abses_pullback_splits_induced_map'_apply (a : A) (b : B)
    : abses_pullback_splits_induced_map' (a, b)
      = abgroup_op _ (abses_inclusion (abses_pullback (abses_projection E) Y) a)
          (abses_pullback_splits_inr b)
    := idpath.

End Splits.

(** * 2. Morphisms of the fibre of pulling back *)

Lemma fmap_hfiber_abses_lemma `{Univalence} {A B B' : AbGroup} (f : B' -> B)
  `{!IsGroupHom (abgroup_op B') (abgroup_op B) f}
  (X Y : graph_hfiber (abses_pullback (A := A) f) (abses_split B' A))
  (Q : hfiber_abses_path X Y)
  : cat_comp (Y.2^$) (fmap (abses_pullback f) (Q.1^$)) $== X.2^$.
Proof.
  (** By induction on the path that [Q] is. *)
  generalize Q.
  equiv_intro ((equiv_hfiber_abses_pullback _ X Y)^-1%equiv) q; induction q; cbn.
  refine ((_ $@L (fmap2 (abses_pullback f) _ $@ fmap_id (abses_pullback f) _)) $@ cat_idr _).
  intro x; reflexivity.
Qed.

(** * 3. The map of a point of the fibre of [cxfib'] *)

Section Induced.

  Context `{Univalence} {A B C : AbGroup} (E : AbSES C B) (F : AbSES E A)
    (p : abses_pullback (abses_inclusion E) F $-> abses_split B A).

  (** [(a, b) ↦ Q⁻¹ (pr1 (p⁻¹ (a, b)))]. *)
  Definition hfiber_cxfib'_biprod_map (Y : hfiber_cxfib' E F p)
    : A * B -> abses_pullback (abses_projection E) Y.1
    := (Y.2.1^$).1 o grp_pullback_pr1 _ _ o (p^$).1.

  Example hfiber_cxfib'_biprod_map_apply (Y : hfiber_cxfib' E F p) (x : A * B)
    : hfiber_cxfib'_biprod_map Y x = (Y.2.1^$).1 (grp_pullback_pr1 _ _ ((p^$).1 x))
    := idpath.

  Lemma induced_map_eq (Y : hfiber_cxfib' E F p)
    : hfiber_cxfib'_biprod_map Y == abses_pullback_splits_induced_map' E Y.1.
  Proof.
    intros [a b]; apply path_sigma_hprop; apply path_prod.
    - exact (hfiber_cxfib'_pr1 E F p Y a b @ (monoid_unit_r _)^).
    - (** [Q⁻¹] and [p⁻¹] commute with the projections to [E] and [B]. *)
      refine (_ @ (monoid_unit_l _)^).
      change ((p.1)^-1) with ((p^$).1).
      refine ((snd (Y.2.1^$).2 _)^ @ _).
      refine (grp_pullback_commsq _ _ _ @ _).
      exact (ap (abses_inclusion E) (snd (p^$).2 (a, b))^).
  Qed.

End Induced.
