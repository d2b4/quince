(** Maps between kernel pairs. When the chosen pullbacks of regular epis
    are regular epis, any pullback square of a regular epi has an epi
    leg ([pullback_square_epi]): the chosen pullback factors through it.
    Over a commuting triangle [f · g = h], the kernel pair of [h] maps to
    the kernel pair of [g] ([kernel_pair_map]); this map is epi when [f]
    is a regular epi and regular epis are pullback-stable
    ([isepi_kernel_pair_map]), since it is the composite of two
    pullbacks of [f] (Borceux, Lemma 2.1.2, as upstream cites it).

    Translated from UniMath CategoryTheory.RegularAndExact.RegularCategory,
    section 3 ([kernel_pair_map], [is_pullback_sqr], [isEpi_kernel_pair_map]),
    by Niels van der Weide, into the Coq-HoTT foundation. Upstream's
    stability hypothesis covers every pullback square; here it covers
    the chosen pullbacks only, and [pullback_square_epi], original, carries
    it to the square upstream's proof builds.

    Contents:
    1. Pullback squares of regular epis
    2. The map between kernel pairs

    Layer: Logic.

    Provenance: UniMath; module
    UniMath.CategoryTheory.RegularAndExact.RegularCategory (section 3); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 520 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category MonicEpi Equalizer.
From Quince.Logic Require Import Subobject RegularEpi.

(** * 1. Pullback squares of regular epis *)

(** The chosen pullback of [e] along [w] factors through any pullback
    square of them, so its leg is epi when the chosen one is. *)
Lemma pullback_square_epi {C : PreCategory} (PB : Pullbacks C)
  (st : RegularEpiPullbackStable PB) {l i j P : C} {w : hom l j} {e : hom i j}
  {p1 : hom P l} {p2 : hom P i} (sq : IsPullback w e p1 p2) (R : IsRegularEpi e)
  : IsEpi p1.
Proof.
  pose (Q := PB _ _ _ w e).
  pose (c := @center _ (snd sq _ (pb_pr1 Q) (pb_pr2 Q) (pb_square Q))).
  apply (isepi_cancel c.1 p1).
  exact (transport IsEpi (fst c.2)^ (isepi_regular_epi (st _ _ _ w e R))).
Qed.

(** * 2. The map between kernel pairs *)

Section KernelPairMap.

  Context {C : PreCategory} (PB : Pullbacks C) {x y z : C} (f : hom x y) (g : hom y z)
    (h : hom x z) (p : cat_comp f g = h).

  Let Kgg := PB _ _ _ g g.
  Let Khh := PB _ _ _ h h.

  Local Lemma kernel_pair_map_eq
    : cat_comp (cat_comp (pb_pr1 Khh) f) g = cat_comp (cat_comp (pb_pr2 Khh) f) g.
  Proof.
    refine (assoc' _ _ _ @ ap (cat_comp (pb_pr1 Khh)) p @ pb_square Khh @ _).
    exact (ap (cat_comp (pb_pr2 Khh)) p^ @ assoc _ _ _).
  Qed.

  (** A pair identified by [h] is identified by [g] after [f]. *)
  Definition kernel_pair_map : hom (pb_ob Khh) (pb_ob Kgg)
    := pb_lift Kgg _ _ kernel_pair_map_eq.

  Definition kernel_pair_map_pr1
    : cat_comp kernel_pair_map (pb_pr1 Kgg) = cat_comp (pb_pr1 Khh) f
    := pb_lift_pr1 Kgg _ _ _.

  Definition kernel_pair_map_pr2
    : cat_comp kernel_pair_map (pb_pr2 Kgg) = cat_comp (pb_pr2 Khh) f
    := pb_lift_pr2 Kgg _ _ _.

  (** The pullbacks of [f] along the two projections of [g]'s kernel pair. *)
  Let Kl := PB _ _ _ (pb_pr1 Kgg) f.
  Let Kr := PB _ _ _ (pb_pr2 Kgg) f.

  Local Definition map_l : hom (pb_ob Khh) (pb_ob Kl)
    := pb_lift Kl kernel_pair_map (pb_pr1 Khh) kernel_pair_map_pr1.

  Local Definition map_r : hom (pb_ob Khh) (pb_ob Kr)
    := pb_lift Kr kernel_pair_map (pb_pr2 Khh) kernel_pair_map_pr2.

  Section Mediate.

    Context {d : C} (k1 : hom d (pb_ob Kl)) (k2 : hom d (pb_ob Kr))
      (r : cat_comp k1 (pb_pr1 Kl) = cat_comp k2 (pb_pr1 Kr)).

    (* Both sides are [k1 · pr1 Kl · pr1 Kgg · g], through [r] and the squares. *)
    Local Lemma mediate_eq
      : cat_comp (cat_comp k1 (pb_pr2 Kl)) h = cat_comp (cat_comp k2 (pb_pr2 Kr)) h.
    Proof.
      refine (ap (cat_comp _) p^ @ _ @ ap (cat_comp _) p).
      refine (assoc _ _ _ @ assoc4 _ _ _ _ @ _ @ (assoc4 _ _ _ _)^ @ assoc' _ _ _).
      refine (ap (fun t => cat_comp k1 (cat_comp t g)) (pb_square Kl)^ @ _
                @ ap (fun t => cat_comp k2 (cat_comp t g)) (pb_square Kr)).
      refine (ap (cat_comp k1) (assoc' _ _ _ @ ap (cat_comp _) (pb_square Kgg)) @ _).
      refine (assoc _ _ _ @ ap (fun t => cat_comp t _) r @ assoc' _ _ _ @ _).
      exact (ap (cat_comp k2) (assoc _ _ _)).
    Qed.

    Local Definition mediate : hom d (pb_ob Khh) := pb_lift Khh _ _ mediate_eq.

    Local Lemma mediate_kpm1
      : cat_comp mediate kernel_pair_map = cat_comp k1 (pb_pr1 Kl).
    Proof.
      apply (pb_hom_unique Kgg).
      - refine (assoc' _ _ _ @ ap (cat_comp _) kernel_pair_map_pr1 @ assoc _ _ _ @ _).
        refine (ap (fun t => cat_comp t f) (pb_lift_pr1 Khh _ _ mediate_eq) @ _).
        exact (assoc' _ _ _ @ ap (cat_comp k1) (pb_square Kl)^ @ assoc _ _ _).
      - refine (assoc' _ _ _ @ ap (cat_comp _) kernel_pair_map_pr2 @ assoc _ _ _ @ _).
        refine (ap (fun t => cat_comp t f) (pb_lift_pr2 Khh _ _ mediate_eq) @ _).
        refine (assoc' _ _ _ @ ap (cat_comp k2) (pb_square Kr)^ @ assoc _ _ _ @ _).
        exact (ap (fun t => cat_comp t _) r^).
    Qed.

    Local Lemma mediate_l : cat_comp mediate map_l = k1.
    Proof.
      apply (pb_hom_unique Kl).
      - refine (assoc' _ _ _ @ ap (cat_comp _) (pb_lift_pr1 Kl _ _ kernel_pair_map_pr1) @ _).
        exact mediate_kpm1.
      - refine (assoc' _ _ _ @ ap (cat_comp _) (pb_lift_pr2 Kl _ _ kernel_pair_map_pr1) @ _).
        exact (pb_lift_pr1 Khh _ _ mediate_eq).
    Qed.

    Local Lemma mediate_r : cat_comp mediate map_r = k2.
    Proof.
      apply (pb_hom_unique Kr).
      - refine (assoc' _ _ _ @ ap (cat_comp _) (pb_lift_pr1 Kr _ _ kernel_pair_map_pr2) @ _).
        exact (mediate_kpm1 @ r).
      - refine (assoc' _ _ _ @ ap (cat_comp _) (pb_lift_pr2 Kr _ _ kernel_pair_map_pr2) @ _).
        exact (pb_lift_pr2 Khh _ _ mediate_eq).
    Qed.

  End Mediate.

  (** The kernel pair of [h] is the pullback of the two pullbacks of [f]. *)
  Local Lemma ispullback_map_lr
    : IsPullback (pb_pr1 Kl) (pb_pr1 Kr) map_l map_r.
  Proof.
    split.
    - exact (pb_lift_pr1 Kl _ _ kernel_pair_map_pr1 @ (pb_lift_pr1 Kr _ _ kernel_pair_map_pr2)^).
    - intros d k1 k2 r.
      apply (Build_Contr _ (mediate k1 k2 r; (mediate_l k1 k2 r, mediate_r k1 k2 r))).
      intros [u [q1 q2]]. srapply path_sigma_hprop.
      apply (pb_hom_unique Khh).
      + refine (pb_lift_pr1 Khh _ _ (mediate_eq k1 k2 r) @ _).
        refine (ap (fun t => cat_comp t _) q1^ @ assoc' _ _ _ @ _).
        exact (ap (cat_comp u) (pb_lift_pr2 Kl _ _ kernel_pair_map_pr1)).
      + refine (pb_lift_pr2 Khh _ _ (mediate_eq k1 k2 r) @ _).
        refine (ap (fun t => cat_comp t _) q2^ @ assoc' _ _ _ @ _).
        exact (ap (cat_comp u) (pb_lift_pr2 Kr _ _ kernel_pair_map_pr2)).
  Qed.

  Lemma isepi_kernel_pair_map (st : RegularEpiPullbackStable PB) (R : IsRegularEpi f)
    : IsEpi kernel_pair_map.
  Proof.
    refine (transport IsEpi (pb_lift_pr1 Kl _ _ kernel_pair_map_pr1) _).
    apply isepi_comp.
    - exact (pullback_square_epi PB st ispullback_map_lr (st _ _ _ _ _ R)).
    - exact (isepi_regular_epi (st _ _ _ _ _ R)).
  Qed.

End KernelPairMap.

Example kernel_pair_map_pr1_example {C : PreCategory} (PB : Pullbacks C) {x y z : C}
  (f : hom x y) (g : hom y z) (h : hom x z) (p : cat_comp f g = h)
  : cat_comp (kernel_pair_map PB f g h p) (pb_pr1 (PB _ _ _ g g))
    = cat_comp (pb_pr1 (PB _ _ _ h h)) f
  := kernel_pair_map_pr1 PB f g h p.
