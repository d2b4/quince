(** Quantification along monics, without images. For a monic
    [m : a -> c], composing with [m] ([sub_postcomp] of
    [Logic/SubobjectExists], written [∐_m]) is left adjoint to
    substitution [m^*]: [∐_m K ≤ T] exactly when [K ≤ m^*T]
    ([sub_postcomp_adj]). Its unit is an equivalence, [m^*∐_m K] being
    [K] again ([sub_pull_postcomp]). For every pullback square of [m]
    along [u : j -> c], with [n : y -> j] and [v : y -> a], the
    Beck-Chevalley condition [∐_n v^*K ≃ u^*∐_m K] holds
    ([sub_postcomp_beck_chevalley]), and so does Frobenius,
    [∐_m (m^*T ∧ K) ≃ T ∧ ∐_m K] ([sub_postcomp_frobenius]); each
    equivalence is a pair of inequalities in the preorder of
    subobjects. Only chosen pullbacks are used, no images.
    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Observation 4.4.1, pp. 256-257: "if m: X ↣ I is a
    mono, then composition with m forms a left adjoint ∐_m to reindexing
    m^* along m", the canonical "∐_n v^* ⇒ u^* ∐_m is an isomorphism"
    for every pullback square with [n] and [m] monic, and Frobenius
    "∐_m(m^*(n) ∧ k) ≅ n ∧ ∐_m(k)". Jacobs derives both from the
    Pullback Lemma; the proofs here are direct. Differences: the
    subobjects are not quotiented, so "isomorphism" is mutual [≤];
    the square is any [IsPullback], and [n]'s monicity, which Jacobs
    draws, is not assumed, since [sub_postcomp] takes it from
    [ismonic_pullback].

    Contents:
    1. Composition with a monic left adjoint to substitution
    2. Beck-Chevalley
    3. Frobenius

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Notations.
From Quince.Categories Require Import Category MonicEpi Equalizer LimitMonic.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectExists.
Local Open Scope hierarchy_scope.

(** * 1. Composition with a monic left adjoint to substitution *)

Section Adjunction.

  Context {C : PreCategory} (PB : Pullbacks C) {a c : C} (m : hom a c) (mm : IsMonic m).

  Lemma sub_postcomp_mono {K K' : Subobject a}
    : K ≤ K' -> sub_postcomp m mm K ≤ sub_postcomp m mm K'.
  Proof.
    intros [k p]. exists k.
    exact (assoc _ _ _ @ ap (fun z : hom _ a => cat_comp z m) p).
  Qed.

  Lemma sub_postcomp_adj (K : Subobject a) (T : Subobject c)
    : sub_postcomp m mm K ≤ T <-> K ≤ sub_pull PB m T.
  Proof.
    split.
    - intros [k p]. exact (sub_le_pull PB m k p^).
    - intros u. destruct (sub_pull_factor PB m u) as [k p]. exact (k; p^).
  Qed.

  Lemma sub_postcomp_unit (K : Subobject a) : K ≤ sub_pull PB m (sub_postcomp m mm K).
  Proof.
    exact (fst (sub_postcomp_adj K _) (sub_le_refl _)).
  Qed.

  Lemma sub_postcomp_counit (T : Subobject c) : sub_postcomp m mm (sub_pull PB m T) ≤ T.
  Proof.
    exact (snd (sub_postcomp_adj _ T) (sub_le_refl _)).
  Qed.

  (** The unit is an equivalence: [m^*∐_m K ≤ K], since [m] is monic. *)
  Lemma sub_pull_postcomp (K : Subobject a) : sub_pull PB m (sub_postcomp m mm K) ≤ K.
  Proof.
    pose (P := PB _ _ _ m (sub_mor (sub_postcomp m mm K))).
    exists (pb_pr2 P).
    exact (mm _ _ _ (assoc' _ _ _ @ (pb_square P)^)).
  Qed.

  (** A subobject of [c] factoring through [m] is [∐_m] of its
      pullback along [m]. *)
  Lemma sub_le_postcomp_pull (U : Subobject c)
    : U ≤ sub_postcomp m mm (sub_top a) -> U ≤ sub_postcomp m mm (sub_pull PB m U).
  Proof.
    intros [k p]. cbn in k, p.
    pose (P := PB _ _ _ m (sub_mor U)).
    assert (q : cat_comp k m = cat_comp (cat_id _) (sub_mor U)).
    { exact (ap (cat_comp k) (id_left m)^ @ p @ (id_left _)^). }
    exists (pb_lift P k (cat_id _) q).
    exact (assoc _ _ _ @ ap (fun z : hom _ a => cat_comp z m) (pb_lift_pr1 P _ _ _)
             @ q @ id_left _).
  Qed.

End Adjunction.

(** * 2. Beck-Chevalley *)

Section BeckChevalley.

  Context {C : PreCategory} (PB : Pullbacks C) {y j a c : C}
    {u : hom j c} {m : hom a c} {n : hom y j} {v : hom y a}
    (sq : IsPullback u m n v) (mm : IsMonic m).

  Let mn : IsMonic n := ismonic_pullback sq mm.
  Let Q : PullbackOf u m := Build_PullbackOf y n v sq.

  Lemma sub_postcomp_bc_le (K : Subobject a)
    : sub_postcomp n mn (sub_pull PB v K) ≤ sub_pull PB u (sub_postcomp m mm K).
  Proof.
    pose (P := PB _ _ _ v (sub_mor K)).
    refine (sub_le_pull PB u (S := sub_postcomp m mm K)
              (U := sub_postcomp n mn (sub_pull PB v K)) (pb_pr2 P) _).
    exact (assoc' _ _ _ @ ap (cat_comp (pb_pr1 P)) (fst sq) @ assoc _ _ _
             @ ap (fun z : hom _ a => cat_comp z m) (pb_square P) @ assoc' _ _ _).
  Qed.

  Lemma sub_postcomp_bc_ge (K : Subobject a)
    : sub_pull PB u (sub_postcomp m mm K) ≤ sub_postcomp n mn (sub_pull PB v K).
  Proof.
    pose (R := PB _ _ _ u (sub_mor (sub_postcomp m mm K))).
    pose (z := pb_lift Q (pb_pr1 R) (cat_comp (pb_pr2 R) (sub_mor K))
                 (pb_square R @ assoc _ _ _)).
    pose (P := PB _ _ _ v (sub_mor K)).
    exists (pb_lift P z (pb_pr2 R) (pb_lift_pr2 Q _ _ _)).
    exact (assoc _ _ _ @ ap (fun w => cat_comp w n) (pb_lift_pr1 P _ _ _)
             @ pb_lift_pr1 Q _ _ _).
  Qed.

  Theorem sub_postcomp_beck_chevalley (K : Subobject a)
    : (sub_postcomp n mn (sub_pull PB v K) ≤ sub_pull PB u (sub_postcomp m mm K))
      * (sub_pull PB u (sub_postcomp m mm K) ≤ sub_postcomp n mn (sub_pull PB v K)).
  Proof.
    exact (sub_postcomp_bc_le K, sub_postcomp_bc_ge K).
  Qed.

End BeckChevalley.

(** * 3. Frobenius *)

Section Frobenius.

  Context {C : PreCategory} (PB : Pullbacks C) {a c : C} (m : hom a c) (mm : IsMonic m).

  Lemma sub_postcomp_frobenius_le (T : Subobject c) (K : Subobject a)
    : sub_postcomp m mm (sub_meet PB (sub_pull PB m T) K)
      ≤ sub_meet PB T (sub_postcomp m mm K).
  Proof.
    apply sub_meet_glb.
    - exact (snd (sub_postcomp_adj PB m mm _ T) (sub_meet_l PB _ _)).
    - exact (sub_postcomp_mono m mm (sub_meet_r PB _ _)).
  Qed.

  Lemma sub_postcomp_frobenius_ge (T : Subobject c) (K : Subobject a)
    : sub_meet PB T (sub_postcomp m mm K)
      ≤ sub_postcomp m mm (sub_meet PB (sub_pull PB m T) K).
  Proof.
    pose (U := sub_meet PB T (sub_postcomp m mm K)).
    refine (sub_le_trans (sub_le_postcomp_pull PB m mm U _) _).
    - exact (sub_le_trans (sub_meet_r PB _ _)
               (sub_postcomp_mono m mm (sub_le_top K))).
    - apply sub_postcomp_mono, sub_meet_glb.
      + exact (sub_pull_mono PB m (sub_meet_l PB _ _)).
      + exact (sub_le_trans (sub_pull_mono PB m (sub_meet_r PB _ _))
                 (sub_pull_postcomp PB m mm K)).
  Qed.

  Theorem sub_postcomp_frobenius (T : Subobject c) (K : Subobject a)
    : (sub_postcomp m mm (sub_meet PB (sub_pull PB m T) K)
         ≤ sub_meet PB T (sub_postcomp m mm K))
      * (sub_meet PB T (sub_postcomp m mm K)
           ≤ sub_postcomp m mm (sub_meet PB (sub_pull PB m T) K)).
  Proof.
    exact (sub_postcomp_frobenius_le T K, sub_postcomp_frobenius_ge T K).
  Qed.

End Frobenius.
