(** The fibres of the subobject fibration. An object of the fibre of
    [sub_proj] over [I] ([Logic/FibredPreorder]'s [FibreOver]) is a
    pair [(I', S)] with a path [I' = I]; [sub_fib_val] transports [S]
    to a subobject of [I], and [sub_fib_mk] goes back. The fibre order
    is the subobject order ([sub_fib_le_iff]), and reindexing along the
    cleaving [sub_cleaving] is pulling back ([sub_fib_val_rx],
    [sub_fib_rx_val]); the projection has preordered fibres
    ([sub_fibred_preorder]). Over a category with pullbacks and chosen
    binary products the subobject fibration has fibred finite meets
    ([sub_fib_top], [sub_fib_meet]) and equality satisfying Frobenius:
    [Eq] is the composite with the monic contraction [δ]
    ([sub_fib_eq]), left adjoint to [δ^*] ([sub_fib_eq_adj]), stable
    along [s × 1] because the square of [δ] over [s × 1] is a pullback
    ([hd_diag_ispullback], [sub_fib_eq_bc]), with Frobenius
    ([sub_fib_eq_frob]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), the proof of Theorem 4.4.4, p. 258: "the
    fibration [Sub(B) → B] already has fibred finite products and
    equality satisfying Frobenius", with equality as in Definition
    3.4.1, pp. 190-191, and its left adjoint along a monic as in
    Observation 4.4.1. Jacobs's base has finite limits; here it has
    pullbacks and chosen binary products, and no terminal object is
    needed for these. Subobjects are not quotiented
    ([Logic/SubobjectFibration]).

    Contents:
    1. The fibres as subobjects
    2. Fibred finite meets
    3. Equality
    4. Examples

    Layer: Logic.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category Functor MonicEpi BinProduct Equalizer
  CartesianMorphism Fibration.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectExists SubobjectMonic
  SubobjectFibration RegularCoproducts Hyperdoctrine FibredPreorder.

Local Open Scope hierarchy_scope.

(** * 1. The fibres as subobjects *)

Section Fibres.

  Context {C : PreCategory} (PB : Pullbacks C).

  Local Notation F := (FibreOver (sub_proj C)).
  Local Notation rx := (fpo_rx (sub_cleaving PB)).

  Definition sub_fib_val {I : C} (x : F I) : Subobject I := transport Subobject x.2 x.1.2.

  Definition sub_fib_mk {I : C} (S : Subobject I) : F I := ((I; S); idpath).

  Lemma sub_fibred_preorder : IsFibredPreorder (sub_proj C).
  Proof.
    intros e e' u. apply hprop_allpath. intros [m r] [n r'].
    apply path_sigma_hprop. apply path_sub_total_hom. exact (r @ r'^).
  Qed.

  Lemma sub_fib_le_iff {I : C} (x y : F I) : x ≤ y <-> sub_fib_val x ≤ sub_fib_val y.
  Proof.
    destruct x as [[a S] q], y as [[b T] r]. cbn in q, r. destruct r, q. cbn. split.
    - intros K. strip_truncations. destruct K as [m p].
      exact (sub_le_of_vertical m (p @ id_left _ @ id_left _)).
    - intros st. apply tr. exact (sub_vertical st; (id_left _ @ id_left _)^).
  Qed.

  Lemma sub_fib_val_rx {I J : C} (u : hom I J) (y : F J)
    : sub_fib_val (rx u y) ≤ sub_pull PB u (sub_fib_val y).
  Proof.
    destruct y as [[b T] r]. cbn in r. destruct r.
    exact (sub_pull_path_le PB (id_right u) T).
  Qed.

  Lemma sub_fib_rx_val {I J : C} (u : hom I J) (y : F J)
    : sub_pull PB u (sub_fib_val y) ≤ sub_fib_val (rx u y).
  Proof.
    destruct y as [[b T] r]. cbn in r. destruct r.
    exact (sub_pull_path_le PB (id_right u)^ T).
  Qed.

  Lemma sub_fib_le_rx_iff {I J : C} (u : hom I J) (x : F I) (y : F J)
    : x ≤ rx u y <-> sub_fib_val x ≤ sub_pull PB u (sub_fib_val y).
  Proof.
    split.
    - intros K. exact (sub_le_trans (fst (sub_fib_le_iff _ _) K) (sub_fib_val_rx u y)).
    - intros K. exact (snd (sub_fib_le_iff _ _) (sub_le_trans K (sub_fib_rx_val u y))).
  Qed.

  Lemma sub_fib_rx_le_iff {I J : C} (u : hom I J) (y : F J) (x : F I)
    : rx u y ≤ x <-> sub_pull PB u (sub_fib_val y) ≤ sub_fib_val x.
  Proof.
    split.
    - intros K. exact (sub_le_trans (sub_fib_rx_val u y) (fst (sub_fib_le_iff _ _) K)).
    - intros K. exact (snd (sub_fib_le_iff _ _) (sub_le_trans (sub_fib_val_rx u y) K)).
  Qed.

  (** * 2. Fibred finite meets *)

  Definition sub_fib_top (I : C) : F I := sub_fib_mk (sub_top I).

  Definition sub_fib_meet {I : C} (x y : F I) : F I
    := sub_fib_mk (sub_meet PB (sub_fib_val x) (sub_fib_val y)).

  Lemma sub_fib_top_le {I : C} (x : F I) : x ≤ sub_fib_top I.
  Proof. apply (snd (sub_fib_le_iff _ _)). exact (sub_le_top _). Qed.

  Lemma sub_fib_rx_top {I J : C} (u : hom I J) : sub_fib_top I ≤ rx u (sub_fib_top J).
  Proof. apply (snd (sub_fib_le_rx_iff _ _ _)). exact (sub_pull_top PB u). Qed.

  Lemma sub_fib_meet_l {I : C} (x y : F I) : sub_fib_meet x y ≤ x.
  Proof. apply (snd (sub_fib_le_iff _ _)). exact (sub_meet_l PB _ _). Qed.

  Lemma sub_fib_meet_r {I : C} (x y : F I) : sub_fib_meet x y ≤ y.
  Proof. apply (snd (sub_fib_le_iff _ _)). exact (sub_meet_r PB _ _). Qed.

  Lemma sub_fib_meet_intro {I : C} (x y w : F I) : w ≤ x -> w ≤ y -> w ≤ sub_fib_meet x y.
  Proof.
    intros K L. apply (snd (sub_fib_le_iff _ _)).
    exact (sub_meet_glb PB (fst (sub_fib_le_iff _ _) K) (fst (sub_fib_le_iff _ _) L)).
  Qed.

  Lemma sub_fib_rx_meet {I J : C} (u : hom I J) (x y : F J)
    : sub_fib_meet (rx u x) (rx u y) ≤ rx u (sub_fib_meet x y).
  Proof.
    apply (snd (sub_fib_le_rx_iff _ _ _)). cbn.
    refine (sub_le_trans (sub_meet_mono PB (sub_fib_val_rx u x) (sub_fib_val_rx u y)) _).
    exact (snd (sub_pull_meet PB u _ _)).
  Qed.

End Fibres.

(** * 3. Equality *)

Section Equality.

  Context {C : PreCategory} (PB : Pullbacks C) (BP : forall a b : C, BinProduct a b).

  Local Notation F := (FibreOver (sub_proj C)).
  Local Notation rx := (fpo_rx (sub_cleaving PB)).
  Local Notation prod := (hd_prod BP).

  Lemma ismonic_hd_diag (a b : C) : IsMonic (hd_diag BP a b).
  Proof.
    apply (ismonic_cancel _ (hd_pr1 BP)).
    unfold hd_diag. rewrite bp_pair_pr1. exact (ismonic_id _).
  Qed.

  Lemma hd_diag_pr1 (x y : C) : cat_comp (hd_diag BP x y) (hd_pr1 BP) = cat_id _.
  Proof. exact (bp_pair_pr1 _ _ _). Qed.

  Lemma hd_diag_pr2 (x y : C) : cat_comp (hd_diag BP x y) (hd_pr2 BP) = hd_pr2 BP.
  Proof. exact (bp_pair_pr2 _ _ _). Qed.

  (** A cone [(h, k)] over the square of [δ] over [s × 1] factors
      through [h ∘ π₁]. *)
  Lemma hd_diag_cone {c a d : C} (b : C) (s : hom c a) (h : hom d (prod (prod c b) b))
    (k : hom d (prod a b))
    (e : cat_comp h (hd_times BP b (hd_times BP b s)) = cat_comp k (hd_diag BP a b))
    : (cat_comp (cat_comp h (hd_pr1 BP)) (hd_times BP b s) = k)
      * (cat_comp (cat_comp h (hd_pr1 BP)) (hd_diag BP c b) = h).
  Proof.
    assert (e2 : cat_comp (cat_comp h (hd_pr1 BP)) (hd_times BP b s) = k).
    { refine (assoc' _ _ _ @ ap (cat_comp h) (hd_times_pr1 BP b _)^ @ assoc _ _ _ @ _).
      exact (ap (fun w => cat_comp w _) e @ assoc' _ _ _ @ ap (cat_comp k) (hd_diag_pr1 a b)
             @ id_right _). }
    refine (e2, _). apply (bp_unique (BP _ _)).
    - exact (assoc' _ _ _ @ ap (cat_comp _) (hd_diag_pr1 c b) @ id_right _).
    - refine (assoc' _ _ _ @ ap (cat_comp _) (hd_diag_pr2 c b) @ _).
      refine (ap (cat_comp _) (hd_times_pr2 BP b s)^ @ assoc _ _ _
              @ ap (fun w => cat_comp w _) e2 @ _).
      refine (_ @ ap (cat_comp h) (hd_times_pr2 BP b _)).
      refine (_ @ assoc' _ _ _).
      exact (ap (cat_comp k) (hd_diag_pr2 a b)^ @ assoc _ _ _ @ ap (fun w => cat_comp w _) e^).
  Qed.

  (** So the square is a pullback, Jacobs's [δ] being a section of
      [π₁]. *)
  Lemma hd_diag_ispullback {c a : C} (b : C) (s : hom c a)
    : IsPullback (hd_times BP b (hd_times BP b s)) (hd_diag BP a b) (hd_diag BP c b)
        (hd_times BP b s).
  Proof.
    split; [exact (hd_diag_times BP b s)^ |].
    intros d h k e. destruct (hd_diag_cone b s h k e) as [e2 e1].
    apply (Build_Contr _ (cat_comp h (hd_pr1 BP); (e1, e2))).
    intros [u [p q]]. apply path_sigma_hprop. cbn.
    exact (ap (fun w => cat_comp w _) p^ @ assoc' _ _ _ @ ap (cat_comp u) (hd_diag_pr1 c b)
           @ id_right _).
  Qed.

  Definition sub_fib_eq {a b : C} (x : F (prod a b)) : F (prod (prod a b) b)
    := sub_fib_mk (sub_postcomp (hd_diag BP a b) (ismonic_hd_diag a b) (sub_fib_val x)).

  Lemma sub_fib_eq_adj {a b : C} (x : F (prod a b)) (y : F (prod (prod a b) b))
    : sub_fib_eq x ≤ y <-> x ≤ rx (hd_diag BP a b) y.
  Proof.
    refine (iff_compose (sub_fib_le_iff _ _) _).
    refine (iff_compose (sub_postcomp_adj PB _ _ _ _) _).
    exact (iff_inverse (sub_fib_le_rx_iff PB _ _ _)).
  Qed.

  Lemma sub_fib_eq_bc {c a b : C} (s : hom c a) (x : F (prod a b))
    : rx (hd_times BP b (hd_times BP b s)) (sub_fib_eq x) ≤ sub_fib_eq (rx (hd_times BP b s) x).
  Proof.
    apply (snd (sub_fib_rx_le_iff PB _ _ _)). cbn.
    refine (sub_le_trans (sub_postcomp_bc_ge PB (hd_diag_ispullback b s) _ _) _).
    exact (sub_postcomp_mono _ _ (sub_fib_rx_val PB _ x)).
  Qed.

  Lemma sub_fib_eq_frob {a b : C} (x : F (prod a b)) (y : F (prod (prod a b) b))
    : sub_fib_meet PB y (sub_fib_eq x) ≤ sub_fib_eq (sub_fib_meet PB (rx (hd_diag BP a b) y) x).
  Proof.
    apply (snd (sub_fib_le_iff _ _)). cbn.
    refine (sub_le_trans (sub_postcomp_frobenius_ge PB _ _ _ _) _).
    apply sub_postcomp_mono. apply sub_meet_mono.
    - exact (sub_fib_rx_val PB _ y).
    - exact (sub_le_refl _).
  Qed.

End Equality.

(** * 4. Examples *)

Example sub_fib_val_mk {C : PreCategory} {I : C} (S : Subobject I)
  : sub_fib_val (sub_fib_mk S) = S := idpath.

Example sub_fib_meet_unfold {C : PreCategory} (PB : Pullbacks C) {I : C} (S T : Subobject I)
  : sub_fib_val (sub_fib_meet PB (sub_fib_mk S) (sub_fib_mk T)) = sub_meet PB S T := idpath.

Example sub_fib_rx_unfold {C : PreCategory} (PB : Pullbacks C) {I J : C} (u : hom I J)
  (T : Subobject J)
  : sub_fib_val (fpo_rx (sub_cleaving PB) u (sub_fib_mk T))
    = sub_pull PB (cat_comp u (cat_id J)) T := idpath.
