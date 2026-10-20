(** Pullbacks in an abelian precategory, and covers. The pullback of
    [f : a -> c] and [g : b -> c] is the kernel of their difference
    [p1 · f - p2 · g] out of the direct sum [a ⊕ b], with the kernel
    arrow followed by the two projections; a commuting square over the
    cospan is a map into the direct sum on which the difference
    vanishes, and so factors through the kernel. When [f] is epi so is
    the difference, which is then a cokernel of its kernel, and the
    pullback's projection to [b] is epi. A cover of [b : d -> c] along
    [f] is an epi [E : Y -> d] with a lift [a : Y -> a] and
    [a · f = E · b]: the pullback gives one along every epi, and a
    morphism along which the identity has a cover is epi. Covers stand
    in for elements in the diagram chases of [FourLemma].

    Translated from UniMath CategoryTheory.AbelianPushoutPullback
    ([AbelianPullbackEpi2]) and CategoryTheory.PseudoElements
    ([PEq_isEpi]); the modules name no author; into the Coq-HoTT
    foundation. UniMath builds pullbacks from equalizers, which it
    builds from monics as kernels; here the direct sums of the additive
    structure give them at once, and covers replace the quotient of
    pseudo-elements by their equivalence.

    Contents:
    1. The pullback as a kernel
    2. The pullback of an epi is epi
    3. Covers

    Layer: Categories.
    Dependencies: Category, ZeroObject, MonicEpi, Kernel, Cokernel,
    Equalizer, Preadditive, PreadditiveKernel, DirectSum, Additive,
    Abelian; Hierarchy Operations, Notations, Monoid; HoTT Basics,
    Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Categories Require Import Category ZeroObject MonicEpi Kernel Cokernel Equalizer
  Preadditive PreadditiveKernel DirectSum Additive Abelian.

Section AbelianPullback.

  Context (A : Abelian).

  Local Notation Z := (ad_zero A).
  Local Notation padd := (pa_add A).
  Local Notation pzero := (pa_zero A).
  Local Notation pneg := (pa_neg A).
  Local Notation S a b := (ad_sum A a b).

  (** * 1. The pullback as a kernel *)

  Lemma ds_pair_copair {a b c d : A} (h : hom d a) (k : hom d b) (f : hom a c) (g : hom b c)
    : cat_comp (ds_pair (S a b) h k) (ds_copair (S a b) f g) = padd d c (cat_comp h f) (cat_comp k g).
  Proof.
    unfold ds_copair. rewrite comp_add_l, !assoc, ds_pair_pr1, ds_pair_pr2. reflexivity.
  Qed.

  Lemma comp_ds_copair {a b c d : A} (h : hom d (ds_ob (S a b))) (f : hom a c) (g : hom b c)
    : cat_comp h (ds_copair (S a b) f g)
      = padd d c (cat_comp (cat_comp h (ds_pr1 (S a b))) f) (cat_comp (cat_comp h (ds_pr2 (S a b))) g).
  Proof. unfold ds_copair. rewrite comp_add_l, !assoc. reflexivity. Qed.

  Context {a b c : A} (f : hom a c) (g : hom b c).

  Definition pb_diff : hom (ds_ob (S a b)) c := ds_copair (S a b) f (pneg b c g).

  Example pb_diff_in1 : cat_comp (ds_in1 (S a b)) pb_diff = f := in1_ds_copair (S a b) _ _.

  Local Notation K := (ab_ker A pb_diff).

  Definition pb_ob : A := ker_ob K.

  Definition pb_pr1 : hom pb_ob a := cat_comp (ker_arrow K) (ds_pr1 (S a b)).

  Definition pb_pr2 : hom pb_ob b := cat_comp (ker_arrow K) (ds_pr2 (S a b)).

  Example pb_pr1_unfold : pb_pr1 = cat_comp (ker_arrow K) (ds_pr1 (S a b)) := idpath.

  Example pb_pr2_unfold : pb_pr2 = cat_comp (ker_arrow K) (ds_pr2 (S a b)) := idpath.

  Lemma pb_comm : cat_comp pb_pr1 f = cat_comp pb_pr2 g.
  Proof.
    apply sub_zero_path. refine (_ @ ker_comp K @ zero_arrow_unit Z _ _). symmetry.
    exact (comp_ds_copair _ _ _ @ ap (padd _ _ _) (comp_neg_l _ _)).
  Qed.

  Theorem ispullback_pb : IsPullback f g pb_pr1 pb_pr2.
  Proof.
    split; [exact pb_comm |].
    intros d h k p.
    assert (v : cat_comp (ds_pair (S a b) h k) pb_diff = zero_arrow Z d c).
    { unfold pb_diff. rewrite ds_pair_copair, comp_neg_l, p, zero_arrow_unit. exact (group_inv_r _). }
    snrefine (Build_Contr _ (ker_in K _ v; (_, _)) _).
    - unfold pb_pr1. rewrite assoc, ker_beta. exact (ds_pair_pr1 _ _ _).
    - unfold pb_pr2. rewrite assoc, ker_beta. exact (ds_pair_pr2 _ _ _).
    - intros [u [r1 r2]]. apply path_sigma_hprop. symmetry. apply ker_unique.
      apply (ds_ext_to (S a b)).
      + rewrite ds_pair_pr1, <- assoc. exact r1.
      + rewrite ds_pair_pr2, <- assoc. exact r2.
  Qed.

  (** * 2. The pullback of an epi is epi *)

  Context (e : IsEpi f).

  Lemma isepi_pb_diff : IsEpi pb_diff.
  Proof.
    apply (snd (isepi_vanish pb_diff)). intros w t p. apply (fst (isepi_vanish f) e).
    refine (ap (fun x => cat_comp x t) (in1_ds_copair (S a b) f _)^ @ assoc' _ _ _ @ _).
    exact (ap (cat_comp _) p @ comp_zero_l _).
  Qed.

  Theorem isepi_pb_pr2 : IsEpi pb_pr2.
  Proof.
    pose (Q := epi_cokernel A pb_diff isepi_pb_diff).
    apply (snd (isepi_vanish pb_pr2)). intros w h p.
    assert (v : cat_comp (ker_arrow K) (cat_comp (ds_pr2 (S a b)) h) = zero_arrow Z _ w).
    { exact (assoc _ _ _ @ p @ (zero_arrow_unit Z _ _)^). }
    pose proof (coker_beta Q _ v) as r.
    change (cat_comp pb_diff (coker_out Q (cat_comp (ds_pr2 (S a b)) h) v)
            = cat_comp (ds_pr2 (S a b)) h) in r.
    assert (kz : coker_out Q _ v = pzero c w).
    { apply (fst (isepi_vanish f) e).
      refine (ap (fun x => cat_comp x _) (in1_ds_copair (S a b) f _)^ @ assoc' _ _ _ @ _).
      rewrite r, assoc, (ds_zero12 _ _ _ _ (ds_is (S a b))). exact (comp_zero_r _). }
    refine ((id_left h)^ @ ap (fun x => cat_comp x h) (ds_id2 _ _ _ _ (ds_is (S a b)))^ @ _).
    refine (assoc' _ _ _ @ ap (cat_comp _) r^ @ _).
    rewrite kz, comp_zero_l. exact (comp_zero_l _).
  Qed.

End AbelianPullback.

(** * 3. Covers *)

Record Cover {C : PreCategory} {x y d : C} (f : hom x y) (b : hom d y) := {
  cover_ob : C ;
  cover_epi : hom cover_ob d ;
  cover_lift : hom cover_ob x ;
  cover_isepi : IsEpi cover_epi ;
  cover_comm : cat_comp cover_lift f = cat_comp cover_epi b }.

Arguments cover_ob {C x y d f b} _.
Arguments cover_epi {C x y d f b} _.
Arguments cover_lift {C x y d f b} _.
Arguments cover_isepi {C x y d f b} _.
Arguments cover_comm {C x y d f b} _.

(** A composite [a · f] has the trivial cover, by the identity. *)
Definition cover_comp {C : PreCategory} {x y d : C} (f : hom x y) (a : hom d x)
  : Cover f (cat_comp a f)
  := {| cover_ob := d ; cover_epi := cat_id d ; cover_lift := a ; cover_isepi := isepi_id d ;
        cover_comm := (id_left _)^ |}.

Example cover_comp_lift {C : PreCategory} {x y d : C} (f : hom x y) (a : hom d x)
  : cover_lift (cover_comp f a) = a := idpath.

Definition epi_cover (A : Abelian) {a c d : A} (f : hom a c) (e : IsEpi f) (b : hom d c) : Cover f b
  := {| cover_ob := pb_ob A f b ; cover_epi := pb_pr2 A f b ; cover_lift := pb_pr1 A f b ;
        cover_isepi := isepi_pb_pr2 A f b e ; cover_comm := pb_comm A f b |}.

Example epi_cover_ob (A : Abelian) {a c d : A} (f : hom a c) (e : IsEpi f) (b : hom d c)
  : cover_ob (epi_cover A f e b) = pb_ob A f b := idpath.

Lemma isepi_cover_id {C : PreCategory} {x y : C} (f : hom x y) (K : Cover f (cat_id y)) : IsEpi f.
Proof.
  apply (isepi_cancel (cover_lift K) f). rewrite (cover_comm K), id_right. exact (cover_isepi K).
Qed.
