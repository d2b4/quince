(** Pullbacks from binary products and equalizers. For [f : a -> c]
    and [g : b -> c], a binary product [a × b] and an equalizer
    [e : E -> a × b] of [π₁ f] and [π₂ g], the square with sides
    [e π₁] and [e π₂] commutes ([ispullback_equalizer_comm]) and is a
    pullback of [f, g] ([ispullback_equalizer]): a commuting square
    [h, k] over the cospan pairs to [⟨h, k⟩ : d -> a × b], which
    equalizes [π₁ f] and [π₂ g], and the factors of [⟨h, k⟩] through
    [e] are the factors of [h, k] through the square.

    Adapted from UniMath CategoryTheory.Limits.Pullbacks, section
    [pb_criteria] ([Pullback_from_Equalizer_BinProduct_eq],
    [Pullback_from_Equalizer_BinProduct_isPullback]; the UniMath
    contributors), into the Coq-HoTT foundation, with the universal
    properties of [Categories/BinProduct] and [Categories/Equalizer]
    as the kernel's [Contr]; the contraction is an equivalence of the
    two types of factors rather than UniMath's [unique_exists].

    Contents:
    1. The pullback of an equalizer

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Limits.Pullbacks
    (section `pb_criteria`: `Pullback_from_Equalizer_BinProduct_eq`,
    `Pullback_from_Equalizer_BinProduct_isPullback`); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 2041 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category BinProduct Equalizer.

(** * 1. The pullback of an equalizer *)

Section PullbackEqualizer.

  Context {C : PreCategory} {a b c : C} (f : hom a c) (g : hom b c) (P : BinProduct a b)
    {E : C} (e : hom E (bp_ob P))
    (Q : IsEqualizer (cat_comp (bp_pr1 P) f) (cat_comp (bp_pr2 P) g) e).

  Lemma ispullback_equalizer_comm
    : cat_comp (cat_comp e (bp_pr1 P)) f = cat_comp (cat_comp e (bp_pr2 P)) g.
  Proof. exact (assoc' _ _ _ @ fst Q @ assoc _ _ _). Qed.

  (** For a morphism [u] into [E], [u e] is [⟨h, k⟩] exactly when [u]
      is a factor of [h, k] through the square. *)
  Lemma pair_factor_iff {d : C} (h : hom d a) (k : hom d b) (u : hom d E)
    : cat_comp u e = bp_pair P h k
      <-> (cat_comp u (cat_comp e (bp_pr1 P)) = h) * (cat_comp u (cat_comp e (bp_pr2 P)) = k).
  Proof.
    split.
    - intro p. split.
      + exact (assoc _ _ _ @ ap (fun w => cat_comp w (bp_pr1 P)) p @ bp_pair_pr1 P h k).
      + exact (assoc _ _ _ @ ap (fun w => cat_comp w (bp_pr2 P)) p @ bp_pair_pr2 P h k).
    - intros [p q]. apply (bp_unique P).
      + exact (assoc' _ _ _ @ p @ (bp_pair_pr1 P h k)^).
      + exact (assoc' _ _ _ @ q @ (bp_pair_pr2 P h k)^).
  Qed.

  Theorem ispullback_equalizer : IsPullback f g (cat_comp e (bp_pr1 P)) (cat_comp e (bp_pr2 P)).
  Proof.
    split; [exact ispullback_equalizer_comm |].
    intros d h k s.
    (* [⟨h, k⟩] equalizes [π₁ f] and [π₂ g], as [h f = k g]. *)
    pose proof (snd Q d (bp_pair P h k)
                  (assoc _ _ _ @ ap (fun w => cat_comp w f) (bp_pair_pr1 P h k) @ s
                   @ ap (fun w => cat_comp w g) (bp_pair_pr2 P h k)^ @ assoc' _ _ _)) as F.
    exact (contr_equiv' _ (equiv_functor_sigma_id (fun u =>
             equiv_iff_hprop (fst (pair_factor_iff h k u)) (snd (pair_factor_iff h k u))))).
  Qed.

End PullbackEqualizer.
