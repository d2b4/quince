(** The canonical tripos of a complete Heyting algebra, as a tripos
    over sets in the sense of Hyland, Johnstone and Pitts
    ([Logic/SetIndexedTripos]). For a complete Heyting algebra [A]
    that is a set, [P I = A^I] with the pointwise order and
    connectives, [f^*] composition with [f], and the quantifiers along
    any [f : I -> J] the joins and meets over the fibres of [f]:
    [∃f(φ)(j) = ⋁{φ(i) | f(i) = j}] ([loc_ex]) and
    [∀f(φ)(j) = ⋀{φ(i) | f(i) = j}] ([loc_all]). The generic predicate
    is [id_A] ([fam_generic] of [Logic/SetTripos]). This is a set
    tripos ([loc_set_tripos]), so by [Logic/SetTriposHyperdoctrine] a
    first-order hyperdoctrine with power objects.

    Original, following Hyland, Johnstone and Pitts, "Tripos theory",
    Math. Proc. Camb. Phil. Soc. 88 (1980), 205-232, Example 1.6 (i),
    pp. 210-211, read in the authors' copy, where "it is easy to verify
    that the conditions of Definition 1.2 are satisfied". Differences:
    the locale [A] is a complete Heyting algebra that is a set, as in
    [Logic/SetTripos]; the meets and joins over a fibre are indexed by
    [{i : I & f i = j}].

    Contents:
    1. Quantifiers along every map
    2. The canonical tripos
    3. Examples

    Layer: Logic.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders LatticeOrder Heyting
  CompleteLattice.
From Quince.Categories Require Import Category.
From Quince.Logic Require Import HeytingPreorder Hyperdoctrine GenericPredicate
  FamilyHyperdoctrine SetTripos SetPullback SetIndexedTripos SetTriposHyperdoctrine.

Local Open Scope hierarchy_scope.

Section Locale.

  Context `{fe : Funext} {H : Type} `{Meet H, Join H, Top H, Bot H, Sup H}
    `{!IsHeytingAlgebra H, !IsCompleteLattice H, !IsHSet H}.

  Local Instance loc_le (X : HSet) : Le (X -> H) | 0 := fam_le X.
  Local Instance loc_meet (X : HSet) : Meet (X -> H) | 0 := fam_meet X.
  Local Instance loc_join (X : HSet) : Join (X -> H) | 0 := fam_join X.
  Local Instance loc_top (X : HSet) : Top (X -> H) | 0 := fam_top X.
  Local Instance loc_bot (X : HSet) : Bot (X -> H) | 0 := fam_bot X.

  Local Notation le_trans := (hpo_trans (A := H) (imp := himp)).

  (** * 1. Quantifiers along every map *)

  (** [∃f(φ)(j)], the join of [φ] over the fibre of [f] at [j]. *)
  Definition loc_ex (I J : HSet) (f : I -> J) (U : I -> H) : J -> H
    := fun j => sup (fun p : {i : I & f i = j} => U p.1).

  (** [∀f(φ)(j)], the meet of [φ] over the fibre of [f] at [j]. *)
  Definition loc_all (I J : HSet) (f : I -> J) (U : I -> H) : J -> H
    := fun j => inf (fun p : {i : I & f i = j} => U p.1).

  (** * 2. The canonical tripos *)

  Theorem loc_set_tripos
    : IsSetTripos (P := fun X : HSet => X -> H) (fun X => fam_imp) (fun X Y f U => U o f)
        loc_ex loc_all (S := fam_sigma) idmap.
  Proof.
    snapply Build_IsSetTripos.
    - snapply Build_IsIndexedPreorder.
      1: (intro X; exact _).
      1: (intros a b f U V p x; exact (p (f x))).
      1-4: (intros; exact (fam_le_refl _)).
    - intro X. exact _.
    - intros I J f U V. split.
      + intros p i. exact (le_trans (sup_upper_bound (fun q => U q.1) (i; idpath)) (p (f i))).
      + intros p j. apply sup_least. intros [i e]. destruct e. exact (p i).
    - intros I J f U V. split.
      + intros p i. exact (le_trans (p (f i)) (inf_lower_bound (fun q => U q.1) (i; idpath))).
      + intros p j. apply inf_greatest. intros [i e]. destruct e. exact (p i).
    - intros I J f U V. exact (fam_le_refl _).
    - intros I J K Q f g k h [c e] U i. apply inf_greatest. intros [j p].
      pose (w := (set_gap f g k h c)^-1 (((i, j); p^) : set_pb f g)).
      pose (r := eisretr (set_gap f g k h c) (((i, j); p^) : set_pb f g)).
      refine (le_trans (inf_lower_bound (fun q => U (h q.1)) (w; ap (fun v => fst v.1) r)) _).
      exact (fam_le_path U (ap (fun v => snd v.1) r)).
    - exact fam_generic.
  Qed.

End Locale.

(** * 3. Examples *)

Section Examples.

  Context `{fe : Funext} {H : Type} `{Meet H, Join H, Top H, Bot H, Sup H}.

  Example loc_ex_apply (I J : HSet) (f : I -> J) (U : I -> H) (j : J)
    : loc_ex I J f U j = sup (fun p : {i : I & f i = j} => U p.1) := idpath.

  Example loc_all_apply (I J : HSet) (f : I -> J) (U : I -> H) (j : J)
    : loc_all I J f U j = inf (fun p : {i : I & f i = j} => U p.1) := idpath.

  (** Along the identity, [∀] is the meet over the one-point fibre. *)
  Example loc_all_idmap (I : HSet) (U : I -> H) (i : I)
    : loc_all I I idmap U i = inf (fun p : {i' : I & i' = i} => U p.1) := idpath.

  (** In the hyperdoctrine of [Logic/SetTriposHyperdoctrine], [∀]
      along the first projection is the meet over the fibre of [fst]. *)
  Example loc_hd_all_apply (a b : HSet) (U : a * b -> H) (x : a)
    : st_hd_all (P := fun X : HSet => X -> H) (all0 := loc_all) a b U x
      = inf (fun p : {w : a * b & fst w = x} => U p.1) := idpath.

End Examples.
