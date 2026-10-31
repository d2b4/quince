(** The family hyperdoctrine of a complete Heyting algebra [H]: over
    the category of sets, the predicates on a set [X] are the families
    [X -> H], ordered pointwise, with the pointwise meets, joins, top,
    bottom and implication ([fam_imp]). Reindexing along [f] is
    precomposition. Over [a × b], [∃] and [∀] are the join and the meet
    over the last coordinate ([fam_ex], [fam_all]), and equality sends
    [U] to [((x, y), z) ↦ ⋁_{y = z} U (x, y)] ([fam_eq]), the join of
    [U (x, y)] over the proofs of [y = z]. These make a first-order
    hyperdoctrine ([fam_hyperdoctrine]), so the laws of
    [Logic/HyperdoctrineLaws] hold for families, Frobenius among them
    ([fam_ex_frobenius]).

    As in [Logic/PowersetHyperdoctrine], the chosen product of
    [binproducts_hset] pairs through an opaque proof, so [s × 1] and
    the contraction [δ] act on points only up to a path
    ([hset_times_apply], [hset_diag_apply]); families are transported
    along it.

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Example 4.2.5, pp. 239-240: for a frame [A] the
    family fibration [Fam(A) -> Sets] is a first-order fibration, with
    joins giving simple coproducts, meets defined from joins giving
    simple products, and the bottom element giving equality as in
    Example 3.4.4 (iii), p. 194. Here [H] is a Heyting algebra with
    joins over every type ([Hierarchy/CompleteLattice]); its meets over
    a type are [inf], the join of the lower bounds.

    Contents:
    1. Families as a Heyting preorder
    2. Quantifiers and equality
    3. The family hyperdoctrine
    4. Examples

    Layer: Logic.
    Dependencies: PowersetHyperdoctrine, Hyperdoctrine,
    HyperdoctrineLaws, HeytingPreorder; Categories Category, Exponential,
    BinProduct; Hierarchy Operations, Notations, Orders, LatticeOrder, Heyting,
    CompleteLattice; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders LatticeOrder Heyting
  CompleteLattice.
From Quince.Categories Require Import Category BinProduct Exponential.
From Quince.Logic Require Import HeytingPreorder Hyperdoctrine HyperdoctrineLaws
  PowersetHyperdoctrine.

Local Open Scope hierarchy_scope.

Section Family.

  Context `{fe : Funext} {H : Type} `{Meet H, Join H, Top H, Bot H, Sup H}
    `{!IsHeytingAlgebra H, !IsCompleteLattice H}.

  (** * 1. Families as a Heyting preorder *)

  Local Instance fam_le (X : Type) : Le (X -> H) | 0 := fun U V => forall x, U x ≤ V x.
  Local Instance fam_meet (X : Type) : Meet (X -> H) | 0 := fun U V x => U x ⊓ V x.
  Local Instance fam_join (X : Type) : Join (X -> H) | 0 := fun U V x => U x ⊔ V x.
  Local Instance fam_top (X : Type) : Top (X -> H) | 0 := fun _ => ⊤.
  Local Instance fam_bot (X : Type) : Bot (X -> H) | 0 := fun _ => ⊥.

  Definition fam_imp {X : Type} (U V : X -> H) : X -> H := fun x => himp (U x) (V x).

  Local Notation le_refl := (hpo_refl (A := H) (imp := himp)).
  Local Notation le_trans := (hpo_trans (A := H) (imp := himp)).

  Lemma fam_le_refl {X : Type} (U : X -> H) : U ≤ U.
  Proof. intro x. exact (le_refl _). Qed.

  Global Instance isheytingpreorder_fam (X : Type) : IsHeytingPreorder (X -> H) fam_imp.
  Proof.
    constructor.
    - constructor.
      + intros U V. unfold le, fam_le. exact _.
      + exact fam_le_refl.
      + intros U V W p q x. exact (le_trans (p x) (q x)).
    - intros U x. exact (hpo_top (imp := himp) _).
    - intros U V x. exact (hpo_meet_l (imp := himp) _ _).
    - intros U V x. exact (hpo_meet_r (imp := himp) _ _).
    - intros U V W p q x. exact (hpo_meet_intro (imp := himp) _ _ _ (p x) (q x)).
    - intros U x. exact (hpo_bot (imp := himp) _).
    - intros U V x. exact (hpo_join_l (imp := himp) _ _).
    - intros U V x. exact (hpo_join_r (imp := himp) _ _).
    - intros U V W p q x. exact (hpo_join_elim (imp := himp) _ _ _ (p x) (q x)).
    - intros U V W p x. exact (hpo_imp_intro (imp := himp) _ _ _ (p x)).
    - intros U V x. exact (hpo_imp_elim (imp := himp) _ _).
  Qed.

  (** A family at a point, moved along a path between points. *)
  Lemma fam_le_path {X : Type} (U : X -> H) {x y : X} (p : x = y) : U x ≤ U y.
  Proof. destruct p. exact (le_refl _). Qed.

  (** * 2. Quantifiers and equality *)

  Definition fam_ex {a b : HSet} (U : a * b -> H) : a -> H := fun x => sup (fun y : b => U (x, y)).

  Definition fam_all {a b : HSet} (U : a * b -> H) : a -> H := fun x => inf (fun y : b => U (x, y)).

  Definition fam_eq {a b : HSet} (U : a * b -> H) : (a * b) * b -> H
    := fun w => sup (fun _ : snd (fst w) = snd w => U (fst w)).

  (** * 3. The family hyperdoctrine *)

  Theorem fam_hyperdoctrine
    : @IsFoHyperdoctrine hset_precategory binproducts_hset (fun X : HSet => X -> H)
        (fun X => fam_le X) (fun X => fam_meet X) (fun X => fam_join X) (fun X => fam_top X)
        (fun X => fam_bot X) (fun X Y f U => U o f) (fun X => fam_imp) (@fam_ex) (@fam_all)
        (@fam_eq).
  Proof.
    snapply Build_IsFoHyperdoctrine.
    1: snapply Build_IsIndexedPreorder.
    1: (intro X; exact _).
    1: (intros a b f U V p x; exact (p (f x))).
    1-4: (intros; exact (fam_le_refl _)).
    1: (intro X; exact _).
    (* Reindexing preserves the connectives on the nose. *)
    1-5: (intros; exact (fam_le_refl _)).
    - intros a b U V. split.
      + intros p [x y]. exact (le_trans (sup_upper_bound (fun y => U (x, y)) y) (p x)).
      + intros p x. apply sup_least. intro y. exact (p (x, y)).
    - intros a b U V. split.
      + intros p [x y]. exact (le_trans (p x) (inf_lower_bound (fun y => U (x, y)) y)).
      + intros p x. apply inf_greatest. intro y. exact (p (x, y)).
    - intros a b U V. split.
      + intros p z.
        refine (le_trans _ (le_trans (p (z, snd z)) (fam_le_path V (hset_diag_apply a b z)^))).
        exact (sup_upper_bound (fun _ : snd z = snd z => U z) idpath).
      + intros p [[x y] y']. apply sup_least. intro e. cbn in e. destruct e.
        exact (le_trans (p (x, y)) (fam_le_path V (hset_diag_apply a b (x, y)))).
    - intros c a b s U x. apply sup_least. intro y.
      refine (le_trans _ (sup_upper_bound _ y)).
      exact (fam_le_path U (hset_times_apply b s (x, y))^).
    - intros c a b s U x. apply inf_greatest. intro y.
      refine (le_trans (inf_lower_bound _ y) _).
      exact (fam_le_path U (hset_times_apply b s (x, y))).
    - intros c a b s U w. apply sup_least. intro e.
      refine (le_trans _ (sup_upper_bound _
                ((ap (snd o fst) (hset_times_apply b _ w)
                  @ ap snd (hset_times_apply b s (fst w)))^
                 @ e @ ap snd (hset_times_apply b _ w)))).
      exact (fam_le_path U (ap fst (hset_times_apply b _ w))).
  Qed.

End Family.

(** * 4. Examples *)

Section Examples.

  Context `{fe : Funext} {H : Type} `{Meet H, Join H, Top H, Bot H, Sup H}
    `{!IsHeytingAlgebra H, !IsCompleteLattice H}.

  Example fam_ex_unfold {a b : HSet} (U : a * b -> H) (x : a)
    : fam_ex U x = sup (fun y : b => U (x, y)) := idpath.

  Example fam_all_unfold {a b : HSet} (U : a * b -> H) (x : a)
    : fam_all U x = inf (fun y : b => U (x, y)) := idpath.

  Example fam_eq_unfold {a b : HSet} (U : a * b -> H) (x : a) (y z : b)
    : fam_eq U ((x, y), z) = sup (fun _ : y = z => U (x, y)) := idpath.

  Example fam_imp_unfold {X : Type} (U V : X -> H) (x : X)
    : fam_imp U V x = himp (U x) (V x) := idpath.

  (** Frobenius for families, from [Logic/HyperdoctrineLaws]:
      [V x ∧ ⋁_y U (x, y) ≤ ⋁_y (V x ∧ U (x, y))]. *)
  Example fam_ex_frobenius {a b : HSet} (U : a * b -> H) (V : a -> H) (x : a)
    : V x ⊓ sup (fun y : b => U (x, y)) ≤ sup (fun y : b => V x ⊓ U (x, y))
    := hd_ex_frobenius fam_hyperdoctrine U V x.

End Examples.
