(** The powerset hyperdoctrine: over the category of sets, the
    predicates on a set [X] are its subsets [X -> HProp], ordered by
    inclusion, with the pointwise meets, joins, top and bottom of
    [Hierarchy/Subsets] and the pointwise implication ([pow_imp]).
    Reindexing along [f] is the preimage. Over [a × b], [∃] and [∀]
    quantify the last coordinate ([pow_ex], [pow_all]), and equality
    sends [U] to [{((x, y), z) | (x, y) ∈ U ∧ y = z}] ([pow_eq]). These
    make a first-order hyperdoctrine ([pow_hyperdoctrine]), so the laws
    of [Logic/HyperdoctrineLaws] hold for subsets, Frobenius among them
    ([pow_ex_frobenius]).

    The chosen product of [binproducts_hset] pairs through an opaque
    proof, so [s × 1] and the contraction [δ] act on points only up to
    a path ([hset_times_apply], [hset_diag_apply]); predicates are
    transported along it.

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Example 4.2.3, pp. 235-236: the set-theoretic
    first-order fibration, power sets under inclusion, reindexing by
    inverse image, [∐] and [∏] along the projection as "for some" and
    "for all" in the last coordinate, equality along [δ] as
    [X ↦ {(x, y, z) | (x, y) ∈ X and y = z}]. Jacobs's fibres are
    Boolean algebras; here subsets are [HProp]-valued, so the fibres
    are Heyting preorders.

    Contents:
    1. Subsets as a Heyting preorder
    2. [s × 1] and the contraction on points
    3. Quantifiers and equality
    4. The powerset hyperdoctrine
    5. Examples

    Layer: Logic.
    Dependencies: Hyperdoctrine, HyperdoctrineLaws, HeytingPreorder; Categories Category,
    BinProduct, Exponential; Hierarchy Operations, Notations, Orders,
    HPropLattice, Subsets; HoTT Basics, Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets.
From Quince.Categories Require Import Category BinProduct Exponential.
From Quince.Logic Require Import HeytingPreorder Hyperdoctrine HyperdoctrineLaws.

Local Open Scope hierarchy_scope.

(** * 1. Subsets as a Heyting preorder *)

(** Inclusion, in place of the lattice order of [Hierarchy/Subsets],
    which compares subsets by paths. *)
Local Instance subset_le (X : Type) : Le (X -> HProp) | 0 := subset.

Section Powerset.

  Context `{Funext}.

  Definition pow_imp {X : Type} (U V : X -> HProp) : X -> HProp
    := fun x => Build_HProp (U x -> V x).

  Global Instance isheytingpreorder_subset (X : Type) : IsHeytingPreorder (X -> HProp) pow_imp.
  Proof.
    constructor.
    - constructor.
      + intros U V. unfold le, subset_le, subset. exact _.
      + exact subset_refl.
      + intros U V W. exact (subset_trans U V W).
    - intros U x u. exact tt.
    - exact subset_meet_l.
    - exact subset_meet_r.
    - exact subset_meet.
    - intros U x e. exact (Empty_rec e).
    - intros U V x u. exact (tr (inl u)).
    - intros U V x u. exact (tr (inr u)).
    - intros U V W p q x. apply Trunc_rec. intros [u | v]; [exact (p x u) | exact (q x v)].
    - intros U V W p x w u. exact (p x (w, u)).
    - intros U V x [f u]. exact (f u).
  Qed.

  (** * 2. [s × 1] and the contraction on points *)

  Lemma hset_pair_apply {A B c : HSet} (f : c -> A) (g : c -> B) (x : c)
    : bp_pair (binproducts_hset A B) (c := c) f g x = (f x, g x).
  Proof.
    apply path_prod.
    - exact (ap10 (bp_pair_pr1 (binproducts_hset A B) (c := c) f g) x).
    - exact (ap10 (bp_pair_pr2 (binproducts_hset A B) (c := c) f g) x).
  Qed.

  Lemma hset_times_apply {c a : HSet} (b : HSet) (s : c -> a) (z : c * b)
    : hd_times binproducts_hset b (s : hom c a) z = (s (fst z), snd z).
  Proof. exact (hset_pair_apply _ _ z). Qed.

  Lemma hset_diag_apply (a b : HSet) (z : a * b)
    : hd_diag binproducts_hset a b z = (z, snd z).
  Proof. exact (hset_pair_apply _ _ z). Qed.

  (** * 3. Quantifiers and equality *)

  Definition pow_ex {a b : HSet} (U : a * b -> HProp) : a -> HProp
    := fun x => Build_HProp (merely {y : b & U (x, y)}).

  Definition pow_all {a b : HSet} (U : a * b -> HProp) : a -> HProp
    := fun x => Build_HProp (forall y : b, U (x, y)).

  Definition pow_eq {a b : HSet} (U : a * b -> HProp) : (a * b) * b -> HProp
    := fun w => hprop_and (U (fst w)) (Build_HProp (snd (fst w) = snd w)).

  (** * 4. The powerset hyperdoctrine *)

  Theorem pow_hyperdoctrine
    : @IsFoHyperdoctrine hset_precategory binproducts_hset (fun X : HSet => X -> HProp)
        (fun X => subset_le X) (fun _ => _) (fun _ => _) (fun _ => _) (fun _ => _)
        (fun X Y f => preimage f) (fun X => pow_imp) (@pow_ex) (@pow_all) (@pow_eq).
  Proof.
    snapply Build_IsFoHyperdoctrine.
    1: snapply Build_IsIndexedPreorder.
    1: (intro X; exact _).
    1: (intros a b f U V p x; exact (p (f x))).
    1-4: (intros; exact (subset_refl _)).
    1: (intro X; exact _).
    (* Reindexing preserves the connectives on the nose. *)
    1: (intros a b f x u; exact u).
    1: (intros a b f U V x u; exact u).
    1: (intros a b f x u; exact u).
    1-2: (intros a b f U V x u; exact u).
    - intros a b U V. split.
      + intros p [x y] u. exact (p x (tr (y; u))).
      + intros p x. apply Trunc_rec. intros [y u]. exact (p (x, y) u).
    - intros a b U V. split.
      + intros p [x y] v. exact (p x v y).
      + intros p x v y. exact (p (x, y) v).
    - intros a b U V. split.
      + intros p z u. apply p. split.
        * exact (transport U (ap fst (hset_diag_apply a b z))^ u).
        * exact (ap (snd o fst) (hset_diag_apply a b z) @ (ap snd (hset_diag_apply a b z))^).
      + intros p [[x y] y'] [u e]. cbn in u, e. destruct e.
        exact (transport V (hset_diag_apply a b (x, y)) (p (x, y) u)).
    - intros c a b s U x. apply Trunc_functor. intros [y u]. exists y.
      exact (transport U (hset_times_apply b s (x, y))^ u).
    - intros c a b s U x v y.
      exact (transport U (hset_times_apply b s (x, y)) (v y)).
    - intros c a b s U w [u e]. split.
      + exact (transport U (ap fst (hset_times_apply b _ w)) u).
      + exact ((ap (snd o fst) (hset_times_apply b _ w) @ ap snd (hset_times_apply b s (fst w)))^
               @ e @ ap snd (hset_times_apply b _ w)).
  Qed.

End Powerset.

(** * 5. Examples *)

Example pow_ex_unfold `{Funext} {a b : HSet} (U : a * b -> HProp) (x : a)
  : pow_ex U x = Build_HProp (merely {y : b & U (x, y)}) := idpath.

Example pow_all_unfold `{Funext} {a b : HSet} (U : a * b -> HProp) (x : a)
  : pow_all U x = Build_HProp (forall y : b, U (x, y)) := idpath.

Example pow_eq_unfold `{Funext} {a b : HSet} (U : a * b -> HProp) (x : a) (y z : b)
  : pow_eq U ((x, y), z) = hprop_and (U (x, y)) (Build_HProp (y = z)) := idpath.

Example pow_imp_unfold `{Funext} {X : Type} (U V : X -> HProp) (x : X)
  : pow_imp U V x = Build_HProp (U x -> V x) := idpath.

(** Frobenius for sets, from [Logic/HyperdoctrineLaws]:
    [V ∩ ∃U ⊆ ∃(π^* V ∩ U)]. *)
Example pow_ex_frobenius `{Funext} {a b : HSet} (U : a * b -> HProp) (V : a -> HProp)
  : subset (V ⊓ pow_ex U) (pow_ex (preimage fst V ⊓ U))
  := hd_ex_frobenius pow_hyperdoctrine U V.
