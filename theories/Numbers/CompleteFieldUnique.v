(** The map between two complete ordered fields is the only map that
    preserves [+], [*], [1] and [≤]. A map between ordered fields that
    preserves [+], [*] and [1] fixes the integers and their quotients,
    so it fixes every rational ([ring_map_of_Q]). If it also preserves
    [≤], a rational lies below the image of [x] exactly when it lies
    below [x], so the image is [complete_map x] (ArchimedeanRationals.v,
    [of_Q_lower_path]). With CompleteFieldMap.v and CompleteFieldMult.v
    this makes any two [RealsModel]s isomorphic as ordered fields, by a
    unique isomorphism: [reals_model_equiv] preserves [+], [*] and [≤],
    as its inverse does, and every such map equals it.

    Written here, following Mathlib (at the commit the ledger pins)
    Algebra/Order/CompleteField.lean: [uniqueOrderRingHom] and
    [uniqueOrderRingIso] state the uniqueness of the ordered ring
    homomorphism and isomorphism. Statements only; the proofs are written
    here. That a ring map fixes the rationals is re-proved here for
    [of_Q], since Numbers/ may not import Algebra/RationalsToField.v.

    Contents:
    1. A ring map fixes the rationals
    2. Order preserved, and uniqueness
    3. Two [RealsModel]s

    Layer: Numbers.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders CFieldTactic.
From Quince.Hierarchy Require Import OrderedRing OrderedField CompleteField.
From Quince.Numbers Require Import Rationals OfInt OfQ OfQOrder Linarith.
From Quince.Numbers Require Import ArchimedeanRationals CompleteFieldMap.
Local Open Scope hierarchy_scope.

(** * 1. A ring map fixes the rationals *)

Section RingMapRationals.

  Context {A : Type} `{IsOrderedField A} {B : Type} `{IsOrderedField B}.

  Context (g : A -> B) (gplus : forall x y, g (x + y) = g x + g y)
    (gmult : forall x y, g (x * y) = g x * g y) (gone : g 1 = 1).

  Lemma ring_map_zero : g 0 = 0.
  Proof.
    pose proof (gplus 0 0) as e. assert (e0 : (0 : A) + 0 = 0) by cfield_paths.
    rewrite e0 in e. revert e. generalize (g 0). intros u e. linarith.
  Qed.

  Lemma ring_map_neg (x : A) : g (- x) = - g x.
  Proof.
    pose proof (gplus x (- x)) as e. assert (e0 : x + - x = 0) by cfield_paths.
    rewrite e0, ring_map_zero in e. revert e. generalize (g x) (g (- x)). intros u v e.
    linarith.
  Qed.

  Lemma ring_map_of_nat (n : nat) : g (of_nat n) = of_nat n.
  Proof.
    induction n as [|n IH].
    - exact ring_map_zero.
    - change (of_nat (A := A) (S n)) with (1 + of_nat (A := A) n).
      change (of_nat (A := B) (S n)) with (1 + of_nat (A := B) n).
      rewrite gplus, gone, IH. reflexivity.
  Qed.

  Lemma ring_map_of_int (z : Int.Int) : g (of_int z) = of_int z.
  Proof.
    destruct z as [n | | n]; cbn.
    - exact (ring_map_neg _ @ ap neg (ring_map_of_nat (S n))).
    - exact ring_map_zero.
    - exact (ring_map_of_nat (S n)).
  Qed.

  Lemma ring_map_inv (d : A) (hd : d <> 0) : g (/ d) = / g d.
  Proof.
    apply inv_of_mult_one. rewrite <- gmult.
    assert (e : d * / d = 1) by (cfield_paths; exact hd).
    rewrite e. exact gone.
  Qed.

  (** A rational is a quotient of integers, and [of_Q] of it is the
      quotient of their images. *)
  Theorem ring_map_of_Q (q : Q) : g (of_Q q) = of_Q q.
  Proof.
    pose proof (Q_merely_frac q) as h. strip_truncations. destruct h as [r e]. destruct e.
    change (g (of_int (frac_num r) * / of_int (frac_den r))
            = of_int (frac_num r) * / of_int (frac_den r)).
    rewrite gmult, ring_map_inv, !ring_map_of_int.
    - reflexivity.
    - exact (of_int_den_ne_zero r).
  Qed.

End RingMapRationals.

(** * 2. Order preserved, and uniqueness *)

Section CompleteFieldUnique.

  Context {A : Type} `{IsCompleteField A} {B : Type} `{IsCompleteField B}.

  (** [complete_map] preserves [≤]: its inverse is strictly monotone. *)
  Theorem complete_map_le (x y : A) (l : x ≤ y)
    : complete_map (B := B) x ≤ complete_map y.
  Proof.
    destruct (le_lt_dec (complete_map (B := B) x) (complete_map y)) as [g | g].
    - exact g.
    - apply Empty_rec. pose proof (complete_map_lt (A := B) (B := A) _ _ g) as h.
      rewrite !complete_map_inverse in h. exact (strict_ordered_ring_lt_not_le _ _ h l).
  Qed.

  Theorem complete_map_unique (g : A -> B) (gplus : forall x y, g (x + y) = g x + g y)
    (gmult : forall x y, g (x * y) = g x * g y) (gone : g 1 = 1)
    (gle : forall x y, x ≤ y -> g x ≤ g y) (x : A) : g x = complete_map x.
  Proof.
    pose proof (ring_map_of_Q g gplus gmult gone) as gq.
    apply of_Q_lower_path. intro q.
    refine (iff_compose _ (iff_inverse (complete_map_lt_iff q x))).
    split.
    - intro l. destruct (le_lt_dec x (of_Q q)) as [c | c].
      + apply Empty_rec. pose proof (gle _ _ c) as h. rewrite gq in h.
        exact (strict_ordered_ring_lt_not_le _ _ l h).
      + exact c.
    - intro l. pose proof (of_Q_dense _ _ l) as d. strip_truncations.
      destruct d as [r [qr rx]].
      pose proof (gle _ _ (strict_ordered_ring_lt_le _ _ rx)) as h. rewrite gq in h.
      exact (lt_le_trans _ _ _ (of_Q_lt _ _ (of_Q_lt_reflect (F := A) _ _ qr)) h).
  Qed.

End CompleteFieldUnique.

(** * 3. Two [RealsModel]s *)

(** A [RealsModel]'s [≤] is [lt_or_eq] of its [<]. *)
Local Existing Instance lt_or_eq.

Theorem reals_model_equiv_le (M N : RealsModel) (x y : M) (l : x ≤ y)
  : reals_model_equiv M N x ≤ reals_model_equiv M N y.
Proof.
  exact (@complete_map_le M _ _ _ _ _ _ lt_or_eq _ (reals_complete M)
           N _ _ _ _ _ _ lt_or_eq _ (reals_complete N) x y l).
Qed.

Theorem reals_model_equiv_unique (M N : RealsModel) (g : M -> N)
  (gplus : forall x y, g (x + y) = g x + g y)
  (gmult : forall x y, g (x * y) = g x * g y) (gone : g 1 = 1)
  (gle : forall x y, x ≤ y -> g x ≤ g y) (x : M) : g x = reals_model_equiv M N x.
Proof.
  exact (@complete_map_unique M _ _ _ _ _ _ lt_or_eq _ (reals_complete M)
           N _ _ _ _ _ _ lt_or_eq _ (reals_complete N) g gplus gmult gone gle x).
Qed.
