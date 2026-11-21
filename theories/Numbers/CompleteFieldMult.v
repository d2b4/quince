(** The map between two complete ordered fields preserves
    multiplication. For complete fields [A] and [B], [complete_map]
    (CompleteFieldMap.v) fixes the rationals and preserves addition; here
    it also preserves products, so it is a ring map. In an Archimedean
    field a rational lies below a square [a * a] of a positive [a]
    exactly when it lies below the square of a positive rational below
    [a]; since [complete_map] keeps the rationals below [a], it keeps the
    rationals below [a * a], and so maps [a * a] to the square of the
    image of [a]. Negation extends this to every [a], and the identity
    [2xy = (x + y)² - x² - y²] to every product.

    Written here, following Mathlib (at the commit the ledger pins)
    Algebra/Order/CompleteField.lean: the two lemmas
    [le_inducedMap_mul_self_of_mem_cutMap] and
    [exists_mem_cutMap_mul_self_of_lt_inducedMap_mul_self] give the
    square for positive [a], and [inducedOrderRingHom] extends it by
    negation and builds the ring map from squares. Statements only; the
    proofs are written here, with a rational between [max s (q / s)] and
    [a] in place of Mathlib's [exists_rat_pow_btwn].

    Contents:
    1. The rationals below a square, in an Archimedean field
    2. Negation, and squares
    3. Products

    Layer: Numbers.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders CFieldTactic.
From Quince.Hierarchy Require Import OrderedRing OrderedField CompleteField.
From Quince.Numbers Require Import Rationals RationalsOrderedField.
From Quince.Numbers Require Import OfQ OfQOrder Linarith ArchimedeanRationals CompleteFieldMap.
Local Open Scope hierarchy_scope.

(** * 1. The rationals below a square, in an Archimedean field *)

Section SquareRationals.

  Context {F : Type} `{IsArchimedeanField F}.

  Local Lemma pos_ne (t : F) (h : 0 < t) : t <> 0.
  Proof. intro e. exact (ne_of_lt _ _ h e^). Qed.

  (** For [0 < a], a rational [q] lies below [a * a] exactly when
      [q < r * r] for a positive rational [r] below [a]. For [0 < q]
      the proof takes a rational [s] between [q / a] and [a], so that
      [q / s < a] too, and then a rational [r] above both [s] and
      [q / s] and below [a]: [q = (q / s) s < r s < r r]. *)
  Theorem of_Q_lt_square_iff (q : Q) (a : F) (ha : 0 < a)
    : of_Q q < a * a <-> merely {r : Q & ((0 < r) * (q < r * r) * (of_Q r < a))%type}.
  Proof.
    split.
    2:{ intro h. strip_truncations. destruct h as [r [[r0 qr] ra]].
        pose proof (of_Q_lt (F := F) _ _ r0) as r0'. rewrite of_Q_zero in r0'.
        pose proof (of_Q_lt (F := F) _ _ qr) as qr'. rewrite of_Q_mult in qr'.
        refine (transitivity qr' (transitivity (strict_ordered_ring_mult_lt_l _ _ _ r0' ra) _)).
        exact (strict_ordered_ring_mult_lt_r _ _ _ ha ra). }
    intro l. destruct (le_lt_dec q 0) as [q0 | q0].
    - pose proof (of_Q_dense _ _ ha) as d. strip_truncations. destruct d as [r [r0 ra]].
      rewrite <- (of_Q_zero (F := F)) in r0. apply of_Q_lt_reflect in r0.
      apply tr. exists r. refine ((r0, _), ra).
      exact (le_lt_trans _ _ _ q0 (strict_ordered_ring_mult_pos _ _ r0 r0)).
    - pose proof (of_Q_lt (F := F) _ _ q0) as q0'. rewrite of_Q_zero in q0'.
      set (c := of_Q (F := F) q) in *.
      pose proof (inv_pos _ ha) as ia.
      assert (hb : c * / a < a).
      { pose proof (strict_ordered_ring_mult_lt_r _ _ _ ia l) as h.
        assert (e : a * a * / a = a) by (cfield_paths; exact (pos_ne _ ha)).
        rewrite e in h. exact h. }
      pose proof (of_Q_dense _ _ hb) as d. strip_truncations. destruct d as [s [bs sa]].
      set (S := of_Q (F := F) s) in *.
      assert (s0 : 0 < S) by exact (transitivity (strict_ordered_ring_mult_pos _ _ q0' ia) bs).
      pose proof (inv_pos _ s0) as is.
      assert (hc : c * / S < a).
      { pose proof (strict_ordered_ring_mult_lt_r _ _ _ ha bs) as h.
        assert (e : c * / a * a = c) by (cfield_paths; exact (pos_ne _ ha)).
        rewrite e in h.
        pose proof (strict_ordered_ring_mult_lt_r _ _ _ is h) as h'.
        assert (e' : S * a * / S = a) by (cfield_paths; exact (pos_ne _ s0)).
        rewrite e' in h'. exact h'. }
      assert (m : merely {r : Q & ((S < of_Q r) * (c * / S < of_Q r) * (of_Q r < a))%type}).
      { destruct (le_lt_dec S (c * / S)) as [g | g].
        - pose proof (of_Q_dense _ _ hc) as d. strip_truncations. destruct d as [r [cr ra]].
          exact (tr (r; ((le_lt_trans _ _ _ g cr, cr), ra))).
        - pose proof (of_Q_dense _ _ sa) as d. strip_truncations. destruct d as [r [sr ra]].
          exact (tr (r; ((sr, transitivity g sr), ra))). }
      strip_truncations. destruct m as [r [[sr cr] ra]].
      set (R := of_Q (F := F) r) in *.
      assert (r0 : 0 < R) by exact (transitivity s0 sr).
      apply tr. exists r. refine ((_, _), ra).
      + rewrite <- (of_Q_zero (F := F)) in r0. exact (of_Q_lt_reflect _ _ r0).
      + apply (of_Q_lt_reflect (F := F)). rewrite of_Q_mult.
        assert (e : c = c * / S * S) by (cfield_paths; exact (pos_ne _ s0)).
        change (of_Q q) with c. rewrite e.
        refine (transitivity (strict_ordered_ring_mult_lt_r _ _ _ s0 cr) _).
        exact (strict_ordered_ring_mult_lt_l _ _ _ r0 sr).
  Qed.

End SquareRationals.

(** * 2. Negation, and squares *)

Section CompleteFieldMult.

  Context {A : Type} `{IsCompleteField A} {B : Type} `{IsCompleteField B}.

  Local Notation f := (complete_map (A := A) (B := B)).

  Local Lemma map_zero : f 0 = 0.
  Proof.
    pose proof (complete_map_of_Q (A := A) (B := B) 0) as e.
    rewrite !of_Q_zero in e. exact e.
  Qed.

  Theorem complete_map_neg (x : A) : f (- x) = - f x.
  Proof.
    pose proof (complete_map_plus x (- x)) as e.
    assert (e0 : x + - x = 0) by cfield_paths. rewrite e0, map_zero in e.
    revert e. generalize (f x) (f (- x)). intros u v e. linarith.
  Qed.

  Lemma complete_map_pos (a : A) (ha : 0 < a) : 0 < f a.
  Proof. pose proof (complete_map_lt _ _ ha) as l. rewrite map_zero in l. exact l. Qed.

  (** A positive square: both sides have the same rationals below
      them, by [of_Q_lt_square_iff] in [A] and in [B]. *)
  Theorem complete_map_square_pos (a : A) (ha : 0 < a) : f (a * a) = f a * f a.
  Proof.
    apply of_Q_lower_path. intro q.
    refine (iff_compose (complete_map_lt_iff q _) _).
    refine (iff_compose (of_Q_lt_square_iff q a ha) _).
    refine (iff_compose _ (iff_inverse (of_Q_lt_square_iff q _ (complete_map_pos a ha)))).
    split; apply Trunc_functor; intros [r [[r0 qr] ra]]; exists r; refine ((r0, qr), _).
    - exact (snd (complete_map_lt_iff r a) ra).
    - exact (fst (complete_map_lt_iff r a) ra).
  Qed.

  Theorem complete_map_square (a : A) : f (a * a) = f a * f a.
  Proof.
    destruct (ordered_field_trichotomy a 0) as [[l | e] | g].
    - assert (n0 : 0 < - a) by linarith.
      assert (e : a * a = - a * - a) by cfield_paths.
      rewrite e, (complete_map_square_pos _ n0), complete_map_neg. cfield_paths.
    - destruct e^.
      assert (e0 : (0 : A) * 0 = 0) by cfield_paths.
      rewrite e0, map_zero. cfield_paths.
    - exact (complete_map_square_pos a g).
  Qed.

  (** * 3. Products *)

  Theorem complete_map_mult (x y : A) : f (x * y) = f x * f y.
  Proof.
    assert (e : x * y + x * y = (x + y) * (x + y) + - (x * x) + - (y * y)) by cfield_paths.
    pose proof (ap f e) as e'.
    rewrite !complete_map_plus, !complete_map_neg, !complete_map_square, !complete_map_plus in e'.
    assert (e2 : (f x + f y) * (f x + f y) + - (f x * f x) + - (f y * f y)
                 = f x * f y + f x * f y) by cfield_paths.
    rewrite e2 in e'. revert e'. generalize (f (x * y)) (f x * f y). intros u v e'. linarith.
  Qed.

End CompleteFieldMult.

(** The equivalence between two [RealsModel]s preserves products. *)
Theorem reals_model_equiv_mult (M N : RealsModel) (x y : M)
  : reals_model_equiv M N (x * y) = reals_model_equiv M N x * reals_model_equiv M N y.
Proof.
  exact (@complete_map_mult M _ _ _ _ _ _ lt_or_eq _ (reals_complete M)
           N _ _ _ _ _ _ lt_or_eq _ (reals_complete N) x y).
Qed.
