(** The map between two complete ordered fields, and its inverse. For
    complete fields [A] and [B] ([IsCompleteField], Hierarchy/
    CompleteField.v), [complete_map x] is the least upper bound in [B]
    of the rationals below [x] in [A]. A rational lies below
    [complete_map x] exactly when it lies below [x]; so the map fixes the
    rationals, is strictly monotone, and the map back from [B] is its
    inverse, both composites having the same rationals below each
    element as the identity (ArchimedeanRationals.v,
    [of_Q_lower_path]). Any two [RealsModel]s are therefore equivalent
    as types, by a map fixing the rationals. The map preserves addition,
    since a rational lies below a sum exactly when it splits into one
    below each summand (ArchimedeanRationals.v, [of_Q_lt_plus_iff]).
    That it preserves multiplication, and is the only order-preserving
    ring map, is the rest of the section 2 row "Reals, constructed
    (g)".

    Original. The statement list is Mathlib's (at the commit the ledger
    pins) Algebra/Order/CompleteField.lean: [cutMap], [cutMap_nonempty],
    [cutMap_bddAbove], [inducedMap], [coe_lt_inducedMap_iff],
    [inducedMap_rat], [inducedMap_inv_self], [inducedMap_add]; strict monotonicity is
    stated here where Mathlib states [inducedMap_mono]. The proofs are
    written here over [IsCompleteField]'s least-upper-bound property,
    which asks for a bound and an element merely.

    Contents:
    1. The rationals below an element, and their least upper bound
    2. The rationals below the image; the rationals fixed
    3. Strict monotonicity
    4. Addition preserved
    5. The inverse
    6. Two [RealsModel]s are equivalent

    Layer: Numbers.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing OrderedField.
From Quince.Hierarchy Require Import CompleteField.
From Quince.Numbers Require Import Rationals.
From Quince.Numbers Require Import OfQ OfQOrder ArchimedeanRationals.
Local Open Scope hierarchy_scope.

(** * 1. The rationals below an element, and their least upper bound *)

Section CompleteFieldMap.

  Context {A : Type} `{IsCompleteField A} {B : Type} `{IsCompleteField B}.

  (** The images in [B] of the rationals below [x] in [A]. *)
  Definition lower_rat (x : A) : B -> HProp
    := fun b => Build_HProp (merely {q : Q & ((of_Q q = b) * (of_Q q < x))%type}).

  Lemma lower_rat_of_Q (x : A) (q : Q) : lower_rat x (of_Q q) <-> of_Q q < x.
  Proof.
    split.
    - intro h. strip_truncations. destruct h as [r [e l]].
      apply of_Q_inj in e. destruct e. exact l.
    - intro l. exact (tr (q; (idpath, l))).
  Qed.

  Lemma lower_rat_bounded (x : A) : merely {m : B & is_upper_bound_pred (lower_rat x) m}.
  Proof.
    pose proof (of_Q_above x) as a. strip_truncations. destruct a as [r xr].
    apply tr. exists (of_Q r). intros b h. strip_truncations. destruct h as [q [e l]].
    destruct e. apply strict_ordered_ring_lt_le, of_Q_lt.
    exact (of_Q_lt_reflect (F := A) _ _ (transitivity l xr)).
  Qed.

  Lemma lower_rat_inhabited (x : A) : merely {b : B & lower_rat x b}.
  Proof.
    pose proof (of_Q_below x) as a. strip_truncations. destruct a as [q l].
    exact (tr (of_Q q; tr (q; (idpath, l)))).
  Qed.

  Definition complete_map_lub (x : A) : {m : B & is_lub_pred (lower_rat x) m}
    := complete_field_lub (lower_rat x) (lower_rat_bounded x) (lower_rat_inhabited x).

  (** The least upper bound in [B] of the rationals below [x]. *)
  Definition complete_map (x : A) : B := (complete_map_lub x).1.

  (** * 2. The rationals below the image; the rationals fixed *)

  Theorem complete_map_lt_iff (q : Q) (x : A) : of_Q q < complete_map x <-> of_Q q < x.
  Proof.
    unfold complete_map. destruct (complete_map_lub x) as [m [um lm]]. cbn. split.
    - intro l. destruct (le_lt_dec x (of_Q q)) as [g | g].
      + apply Empty_rec. refine (strict_ordered_ring_lt_not_le _ _ l (lm (of_Q q) _)).
        intros b h. strip_truncations. destruct h as [r [e rx]]. destruct e.
        apply strict_ordered_ring_lt_le, of_Q_lt.
        exact (of_Q_lt_reflect (F := A) _ _ (lt_le_trans _ _ _ rx g)).
      + exact g.
    - intro l. pose proof (of_Q_dense _ _ l) as d. strip_truncations.
      destruct d as [r [qr rx]].
      refine (lt_le_trans _ (of_Q r) _ _ (um _ (snd (lower_rat_of_Q x r) rx))).
      exact (of_Q_lt _ _ (of_Q_lt_reflect (F := A) _ _ qr)).
  Qed.

  (** The image of an element lies at or below every rational above it. *)
  Lemma complete_map_le_of_lt (x : A) (q : Q) (l : x < of_Q q) : complete_map x ≤ of_Q q.
  Proof.
    destruct (le_lt_dec (complete_map x) (of_Q q)) as [g | g].
    - exact g.
    - apply Empty_rec. exact (irreflexivity x (transitivity l (fst (complete_map_lt_iff q x) g))).
  Qed.

  Theorem complete_map_of_Q (q : Q) : complete_map (of_Q q) = of_Q q.
  Proof.
    apply of_Q_lower_path. intro r. refine (iff_compose (complete_map_lt_iff r _) _).
    split.
    - intro l. exact (of_Q_lt _ _ (of_Q_lt_reflect (F := A) _ _ l)).
    - intro l. exact (of_Q_lt _ _ (of_Q_lt_reflect (F := B) _ _ l)).
  Qed.

  Example complete_map_zero : complete_map 0 = 0.
  Proof. pose proof (complete_map_of_Q 0) as e. rewrite !of_Q_zero in e. exact e. Qed.

  (** * 3. Strict monotonicity *)

  Theorem complete_map_lt (x y : A) (l : x < y) : complete_map x < complete_map y.
  Proof.
    pose proof (of_Q_dense _ _ l) as d. strip_truncations. destruct d as [q [xq qy]].
    pose proof (of_Q_dense _ _ qy) as d. strip_truncations. destruct d as [r [qr ry]].
    refine (le_lt_trans _ (of_Q q) _ (complete_map_le_of_lt x q xq) _).
    refine (transitivity (of_Q_lt _ _ (of_Q_lt_reflect (F := A) _ _ qr)) _).
    exact (snd (complete_map_lt_iff r y) ry).
  Qed.

  (** * 4. Addition preserved *)

  Theorem complete_map_plus (x y : A)
    : complete_map (x + y) = complete_map x + complete_map y.
  Proof.
    apply of_Q_lower_path. intro q.
    refine (iff_compose (complete_map_lt_iff q _) _).
    refine (iff_compose (of_Q_lt_plus_iff q x y) _).
    refine (iff_compose _ (iff_inverse (of_Q_lt_plus_iff q _ _))).
    split; apply Trunc_functor; intros [r [rx ry]]; exists r.
    - exact (snd (complete_map_lt_iff r x) rx, snd (complete_map_lt_iff (q - r) y) ry).
    - exact (fst (complete_map_lt_iff r x) rx, fst (complete_map_lt_iff (q - r) y) ry).
  Qed.

End CompleteFieldMap.

(** * 5. The inverse *)

Section CompleteMapInverse.

  Context {A : Type} `{IsCompleteField A} {B : Type} `{IsCompleteField B}.

  (** The map back from [B] undoes the map from [A]. *)
  Theorem complete_map_inverse (x : A) : complete_map (A := B) (B := A) (complete_map x) = x.
  Proof.
    apply of_Q_lower_path. intro q.
    exact (iff_compose (complete_map_lt_iff q _) (complete_map_lt_iff q x)).
  Qed.

End CompleteMapInverse.

Section CompleteFieldEquiv.

  Context {A : Type} `{IsCompleteField A} {B : Type} `{IsCompleteField B}.

  Definition complete_equiv : A <~> B
    := equiv_adjointify complete_map complete_map
         (complete_map_inverse (A := B) (B := A)) complete_map_inverse.

  Example complete_equiv_one : complete_equiv 1 = 1.
  Proof.
    pose proof (complete_map_of_Q (A := A) (B := B) 1) as e.
    rewrite !of_Q_one in e. exact e.
  Qed.

End CompleteFieldEquiv.

(** * 6. Two [RealsModel]s are equivalent *)

Definition reals_model_equiv (M N : RealsModel) : M <~> N
  := @complete_equiv M _ _ _ _ _ _ lt_or_eq _ (reals_complete M)
       N _ _ _ _ _ _ lt_or_eq _ (reals_complete N).

Example reals_model_equiv_one (M N : RealsModel) : reals_model_equiv M N 1 = 1
  := @complete_equiv_one M _ _ _ _ _ _ lt_or_eq _ (reals_complete M)
       N _ _ _ _ _ _ lt_or_eq _ (reals_complete N).
