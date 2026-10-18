(** The universal property of the localisation. Let [f] be a ring
    homomorphism of commutative rings sending each [s] of the
    multiplicative subset to an element with a given inverse [u s].
    Inverses in a commutative ring are unique, so [u] is multiplicative
    and sends one to one. The map [a / s ↦ f a · u s] respects the
    identification of fractions: if [x a s' = x a' s] then multiplying
    [f a · u s] by [f x · u x] and by [f s' · u s'], both one, turns it
    into [f a' · u s']. The induced map is a ring homomorphism agreeing
    with [f] on the ring, and it is the only one, as every element of
    the localisation is [a · (1 / s)] and a homomorphism must send
    [1 / s] to the inverse of [f s].

    Re-proved from Coq-HoTT Algebra.Rings.Localization
    ([rng_localization_rec_map], [rng_localization_rec],
    [rng_localization_rec_beta], [rng_localization_ind_homotopy]; the
    module names no author) onto the Quince tower, with the inverses
    given as a function rather than an invertibility structure.

    Contents:
    1. Uniqueness of inverses
    2. The induced homomorphism
    3. Uniqueness

    Layer: Algebra.
    Dependencies: CRingNormal, CRingTactic, RingHom, Localization,
    LocalizationRing; Hierarchy Operations, Notations, Monoid, Ring;
    HoTT Basics, Types, Colimits.Quotient.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import CRingNormal CRingTactic RingHom Localization LocalizationRing.

Local Open Scope hierarchy_scope.

Section LocalizationRec.

  Context {A : Type} `{IsCommutativeRing A} (S : A -> Type) `{!IsMultiplicative S}
    {B : Type} `{IsCommutativeRing B} (f : A -> B) `{!IsRingHom f}
    (u : forall s : A, S s -> B) (hu : forall s ss, f s * u s ss = 1).

  (** * 1. Uniqueness of inverses *)

  Lemma inverse_unique (s : A) (ss : S s) (w : B) (h : f s * w = 1) : w = u s ss.
  Proof.
    refine ((monoid_unit_r (op := mult) w)^ @ ap (mult w) (hu s ss)^ @ _
              @ ap (fun z => z * u s ss) h @ monoid_unit_l (op := mult) _).
    cring_paths.
  Qed.

  Lemma inverse_mult (s t : A) (ss : S s) (st : S t)
    : u (s * t) (multiplicative_mult S s t ss st) = u s ss * u t st.
  Proof.
    symmetry. apply inverse_unique. rewrite (ringhom_mult f).
    refine (_ @ ap011 mult (hu s ss) (hu t st) @ monoid_unit_l (op := mult) _). cring_paths.
  Qed.

  Lemma inverse_one : u 1 (multiplicative_one S) = 1.
  Proof.
    symmetry. apply inverse_unique. exact (monoid_unit_r (op := mult) _ @ ringhom_one f).
  Qed.

  (** * 2. The induced homomorphism *)

  Lemma loc_rec_wd (g g' : Fraction S) (r : fraction_eq S g g')
    : f (frac_num g) * u _ (frac_den_in g) = f (frac_num g') * u _ (frac_den_in g').
  Proof.
    destruct g as [a s ss], g' as [a' s' ss'], r as [x [sx p]]. cbn in *.
    refine (_ @ (ap011 (fun z z' => f a * u s ss * z * z') (hu x sx) (hu s' ss'))^ @ _).
    { cring_paths. }
    transitivity (f (x * a * s') * (u x sx * u s ss * u s' ss')).
    { rewrite !(ringhom_mult f). cring_paths. }
    rewrite p, !(ringhom_mult f).
    refine (_ @ ap011 (fun z z' => f a' * u s' ss' * z * z') (hu x sx) (hu s ss) @ _); cring_paths.
  Qed.

  Definition loc_rec : loc_carrier S -> B
    := Quotient_rec (fraction_eq S) B (fun g => f (frac_num g) * u _ (frac_den_in g)) loc_rec_wd.

  Theorem loc_rec_in (a : A) : loc_rec (loc_in S a) = f a.
  Proof. change (f a * u 1 (multiplicative_one S) = f a). rewrite inverse_one. exact (monoid_unit_r _). Qed.

  Global Instance isringhom_loc_rec : IsRingHom loc_rec.
  Proof.
    constructor.
    - srapply Quotient_ind2_hprop. intros [a s ss] [b t st].
      change (f (a * t + b * s) * u (s * t) (multiplicative_mult S s t ss st)
              = f a * u s ss + f b * u t st).
      rewrite inverse_mult, (ringhom_plus f), !(ringhom_mult f).
      refine (_ @ ap011 (fun z z' => f a * u s ss * z + f b * u t st * z') (hu t st) (hu s ss) @ _);
        cring_paths.
    - srapply Quotient_ind2_hprop. intros [a s ss] [b t st].
      change (f (a * b) * u (s * t) (multiplicative_mult S s t ss st) = f a * u s ss * (f b * u t st)).
      rewrite inverse_mult, (ringhom_mult f). cring_paths.
    - exact (loc_rec_in one @ ringhom_one f).
  Defined.

  Example loc_rec_recip (s : A) (ss : S s) : loc_rec (loc_recip S s ss) = f 1 * u s ss := idpath.

  (** * 3. Uniqueness *)

  Lemma loc_hom_value (h : loc_carrier S -> B) `{!IsRingHom h} (hin : forall a, h (loc_in S a) = f a)
    (a s : A) (ss : S s) : h (loc_in S a * loc_recip S s ss) = f a * u s ss.
  Proof.
    rewrite (ringhom_mult h), hin. apply ap. apply inverse_unique.
    rewrite <- hin, <- (ringhom_mult h), loc_in_recip. exact (ringhom_one h).
  Qed.

  Theorem loc_rec_unique (h : loc_carrier S -> B) `{!IsRingHom h}
    (hin : forall a, h (loc_in S a) = f a) (q : loc_carrier S) : h q = loc_rec q.
  Proof.
    revert q. refine (loc_ind_hprop S (fun q => h q = loc_rec q) _). intros a s ss.
    exact (loc_hom_value h hin a s ss @ (loc_hom_value loc_rec loc_rec_in a s ss)^).
  Qed.

End LocalizationRec.
