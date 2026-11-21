(** The Chinese remainder theorem. Two ideals [I] and [J] of a ring are
    coprime when [1] is a sum of an element of [I] and one of [J]. The
    two projections pair to a ring homomorphism from the ring into the
    product of its quotients by [I] and by [J]. If [x + y = 1] with [x]
    in [I] and [y] in [J], then [x] goes to [(0, 1)] and [y] to
    [(1, 0)], so [b x + a y] goes to the pair of classes of [a] and
    [b]: the map is surjective. It vanishes on the intersection of the
    ideals, so it induces a ring homomorphism out of the quotient by
    the intersection, and under Univalence this is injective, as paths
    of classes give cosets. So the quotient by [I ∩ J] is isomorphic to
    the product of the quotients by [I] and by [J].

    Re-proved from Coq-HoTT Algebra.Rings.ChineseRemainder
    ([rng_homo_crt], [issurjection_rng_homo_crt'],
    [rng_homo_crt_beta_left], [rng_homo_crt_beta_right],
    [issurjection_rng_homo_crt], [chinese_remainder]; the module names
    no author) onto the Quince tower: injectivity is proved on the
    quotient by the intersection directly, without the first
    isomorphism theorem, and the version for the product of ideals is
    left out. [issurjection_rng_homo_crt'] gives surjectivity from any
    [x] and [y] with images [(0, 1)] and [(1, 0)]; here [crt_map_combine]
    takes [x] in [I] and [y] in [J] with [x + y = 1].

    Contents:
    1. Coprime ideals and the map to the product
    2. Surjectivity
    3. The induced isomorphism

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Rings.ChineseRemainder; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 153 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.Connectedness Universes.HSet
  Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import Subgroup NormalSubgroup QuotientGroup RingHom Ideal QuotientRing
  ProductRing.

Local Open Scope hierarchy_scope.

Section ChineseRemainder.

  Context {A : Type} `{IsRing A} (I J : A -> Type) `{!IsIdeal I} `{!IsIdeal J}.

  (** * 1. Coprime ideals and the map to the product *)

  Definition ideal_coprime : Type := ideal_sum I J 1.

  Definition crt_map : A -> prod (qr_carrier I) (qr_carrier J) := ring_pair (qr_class I) (qr_class J).

  Example crt_map_fst (x : A) : fst (crt_map x) = qr_class I x := idpath.

  Global Instance isringhom_crt_map : IsRingHom crt_map := _.

  Context (x y : A) (ix : I x) (jy : J y) (p : x + y = 1).

  Lemma crt_map_left : crt_map x = (0, 1).
  Proof.
    refine (path_prod' (qr_class_ideal I x ix) (qglue _)). unfold qrel, coset.
    refine (transport J _ jy). rewrite <- p. exact (group_cancel_inv_l (op := plus) x y)^.
  Qed.

  Lemma crt_map_right : crt_map y = (1, 0).
  Proof.
    refine (path_prod' (qglue _) (qr_class_ideal J y jy)). unfold qrel, coset.
    refine (transport I _ ix). rewrite <- p, (abgroup_comm (op := plus) x y).
    exact (group_cancel_inv_l (op := plus) y x)^.
  Qed.

  (** * 2. Surjectivity *)

  Lemma crt_map_combine (a b : A) : crt_map (b * x + a * y) = (qr_class I a, qr_class J b).
  Proof.
    apply path_prod'.
    - change (qr_class I b * qr_class I x + qr_class I a * qr_class I y = qr_class I a).
      rewrite (qr_class_ideal I x ix), (ap fst crt_map_right : qr_class I y = 1).
      rewrite (ring_mult_0_r (qr_class I b)), (monoid_unit_r (op := mult) (qr_class I a)).
      exact (monoid_unit_l (op := plus) _).
    - change (qr_class J b * qr_class J x + qr_class J a * qr_class J y = qr_class J b).
      rewrite (qr_class_ideal J y jy), (ap snd crt_map_left : qr_class J x = 1).
      rewrite (ring_mult_0_r (qr_class J a)), (monoid_unit_r (op := mult) (qr_class J b)).
      exact (monoid_unit_r (op := plus) _).
  Qed.

End ChineseRemainder.

Section Isomorphism.

  Context {A : Type} `{IsRing A} (I J : A -> Type) `{!IsIdeal I} `{!IsIdeal J}.

  Lemma crt_fiber (c : ideal_coprime I J) (u : qr_carrier I) (v : qr_carrier J)
    : merely (hfiber (crt_map I J) (u, v)).
  Proof.
    refine (Trunc_rec _ c). intros [x [y [[ix jy] p]]].
    refine (Quotient_ind_hprop _ (fun u : qr_carrier I => merely (hfiber (crt_map I J) (u, v))) _ u).
    intro a. revert v. srapply Quotient_ind_hprop. intro b.
    exact (tr (b * x + a * y; crt_map_combine I J x y ix jy p a b)).
  Qed.

  Theorem issurj_crt_map (c : ideal_coprime I J) : IsSurjection (crt_map I J).
  Proof.
    apply BuildIsSurjection. intros [u v]. exact (crt_fiber c u v).
  Qed.

  (** * 3. The induced isomorphism *)

  Local Notation IJ := (fun z => prod (I z) (J z)).

  Definition crt_iso_map : qr_carrier IJ -> prod (qr_carrier I) (qr_carrier J)
    := qr_rec IJ (crt_map I J) (fun z q => path_prod' (qr_class_ideal I z (fst q))
                                                      (qr_class_ideal J z (snd q))).

  Example crt_iso_map_class (z : A) : crt_iso_map (qr_class IJ z) = crt_map I J z := idpath.

  Global Instance isringhom_crt_iso_map : IsRingHom crt_iso_map := _.

  Global Instance isinjective_crt_iso_map `{Univalence} : IsInjective crt_iso_map.
  Proof.
    intros q q'. revert q q'. srapply Quotient_ind2_hprop. intros z w r. apply qglue.
    exact (qclass_path_coset (op := plus) (e := zero) (inv := neg) I z w (ap fst r),
           qclass_path_coset (op := plus) (e := zero) (inv := neg) J z w (ap snd r)).
  Qed.

  Theorem chinese_remainder `{Univalence} (c : ideal_coprime I J) : IsEquiv crt_iso_map.
  Proof.
    apply isequiv_surj_emb.
    - apply BuildIsSurjection. intro b. pose proof (@center _ (issurj_crt_map c b)) as d.
      strip_truncations. destruct d as [a r]. exact (tr (qr_class IJ a; r)).
    - apply isembedding_isinj_hset. exact _.
  Qed.

  Definition crt_equiv `{Univalence} (c : ideal_coprime I J)
    : qr_carrier IJ <~> prod (qr_carrier I) (qr_carrier J)
    := Build_Equiv _ _ crt_iso_map (chinese_remainder c).

  Definition isringhom_crt_inv `{Univalence} (c : ideal_coprime I J) : IsRingHom (crt_equiv c)^-1
    := isringhom_inverse (IsEquiv0 := chinese_remainder c) crt_iso_map.

End Isomorphism.

Example ideal_coprime_whole {A : Type} `{IsRing A} : ideal_coprime (fun _ : A => Unit) (fun _ => Unit)
  := tr (1; 0; (tt, tt, monoid_unit_r 1)).
