(** The first isomorphism theorem for rings. A ring homomorphism [f]
    vanishes on its kernel, an ideal, so it induces a ring homomorphism
    out of the quotient by the kernel. The induced map is injective
    under Funext: if [f x = f y] then [f (-x + y) = 0], so [x] and [y]
    lie in the same coset. When [f] is surjective so is the induced
    map, which is then an equivalence, and its inverse is a ring
    homomorphism: the quotient by the kernel is isomorphic to the
    codomain.

    Re-proved from Coq-HoTT Algebra.Rings.QuotientRing ([rng_first_iso],
    [rng_first_iso']; the module names no author) onto the Quince
    tower: the isomorphism onto the image, through the image subring,
    is replaced by injectivity and the surjective case, and
    [rng_first_iso'] is stated for the kernel itself, not for any ideal
    with the kernel's elements.

    Contents:
    1. The induced homomorphism
    2. Injectivity
    3. The surjective case

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Rings.QuotientRing; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 184 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet Colimits.Quotient
  Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import GroupHom KernelImage QuotientGroup RingHom Ideal QuotientRing.

Local Open Scope hierarchy_scope.

Section FirstIsomorphism.

  Context {A B : Type} `{IsRing A} `{IsRing B} (f : A -> B) `{!IsRingHom f}.

  Local Notation K := (kernel (eB := 0) f).

  (** * 1. The induced homomorphism *)

  Definition ring_first_iso_map : qr_carrier K -> B := qr_rec K f (fun _ p => p).

  Example ring_first_iso_map_class (x : A) : ring_first_iso_map (qr_class K x) = f x := idpath.

  Global Instance isringhom_ring_first_iso_map : IsRingHom ring_first_iso_map := _.

  (** * 2. Injectivity *)

  Global Instance isinjective_ring_first_iso_map `{Funext} : IsInjective ring_first_iso_map.
  Proof.
    intros q q'. revert q q'. srapply Quotient_ind2_hprop. intros x y p. apply qglue.
    change (f x = f y) in p. change (f (- x + y) = 0).
    rewrite (ringhom_plus f), (ringhom_neg f), p.
    exact (group_inv_l _).
  Qed.

  (** * 3. The surjective case *)

  Theorem ring_first_isomorphism `{Funext} (surj : IsSurjection f) : IsEquiv ring_first_iso_map.
  Proof.
    apply isequiv_surj_emb.
    - apply BuildIsSurjection. intro b. pose proof (@center _ (surj b)) as c.
      strip_truncations. destruct c as [a p]. exact (tr (qr_class K a; p)).
    - apply isembedding_isinj_hset. exact _.
  Qed.

  Definition ring_first_iso_equiv `{Funext} (surj : IsSurjection f) : qr_carrier K <~> B
    := Build_Equiv _ _ ring_first_iso_map (ring_first_isomorphism surj).

  Definition isringhom_ring_first_iso_inv `{Funext} (surj : IsSurjection f)
    : IsRingHom (ring_first_iso_equiv surj)^-1
    := isringhom_inverse (IsEquiv0 := ring_first_isomorphism surj) ring_first_iso_map.

End FirstIsomorphism.

Example ring_first_iso_int `{Funext} (surj : IsSurjection (idmap : Int -> Int))
  : ring_first_iso_equiv (A := Int) idmap surj (qr_class _ 3%int) = 3%int := idpath.
