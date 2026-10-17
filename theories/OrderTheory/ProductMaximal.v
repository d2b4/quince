(** Strongly maximal elements of a binary product of continuous DCPOs
    are exactly the pairs of strongly maximal elements.

    Translated from UniMath.OrderTheory.DCPOs.Examples.BinaryProducts
    (Niels van der Weide), section 10, into the Coq-HoTT foundation.
    Upstream obtains the componentwise way-below relation through the
    bases of the factors; here ProductDCPOBasis.v supplies it for every
    product, so only the nullary interpolation uses continuity.

    Contents:
    1. Projections of a strongly maximal pair are strongly maximal
    2. Pairs of strongly maximal elements are strongly maximal
    3. The equivalence [strongly_maximal_prod_iff]

    Layer: OrderTheory.
    Dependencies: DirectedSets, DCPOs, WayBelow, ProductDCPO,
    ScottTopology, ContinuousDCPO, ContinuousInterpolation,
    ProductDCPOBasis, ProductScottOpen, HausdorffSeparated,
    MaximalElements, HoTT Basics, Types, Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets DCPOs WayBelow ProductDCPO ScottTopology ContinuousDCPO
  ContinuousInterpolation ProductDCPOBasis ProductScottOpen HausdorffSeparated
  MaximalElements.

Local Open Scope dcpo_scope.

Section ProductMaximal.

  Context `{Funext} {X Y : DCPO}
    (CX : continuous_dcpo_struct X) (CY : continuous_dcpo_struct Y).

  (** * 1. Projections of a strongly maximal pair *)

  Lemma strongly_maximal_fst {x : X} {y : Y}
      (Hxy : is_strongly_maximal ((x, y) : X × Y))
    : is_strongly_maximal x.
  Proof.
    intros u v p.
    refine (Trunc_rec _ (nullary_interpolation CY y)). intros [w q].
    refine (Trunc_rec _ (Hxy (u, w) (v, y)
                           (to_way_below_prod (a := (u, w)) (b := (v, y)) p q))).
    intros [r | r].
    - exact (tr (inl (way_below_prod_pr1 r))).
    - apply tr. right. revert r. refine (Trunc_rec _). intros [P [Q [[Pv Qx] Hd]]].
      apply tr. exists (section_fst_scott_open P y), (section_fst_scott_open Q y).
      refine ((Pv, Qx), _).
      intros z [Pz Qz]. exact (Hd (z, y) (Pz, Qz)).
  Qed.

  Lemma strongly_maximal_snd {x : X} {y : Y}
      (Hxy : is_strongly_maximal ((x, y) : X × Y))
    : is_strongly_maximal y.
  Proof.
    intros u v p.
    refine (Trunc_rec _ (nullary_interpolation CX x)). intros [w q].
    refine (Trunc_rec _ (Hxy (w, u) (x, v)
                           (to_way_below_prod (a := (w, u)) (b := (x, v)) q p))).
    intros [r | r].
    - exact (tr (inl (way_below_prod_pr2 r))).
    - apply tr. right. revert r. refine (Trunc_rec _). intros [P [Q [[Pv Qy] Hd]]].
      apply tr. exists (section_snd_scott_open P x), (section_snd_scott_open Q x).
      refine ((Pv, Qy), _).
      intros z [Pz Qz]. exact (Hd (x, z) (Pz, Qz)).
  Qed.

  (** * 2. Pairs of strongly maximal elements *)

  Lemma strongly_maximal_pair {x : X} {y : Y}
      (Hx : is_strongly_maximal x) (Hy : is_strongly_maximal y)
    : is_strongly_maximal ((x, y) : X × Y).
  Proof.
    intros [u1 v1] [u2 v2] p.
    refine (Trunc_rec _ (Hx u1 u2 (way_below_prod_pr1 p))). intros [q1 | q1].
    - refine (Trunc_rec _ (Hy v1 v2 (way_below_prod_pr2 p))). intros [q2 | q2].
      + exact (tr (inl (to_way_below_prod (a := (u1, v1)) (b := (x, y)) q1 q2))).
      + apply tr. right. revert q2. refine (Trunc_rec _). intros [P [Q [[Pv Qy] Hd]]].
        apply tr.
        exists (prod_scott_open true_scott_open P), (prod_scott_open true_scott_open Q).
        refine (((tt, Pv), (tt, Qy)), _).
        intros [z1 z2] [[_ Pz] [_ Qz]]. exact (Hd z2 (Pz, Qz)).
    - apply tr. right. revert q1. refine (Trunc_rec _). intros [P [Q [[Pu Qx] Hd]]].
      apply tr.
      exists (prod_scott_open P true_scott_open), (prod_scott_open Q true_scott_open).
      refine (((Pu, tt), (Qx, tt)), _).
      intros [z1 z2] [[Pz _] [Qz _]]. exact (Hd z1 (Pz, Qz)).
  Qed.

  (** * 3. The equivalence *)

  Definition strongly_maximal_prod_iff (x : X) (y : Y)
    : is_strongly_maximal ((x, y) : X × Y)
      <~> (is_strongly_maximal x * is_strongly_maximal y) :=
    equiv_iff_hprop (fun p => (strongly_maximal_fst p, strongly_maximal_snd p))
      (fun p => strongly_maximal_pair (fst p) (snd p)).

End ProductMaximal.
