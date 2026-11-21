(** Bases and continuity for binary products of DCPOs: the way-below
    relation on a product holds exactly componentwise, the product of
    two bases is a basis of the product, and the product of two
    continuous DCPOs is continuous.

    Translated from UniMath.OrderTheory.DCPOs.Examples.BinaryProducts
    (Niels van der Weide), section 8, into the Coq-HoTT foundation.
    Upstream proves the way-below characterisation under the assumption
    of bases, which supply directed sets with prescribed suprema; here
    constant directed sets do that job, so the characterisation holds
    in every product.  The continuity structure of the product is built
    from the product of the approximating families rather than through
    bases, which avoids the small copies of way-below that
    [basis_from_continuous_struct] needs.  Sections 9 and 10 (products
    of Scott opens, strongly maximal elements) are in
    ProductScottOpen.v and ProductMaximal.v.

    Contents:
    1. Way-below in the product is componentwise
    2. The product of two bases [prod_dcpo_basis]
    3. The product of two continuous DCPOs [prod_continuous_struct]

    Layer: OrderTheory.

    Provenance: UniMath; module
    UniMath.OrderTheory.DCPOs.Examples.BinaryProducts (section 8); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 939 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets LeastUpperBounds DCPOs ScottContinuousMaps
  WayBelow ProductDCPO ContinuousDCPO DCPOBasis.

Local Open Scope dcpo_scope.

(** * 1. Way-below in the product is componentwise *)

Section ProductWayBelow.

  Context `{Funext} {X Y : DCPO}.

  (** The constant directed set at [x], indexed by the unit type. *)
  Let const_ds {Z : DCPO} (z : Z) : DirectedSet (dcpo_rel Z) :=
    Build_DirectedSet _ _ (is_directed_const z).

  Lemma way_below_prod_pr1 {a b : X × Y} (p : a ≪ b) : fst a ≪ fst b.
  Proof.
    intros D q.
    pose (D' := prod_directed_set D (const_ds (snd b))
                : DirectedSet (dcpo_rel (X × Y))).
    assert (HD : b ⊑ dcpo_lub D').
    { refine (transport (fun z => b ⊑ z) (prod_dcpo_lub' D (const_ds (snd b)))^ _).
      exact (q, le_dcpo_lub (const_ds (snd b)) tt). }
    refine (Trunc_rec _ (p D' HD)). intros [[i j] [r1 r2]].
    exact (tr (i; r1)).
  Qed.

  Lemma way_below_prod_pr2 {a b : X × Y} (p : a ≪ b) : snd a ≪ snd b.
  Proof.
    intros D q.
    pose (D' := prod_directed_set (const_ds (fst b)) D
                : DirectedSet (dcpo_rel (X × Y))).
    assert (HD : b ⊑ dcpo_lub D').
    { refine (transport (fun z => b ⊑ z) (prod_dcpo_lub' (const_ds (fst b)) D)^ _).
      exact (le_dcpo_lub (const_ds (fst b)) tt, q). }
    refine (Trunc_rec _ (p D' HD)). intros [[i j] [r1 r2]].
    exact (tr (j; r2)).
  Qed.

  Lemma to_way_below_prod {a b : X × Y} (p : fst a ≪ fst b) (q : snd a ≪ snd b)
    : a ≪ b.
  Proof.
    intros D r.
    destruct (transport (fun z => b ⊑ z) (prod_dcpo_lub D) r) as [r1 r2].
    refine (Trunc_rec _ (p (scm_image pr1_scm D) r1)). intros [i s1].
    refine (Trunc_rec _ (q (scm_image pr2_scm D) r2)). intros [j s2].
    refine (Trunc_rec _ (ds_upper D i j)). intros [k [u1 u2]].
    exact (tr (k; (transitivity s1 (fst u1), transitivity s2 (snd u2)))).
  Qed.

  Definition way_below_prod_iff (a b : X × Y)
    : (a ≪ b) <~> ((fst a ≪ fst b) * (snd a ≪ snd b)) :=
    equiv_iff_hprop (fun p => (way_below_prod_pr1 p, way_below_prod_pr2 p))
      (fun p => to_way_below_prod (fst p) (snd p)).

End ProductWayBelow.

(** * 2. The product of two bases *)

Section ProductBasis.

  Context `{Funext} {X Y : DCPO} (BX : dcpo_basis X) (BY : dcpo_basis Y).

  Definition prod_basis_wb_equiv (ab : basis_type BX * basis_type BY) (xy : X × Y)
    : (basis_wb BX (fst ab) (fst xy) * basis_wb BY (snd ab) (snd xy))
      <~> (((BX (fst ab), BY (snd ab)) : X × Y) ≪ xy) :=
    equiv_iff_hprop
      (fun p => to_way_below_prod (a := (BX (fst ab), BY (snd ab))) (b := xy)
                  (basis_wb_to (fst p)) (basis_wb_to (snd p)))
      (fun q => (basis_wb_from (way_below_prod_pr1 q),
                 basis_wb_from (way_below_prod_pr2 q))).

  Definition prod_dcpo_basis_data : dcpo_basis_data (X × Y) :=
    Build_dcpo_basis_data (basis_type BX * basis_type BY)
      (fun ab => ((BX (fst ab), BY (snd ab)) : X × Y))
      (fun ab xy => basis_wb BX (fst ab) (fst xy) * basis_wb BY (snd ab) (snd xy))
      prod_basis_wb_equiv.

  Lemma prod_dcpo_basis_laws : dcpo_basis_laws prod_dcpo_basis_data.
  Proof.
    intros [x y]. split.
    - split.
      + refine (Trunc_rec _ (ds_inhabited (directed_set_from_basis BX x))).
        intros [a p].
        refine (Trunc_rec _ (ds_inhabited (directed_set_from_basis BY y))).
        intros [b q].
        exact (tr ((a, b); (p, q))).
      + intros [[a1 b1] [p1 q1]] [[a2 b2] [p2 q2]].
        refine (Trunc_rec _ (ds_upper (directed_set_from_basis BX x) (a1; p1) (a2; p2))).
        intros [[a r] [r1 r2]].
        refine (Trunc_rec _ (ds_upper (directed_set_from_basis BY y) (b1; q1) (b2; q2))).
        intros [[b s] [s1 s2]].
        exact (tr (((a, b); (r, s)); ((r1, s1), (r2, s2)))).
    - apply is_least_upperbound_pair.
      + split.
        * intros [[a b] [p q]]. exact (way_below_le (basis_wb_to p)).
        * intros z Hz.
          apply (lub_is_least (is_least_upperbound_basis BX x)). intros [a p].
          refine (Trunc_rec _ (basis_nullary_interpolation BY y)). intros [c q].
          exact (Hz ((a, c); (p, basis_wb_from q))).
      + split.
        * intros [[a b] [p q]]. exact (way_below_le (basis_wb_to q)).
        * intros z Hz.
          apply (lub_is_least (is_least_upperbound_basis BY y)). intros [b q].
          refine (Trunc_rec _ (basis_nullary_interpolation BX x)). intros [c p].
          exact (Hz ((c, b); (basis_wb_from p, q))).
  Qed.

  Definition prod_dcpo_basis : dcpo_basis (X × Y) :=
    Build_dcpo_basis _ prod_dcpo_basis_laws.

  Example prod_dcpo_basis_map (a : BX) (b : BY)
    : prod_dcpo_basis (a, b) = (BX a, BY b) := idpath.

End ProductBasis.

(** * 3. The product of two continuous DCPOs *)

Section ProductContinuous.

  Context `{Funext} {X Y : DCPO}
    (CX : continuous_dcpo_struct X) (CY : continuous_dcpo_struct Y).

  Definition prod_approximating_family (xy : X × Y) : DirectedSet (dcpo_rel (X × Y)) :=
    prod_directed_set (approximating_family CX (fst xy))
      (approximating_family CY (snd xy)).

  Lemma prod_approximating_family_lub (xy : X × Y)
    : dcpo_lub (prod_approximating_family xy) = xy.
  Proof.
    destruct xy as [x y].
    exact (prod_dcpo_lub' _ _
           @ path_prod' (approximating_family_lub CX x) (approximating_family_lub CY y)).
  Qed.

  Definition prod_continuous_struct : continuous_dcpo_struct (X × Y) :=
    fun xy =>
      (prod_approximating_family xy;
       (fun ij => to_way_below_prod
                    (a := ds_map (prod_approximating_family xy) ij) (b := xy)
                    (approximating_family_way_below CX (fst xy) (fst ij))
                    (approximating_family_way_below CY (snd xy) (snd ij)),
        transport (is_least_upperbound _ _) (prod_approximating_family_lub xy)
          (dcpo_lub_is_least_ub (prod_approximating_family xy)))).

  Example prod_continuous_struct_family (xy : X × Y)
    : approximating_family prod_continuous_struct xy = prod_approximating_family xy
    := idpath.

End ProductContinuous.
