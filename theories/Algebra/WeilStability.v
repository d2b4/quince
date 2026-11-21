(** Stability of Weil algebras. The presentation [weil_pres γ] of a Weil
    algebra over [k] stays a presentation of a Weil algebra under the two
    operations of finitely presented algebras: its base change along a
    ring homomorphism [φ : k -> k'] presents the algebra of the mapped
    constants [φ ∘ γ] over [k'] ([weil_base_equiv]), and its sum with
    any presentation [ξ] presents the algebra of [rpres_const ξ ∘ γ] over
    the ring [rpres_cring ξ] ([weil_sum_equiv]). Both are isomorphisms
    of rings, built from the universal properties of the two sides.
    Along the way, a ring homomorphism takes a point to a point
    ([weil_spec_map]).

    Original. Kock, Synthetic Differential Geometry, 2nd ed. (2006),
    I.16, p. 62: for a [k]-algebra [R], the same constants give
    [R ⊗ W := (Rⁿ, μ_R)]; III.1, p. 131: [B] is stable with respect to a
    class of algebras when [B' ∈ R] implies [B' ⊗_k B ∈ R], the coproduct
    of [k]-algebras. Here [R ⊗ W] is the sum of a presentation of [R] with
    [weil_pres γ], and it is shown to be the Weil algebra of the constants
    read in [R]; the base change is the case of a ring [k'] under [k]. The
    route is docs/hints/09-algebra.md, "Weil algebras", W8 and route
    step 5.

    Contents:
    1. Points along ring homomorphisms
    2. Base change
    3. Sums

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring AlgebraStructures Fin.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Algebra Require Import RingHom RingPresentation RingPresentationSum
  RingPresentationBase WeilStructure WeilAlgebra WeilAlgebraRec WeilPresentation.

Local Open Scope hierarchy_scope.

(** * 1. Points along ring homomorphisms *)

Section SpecMap.
  Context {A : Type} `{IsCommutativeRing A} {r : nat} (gam : Fin r -> Fin r -> Fin r -> A)
    {C D : Type} `{IsCommutativeRing C} `{IsCommutativeRing D}.

  (** A ring homomorphism takes a point over [g] to a point over [h ∘ g]. *)
  Definition weil_spec_map (g : A -> C) (h : C -> D) `{!IsRingHom h} (c : weil_spec gam g)
    : weil_spec gam (h o g).
  Proof.
    refine (fun i => h (c.1 i); _). intros j l.
    refine ((ringhom_mult h _ _)^ @ ap h (c.2 j l) @ _).
    refine (sum_fin_hom h (ringhom_zero h) (ringhom_plus h) _ _ @ _).
    apply sum_fin_ext; intro i. exact (ringhom_mult h _ _).
  Defined. (* data: the point, read by weil_sum_spec *)

  Example weil_spec_map_point (g : A -> C) (h : C -> D) `{!IsRingHom h} (c : weil_spec gam g)
    : (weil_spec_map g h c).1 = fun i => h (c.1 i) := idpath.

  (** Points over two equal maps are the same. *)
  Definition weil_spec_ext (g g' : A -> C) (e : forall a, g a = g' a) (c : weil_spec gam g)
    : weil_spec gam g'
    := (c.1; fun j l => c.2 j l @ sum_fin_ext r _ _ (fun i => ap (fun y => y * c.1 i) (e _))).

  Example weil_spec_ext_point (g g' : A -> C) (e : forall a, g a = g' a) (c : weil_spec gam g)
    : (weil_spec_ext g g' e c).1 = c.1 := idpath.
End SpecMap.

(** * 2. Base change *)

Section Base.
  Context `{Funext} {k k' : CommutativeRing} (phi : k -> k') `{!IsRingHom phi}
    {r : nat} (gam : Fin r -> Fin r -> Fin r -> k) `{!IsWeilStructure gam}.

  Local Notation fgam := (fun i j l => phi (gam i j l)).
  Local Notation W := (weil_carrier fgam).
  Local Notation X := (rpres_base phi (weil_pres gam)).
  Local Notation P := (rpres_cring X).

  (** The generators of the algebra of [φ ∘ γ] solve the base change. *)
  Definition weil_base_sol : rpres_sol X (weil_iota fgam)
    := rpres_base_sol phi (weil_pres gam) (weil_iota fgam)
         (weil_sol_of_spec gam (weil_iota fgam o phi) (weil_gen_spec fgam)).

  Example weil_base_sol_point : weil_base_sol.1 = weil_gen fgam := idpath.

  (** The generators of the base change are a point of [φ ∘ γ]. *)
  Definition weil_base_spec : weil_spec fgam (rpres_const X)
    := weil_spec_of_sol gam (rpres_const X o phi)
         (rpres_base_sol_inv phi (weil_pres gam) (rpres_const X)
            (rpres_sol_of_hom X (rpres_const X) idmap (fun _ => idpath))).

  Example weil_base_spec_point : weil_base_spec.1 = rpres_gen X := idpath.

  Definition weil_base_to : P -> W := rpres_rec X (weil_iota fgam) weil_base_sol.

  Definition weil_base_from : W -> P := weil_rec fgam (rpres_const X) weil_base_spec.

  Example weil_base_from_at (u : W)
    : weil_base_from u = rpres_const X (weil_re u)
        + sum_fin r (fun i => rpres_const X (weil_nil u i) * rpres_gen X i)
    := idpath.

  Lemma weil_base_from_to (x : P) : weil_base_from (weil_base_to x) = x.
  Proof.
    refine (rpres_hom_ext X (weil_base_from o weil_base_to) idmap
              (IsRingHom0 := isringhom_compose _ _) _ _ x).
    - intro a. exact (ap weil_base_from (rpres_rec_const _ _ _ a) @ weil_rec_iota fgam _ _ a).
    - intro i. refine (ap weil_base_from (rpres_rec_gen X _ weil_base_sol i) @ _).
      exact (weil_rec_gen fgam (rpres_const X) weil_base_spec i).
  Qed.

  Lemma weil_base_to_from (u : W) : weil_base_to (weil_base_from u) = u.
  Proof.
    assert (hfrom : IsRingHom weil_base_from)
      by exact (isringhom_weil_rec fgam _ weil_base_spec).
    assert (hto : IsRingHom weil_base_to) by exact (isringhom_rpres_rec _ _ _).
    pose proof (hc := isringhom_compose weil_base_from weil_base_to).
    refine (weil_rec_unique fgam (weil_iota fgam) (weil_gen_spec fgam)
              (weil_base_to o weil_base_from) _ _ u @ _).
    - intro a. exact (ap weil_base_to (weil_rec_iota fgam _ _ a) @ rpres_rec_const _ _ _ a).
    - intro i.
      refine (ap weil_base_to (weil_rec_gen fgam (rpres_const X) weil_base_spec i) @ _).
      exact (rpres_rec_gen X (weil_iota fgam) weil_base_sol i).
    - symmetry.
      exact (weil_rec_unique fgam (weil_iota fgam) (weil_gen_spec fgam) idmap
               (IsRingHom1 := isringhom_id) (fun _ => idpath) (fun _ => idpath) u).
  Qed.

  (** Hint W8: the base change of [weil_pres γ] along [φ] presents the
      algebra of [φ ∘ γ], Kock's [R ⊗ W := (Rⁿ, μ_R)] for a ring [R]
      under [k]. *)
  Theorem weil_base_equiv
    : {e : P <~> W & (IsRingHom e * (forall a, e (rpres_const X a) = weil_iota fgam a)
                      * (forall i, e (rpres_gen X i) = weil_gen fgam i))%type}.
  Proof.
    exists (equiv_adjointify weil_base_to weil_base_from weil_base_to_from weil_base_from_to).
    split; [split |].
    - exact _.
    - intro a. exact (rpres_rec_const X (weil_iota fgam) weil_base_sol a).
    - intro i. exact (rpres_rec_gen X (weil_iota fgam) weil_base_sol i).
  Qed.
End Base.

(** * 3. Sums *)

Section Sum.
  Context `{Funext} {k : CommutativeRing} (xi : RingPresentation k)
    {r : nat} (gam : Fin r -> Fin r -> Fin r -> k) `{!IsWeilStructure gam}.

  Local Notation K := (rpres_cring xi).
  Local Notation fgam := (fun i j l => rpres_const xi (gam i j l)).
  Local Notation W := (weil_carrier fgam).
  Local Notation eta := (weil_pres gam).
  Local Notation S := (rpres_sum xi eta).
  Local Notation P := (rpres_cring S).

  (** The structure map of [W] over [k]. *)
  Local Notation f := (fun a => weil_iota fgam (rpres_const xi a)).

  (** [ξ] is solved in [W] by its own generators, [weil_pres γ] by the
      generators of [W]. *)
  Definition weil_sum_sol_l : rpres_sol xi f
    := rpres_sol_of_hom xi f (weil_iota fgam) (fun _ => idpath).

  Definition weil_sum_sol_r : rpres_sol eta f
    := weil_sol_of_spec gam f (weil_gen_spec fgam).

  Example weil_sum_sol_r_point : weil_sum_sol_r.1 = weil_gen fgam := idpath.

  (** The generators of [weil_pres γ] in the sum are a point of
      [rpres_const ξ ∘ γ] over [rpres_inl]. *)
  Definition weil_sum_spec : weil_spec fgam (rpres_inl xi eta)
    := weil_spec_ext gam _ (fun a => rpres_inl xi eta (rpres_const xi a))
         (fun a => rpres_inr_const xi eta a @ (rpres_inl_const xi eta a)^)
         (weil_spec_map gam (rpres_const eta) (rpres_inr xi eta) (rpres_gen_spec gam)).

  Example weil_sum_spec_point
    : weil_sum_spec.1 = fun i => rpres_inr xi eta (rpres_gen eta i) := idpath.

  Definition weil_sum_to : P -> W := rpres_copair xi eta f weil_sum_sol_l weil_sum_sol_r.

  Definition weil_sum_from : W -> P := weil_rec fgam (rpres_inl xi eta) weil_sum_spec.

  Example weil_sum_from_at (u : W)
    : weil_sum_from u = rpres_inl xi eta (weil_re u)
        + sum_fin r (fun i => rpres_inl xi eta (weil_nil u i) * rpres_inr xi eta (rpres_gen eta i))
    := idpath.

  Lemma weil_sum_to_inl (x : K) : weil_sum_to (rpres_inl xi eta x) = weil_iota fgam x.
  Proof.
    refine (rpres_copair_inl xi eta f weil_sum_sol_l weil_sum_sol_r x @ _).
    refine (rpres_hom_ext xi (rpres_rec xi f weil_sum_sol_l) (weil_iota fgam) _ _ x).
    - intro a. exact (rpres_rec_const xi f weil_sum_sol_l a).
    - intro i. exact (rpres_rec_gen xi f weil_sum_sol_l i).
  Qed.

  Lemma weil_sum_to_inr_gen (i : Fin r)
    : weil_sum_to (rpres_inr xi eta (rpres_gen eta i)) = weil_gen fgam i.
  Proof.
    refine (rpres_copair_inr xi eta f weil_sum_sol_l weil_sum_sol_r _ @ _).
    exact (rpres_rec_gen eta f weil_sum_sol_r i).
  Qed.

  Lemma weil_sum_from_to (z : P) : weil_sum_from (weil_sum_to z) = z.
  Proof.
    assert (hfrom : IsRingHom weil_sum_from) by exact (isringhom_weil_rec fgam _ weil_sum_spec).
    assert (hto : IsRingHom weil_sum_to) by exact (isringhom_rpres_copair _ _ _ _ _).
    pose proof (hc := isringhom_compose weil_sum_to weil_sum_from).
    assert (hl : forall x, weil_sum_from (weil_sum_to (rpres_inl xi eta x)) = rpres_inl xi eta x).
    { intro x. exact (ap weil_sum_from (weil_sum_to_inl x) @ weil_rec_iota fgam _ _ x). }
    refine (rpres_sum_hom_ext xi eta (weil_sum_from o weil_sum_to) idmap hl _ z).
    intro y.
    refine (rpres_hom_ext eta (weil_sum_from o weil_sum_to o rpres_inr xi eta) (rpres_inr xi eta)
              (IsRingHom0 := isringhom_compose _ _) _ _ y).
    - intro a.
      refine (ap (weil_sum_from o weil_sum_to)
                (rpres_inr_const xi eta a @ (rpres_inl_const xi eta a)^) @ _).
      exact (hl _ @ rpres_inl_const xi eta a @ (rpres_inr_const xi eta a)^).
    - intro i. refine (ap weil_sum_from (weil_sum_to_inr_gen i) @ _).
      exact (weil_rec_gen fgam (rpres_inl xi eta) weil_sum_spec i).
  Qed.

  Lemma weil_sum_to_from (u : W) : weil_sum_to (weil_sum_from u) = u.
  Proof.
    assert (hfrom : IsRingHom weil_sum_from) by exact (isringhom_weil_rec fgam _ weil_sum_spec).
    assert (hto : IsRingHom weil_sum_to) by exact (isringhom_rpres_copair _ _ _ _ _).
    pose proof (hc := isringhom_compose weil_sum_from weil_sum_to).
    refine (weil_rec_unique fgam (weil_iota fgam) (weil_gen_spec fgam)
              (weil_sum_to o weil_sum_from) _ _ u @ _).
    - intro a. exact (ap weil_sum_to (weil_rec_iota fgam _ _ a) @ weil_sum_to_inl a).
    - intro i.
      refine (ap weil_sum_to (weil_rec_gen fgam (rpres_inl xi eta) weil_sum_spec i) @ _).
      exact (weil_sum_to_inr_gen i).
    - symmetry.
      exact (weil_rec_unique fgam (weil_iota fgam) (weil_gen_spec fgam) idmap
               (IsRingHom1 := isringhom_id) (fun _ => idpath) (fun _ => idpath) u).
  Qed.

  (** Hint W8: the sum of [ξ] with [weil_pres γ] presents the algebra of
      [rpres_const ξ ∘ γ] over [rpres_cring ξ]; Kock's [R ⊗ W ≅ (Rⁿ, μ_R)]
      with [R] presented by [ξ], and the stability of p. 131. *)
  Theorem weil_sum_equiv
    : {e : P <~> W & (IsRingHom e * (forall x, e (rpres_inl xi eta x) = weil_iota fgam x)
                      * (forall i, e (rpres_inr xi eta (rpres_gen eta i)) = weil_gen fgam i))%type}.
  Proof.
    exists (equiv_adjointify weil_sum_to weil_sum_from weil_sum_to_from weil_sum_from_to).
    split; [split |].
    - exact (isringhom_rpres_copair _ _ _ _ _).
    - exact weil_sum_to_inl.
    - exact weil_sum_to_inr_gen.
  Qed.
End Sum.
