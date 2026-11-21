(** Homomorphisms out of a Weil algebra. For a ring [C] under [A] by
    [g], a point of constants [γ] is [c : Fin r -> C] with
    [c j · c l = Σ_i g (γ i j l) · c i] ([weil_spec]). A point gives the
    ring homomorphism [weil_rec] over [g] taking [weil_gen i] to [c i]
    ([weil_rec_iota], [weil_rec_gen]), the only one ([weil_rec_unique]),
    and any [r + 1] coordinates of a point multiply to zero
    ([weil_spec_nilpotent]). The points of the zero constants are the
    [c] with every [c j · c l] zero ([weil_zero_spec_iff]); at [r = 1]
    the algebra is Kock's [k[ε] = k × k] (p. 61), its generator squaring
    to zero ([weil_dual_eps_sq]).

    Original. Kock, Synthetic Differential Geometry, 2nd ed. (2006),
    I.16, p. 62, (16.3), [hom_{R-Alg}(R ⊗ W, C) ≅ Spec_C(W)], and p. 63,
    which describes the left side as the [(c₁, …, cₙ) ∈ Cⁿ] with
    [c_j c_k = Σ_i γ_ijk c_i]. The differences: that description leaves
    out the unit, which a homomorphism sends to [1]; here the points are
    the coordinates on the ideal only, so they carry no unit; the
    homomorphisms are those of rings under [A] by a ring homomorphism,
    and the bijection is stated as existence and uniqueness. The route
    follows docs/hints/09-algebra.md, "Weil algebras".

    Contents:
    1. Points and the recursor
    2. Uniqueness
    3. Nilpotency of points
    4. The zero constants

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Fin RangeSum CRingTactic.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import RingHom FreeModule WeilStructure WeilAlgebra.

Local Open Scope hierarchy_scope.

(** * 1. Points and the recursor *)

Section Rec.
  Context {A : Type} `{IsCommutativeRing A} {r : nat} (gam : Fin r -> Fin r -> Fin r -> A)
    {C : Type} `{IsCommutativeRing C} (g : A -> C) `{!IsRingHom g}.

  Local Notation W := (weil_carrier gam).

  (** A point: Kock's [c j · c l = Σ_i γ_ijl c_i] (p. 63), over the ideal. *)
  Definition weil_spec : Type
    := {c : Fin r -> C & forall j l : Fin r, c j * c l = sum_fin r (fun i => g (gam i j l) * c i)}.

  Definition weil_rec (c : weil_spec) (u : W) : C
    := g (weil_re u) + sum_fin r (fun i => g (weil_nil u i) * c.1 i).

  Example weil_rec_at (c : weil_spec) (a : A) (x : Fin r -> A)
    : weil_rec c (Build_weil_carrier gam a x) = g a + sum_fin r (fun i => g (x i) * c.1 i)
    := idpath.

  Lemma weil_rec_nu (c : weil_spec) (x y : Fin r -> A)
    : sum_fin r (fun i => g (weil_nu gam x y i) * c.1 i)
      = sum_fin r (fun j => g (x j) * c.1 j) * sum_fin r (fun l => g (y l) * c.1 l).
  Proof.
    transitivity (sum_fin r (fun i => sum_fin r (fun j => sum_fin r
                    (fun l => g (gam i j l) * (g (x j) * g (y l)) * c.1 i)))).
    { apply sum_fin_ext; intro i. unfold weil_nu.
      rewrite (sum_fin_hom g (ringhom_zero g) (ringhom_plus g)), sum_fin_mult_r.
      apply sum_fin_ext; intro j.
      rewrite (sum_fin_hom g (ringhom_zero g) (ringhom_plus g)), sum_fin_mult_r.
      apply sum_fin_ext; intro l. rewrite !(ringhom_mult g). reflexivity. }
    refine (sum_fin_swap r r _ @ _). rewrite sum_fin_mult_r. apply sum_fin_ext; intro j.
    refine (sum_fin_swap r r _ @ _). rewrite sum_fin_mult_l. apply sum_fin_ext; intro l.
    transitivity (g (x j) * g (y l) * (c.1 j * c.1 l)); [| cring_paths].
    rewrite (c.2 j l), sum_fin_mult_l. apply sum_fin_ext; intro i. cring_paths.
  Qed.

  Lemma weil_rec_basis (c : weil_spec) (j : Fin r)
    : sum_fin r (fun l => g (fbasis r j l) * c.1 l) = c.1 j.
  Proof.
    refine (sum_fin_single r _ j _ @ _).
    - intros l q. rewrite (fbasis_at r l j), (kronecker_neq _ _ _ q), (ringhom_zero g). cring_paths.
    - rewrite (fbasis_at r j j), kronecker_refl, (ringhom_one g). cring_paths.
  Qed.

  Global Instance isringhom_weil_rec (c : weil_spec) : IsRingHom (weil_rec c).
  Proof.
    constructor.
    - intros u v. unfold weil_rec; cbn.
      transitivity (g (weil_re u) + g (weil_re v)
                    + (sum_fin r (fun i => g (weil_nil u i) * c.1 i)
                       + sum_fin r (fun i => g (weil_nil v i) * c.1 i))); [| cring_paths].
      refine (ap011 plus (ringhom_plus g _ _) _). rewrite <- sum_fin_plus.
      apply sum_fin_ext; intro i. rewrite (ringhom_plus g). cring_paths.
    - intros u v. unfold weil_rec; cbn.
      set (sx := sum_fin r (fun i => g (weil_nil u i) * c.1 i)).
      set (sy := sum_fin r (fun i => g (weil_nil v i) * c.1 i)).
      transitivity (g (weil_re u) * g (weil_re v)
                    + (g (weil_re u) * sy + g (weil_re v) * sx + sx * sy)); [| cring_paths].
      refine (ap011 plus (ringhom_mult g _ _) _). unfold sx, sy.
      rewrite <- (weil_rec_nu c), (sum_fin_mult_l (g (weil_re u))),
        (sum_fin_mult_l (g (weil_re v))), <- !sum_fin_plus.
      apply sum_fin_ext; intro i. rewrite !(ringhom_plus g), !(ringhom_mult g). cring_paths.
    - unfold weil_rec; cbn. rewrite (ringhom_one g).
      transitivity (1 + (0 : C)); [| cring_paths]. apply ap.
      apply sum_fin_vanish; intro i. rewrite (ringhom_zero g). cring_paths.
  Qed.

  Theorem weil_rec_iota (c : weil_spec) (a : A) : weil_rec c (weil_iota gam a) = g a.
  Proof.
    unfold weil_rec; cbn. transitivity (g a + 0); [| cring_paths]. apply ap.
    apply sum_fin_vanish; intro i. rewrite (ringhom_zero g). cring_paths.
  Qed.

  Theorem weil_rec_gen (c : weil_spec) (i : Fin r) : weil_rec c (weil_gen gam i) = c.1 i.
  Proof.
    unfold weil_rec; cbn. rewrite (ringhom_zero g), (weil_rec_basis c i). cring_paths.
  Qed.

  (** * 2. Uniqueness *)

  (** [weil_rec c] is the only ring homomorphism over [g] taking the
      generators to [c]. *)
  Theorem weil_rec_unique `{Funext} `{!IsWeilStructure gam} (c : weil_spec) (h : W -> C)
    `{!IsRingHom h} (hi : forall a, h (weil_iota gam a) = g a)
    (hg : forall i, h (weil_gen gam i) = c.1 i) (u : W)
    : h u = weil_rec c u.
  Proof.
    refine (ap h (weil_decompose gam u) @ _).
    rewrite (ringhom_plus h), hi, (sum_fin_hom h (ringhom_zero h) (ringhom_plus h)).
    unfold weil_rec. apply ap. apply sum_fin_ext; intro i.
    rewrite (ringhom_mult h), hi, hg. reflexivity.
  Qed.

  (** * 3. Nilpotency of points *)

  (** The product of [m + 1] coordinates of a point, through the product
      of basis vectors. *)
  Lemma weil_spec_prod (c : weil_spec) (w : nat -> Fin r) (m : nat)
    : prod_range (fun k => c.1 (w k)) (S m)
      = sum_fin r (fun i => g (weil_nu_prod gam (fun k => fbasis r (w k)) m i) * c.1 i).
  Proof.
    induction m as [| m IH].
    - change (1 * c.1 (w 0%nat) = sum_fin r (fun i => g (fbasis r (w 0%nat) i) * c.1 i)).
      rewrite (weil_rec_basis c). exact (monoid_unit_l _).
    - change (prod_range (fun k => c.1 (w k)) (S m) * c.1 (w (S m))
              = sum_fin r (fun i => g (weil_nu gam (weil_nu_prod gam (fun k => fbasis r (w k)) m)
                                         (fbasis r (w (S m))) i) * c.1 i)).
      rewrite IH, (weil_rec_nu c), (weil_rec_basis c). reflexivity.
  Qed.

  (** Any [r + 1] coordinates of a point multiply to zero. *)
  Theorem weil_spec_nilpotent `{!IsWeilStructure gam} (c : weil_spec) (w : nat -> Fin r)
    : prod_range (fun m => c.1 (w m)) (S r) = 0.
  Proof.
    rewrite (weil_spec_prod c w r). apply sum_fin_vanish; intro i.
    rewrite (weil_nilpotent gam w i), (ringhom_zero g). cring_paths.
  Qed.

End Rec.

(** * 4. The zero constants *)

Lemma weil_zero_spec_iff {A C : Type} `{IsCommutativeRing A} `{IsCommutativeRing C}
  (g : A -> C) `{!IsRingHom g} (r : nat) (c : Fin r -> C)
  : (forall j l : Fin r, c j * c l = sum_fin r (fun i => g (weil_zero_consts A r i j l) * c i))
    <-> (forall j l : Fin r, c j * c l = 0).
Proof.
  assert (z : forall j l, sum_fin r (fun i => g (weil_zero_consts A r i j l) * c i) = 0).
  { intros j l. apply sum_fin_vanish; intro i. unfold weil_zero_consts.
    rewrite (ringhom_zero g). cring_paths. }
  split; intros h j l; [exact (h j l @ z j l) | exact (h j l @ (z j l)^)].
Qed.

(** The dual numbers: the generator squares to zero. *)
Example weil_dual_eps_sq `{Funext} {A : Type} `{IsCommutativeRing A}
  : weil_gen (weil_zero_consts A 1) (inr tt) * weil_gen (weil_zero_consts A 1) (inr tt) = 0
  := weil_gen_mult _ _ _.
