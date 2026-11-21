(** The Weil algebra of a Weil structure. For constants [γ] on [Aʳ],
    [weil_carrier γ] is [A × Aʳ] with
    [(a, x)(b, y) = (ab, a·y + b·x + x·y)], the product on [Aʳ] given by
    [γ]; for a Weil structure it is a commutative ring under [Funext]
    ([iscommutativering_weil]). The inclusion [weil_iota] and the
    augmentation [weil_aug] are ring homomorphisms, the generators
    [weil_gen] multiply by the constants ([weil_gen_mult]), and every
    element is [ι a + Σ_i ι (x i) · e_i] ([weil_decompose]). A ring
    homomorphism [f] induces a ring homomorphism [weil_map] to the
    algebra of [f ∘ γ].

    Original. Kock, Synthetic Differential Geometry, 2nd ed. (2006),
    I.16, pp. 61–62: a Weil algebra over [k] is [(kⁿ, μ)] with unit
    [(1, 0, …, 0)]; its augmentation [π : W → k] is the first coordinate;
    for an algebra [R],
    [R ⊗ W := (Rⁿ, μ_R)]. The differences: [kⁿ] is written [A × Aʳ] with
    [r + 1 = n], the unit and the ideal kept apart; [R ⊗ W] is
    [weil_map] along a ring homomorphism [A -> B], not an algebra
    object in a category. The route follows docs/hints/09-algebra.md,
    "Weil algebras".

    Contents:
    1. The Weil algebra
    2. Inclusion, generators and augmentation
    3. Base change

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Fin CRingTactic.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import RingHom FreeModule WeilStructure.

Local Open Scope hierarchy_scope.

(** * 1. The Weil algebra *)

(** [A × Aʳ], its own record so that instance search finds the product
    from the constants. *)
Record weil_carrier {A : Type} {r : nat} (gam : Fin r -> Fin r -> Fin r -> A) := {
  weil_re : A ;
  weil_nil : Fin r -> A }.

Arguments Build_weil_carrier {A r} gam _ _.
Arguments weil_re {A r gam} _.
Arguments weil_nil {A r gam} _ _.

Section Algebra.
  Context {A : Type} `{IsCommutativeRing A} {r : nat} (gam : Fin r -> Fin r -> Fin r -> A).

  Local Notation W := (weil_carrier gam).
  Local Notation nu := (weil_nu gam).

  Global Instance plus_weil : Plus W
    := fun u v => Build_weil_carrier gam (weil_re u + weil_re v)
                    (fun i => weil_nil u i + weil_nil v i).
  Global Instance zero_weil : Zero W := Build_weil_carrier gam 0 (fun _ => 0).
  Global Instance neg_weil : Neg W
    := fun u => Build_weil_carrier gam (- weil_re u) (fun i => - weil_nil u i).
  Global Instance one_weil : One W := Build_weil_carrier gam 1 (fun _ => 0).
  Global Instance mult_weil : Mult W
    := fun u v => Build_weil_carrier gam (weil_re u * weil_re v)
         (fun i => weil_re u * weil_nil v i + weil_re v * weil_nil u i
                   + nu (weil_nil u) (weil_nil v) i).

  Example mult_weil_at (a b : A) (x y : Fin r -> A) (i : Fin r)
    : weil_nil (Build_weil_carrier gam a x * Build_weil_carrier gam b y) i
      = a * y i + b * x i + nu x y i
    := idpath.

  Definition issig_weil : {a : A & Fin r -> A} <~> W := ltac:(issig).

  Global Instance ishset_weil `{Funext} : IsHSet W
    := istrunc_equiv_istrunc _ issig_weil.

  Lemma path_weil `{Funext} (u v : W) (p : weil_re u = weil_re v)
    (q : forall i, weil_nil u i = weil_nil v i) : u = v.
  Proof.
    destruct u as [a x], v as [b y]. cbn in p, q.
    exact (ap011 (Build_weil_carrier gam) p (path_forall _ _ q)).
  Qed.

  Global Instance isring_weil `{Funext} `{!IsWeilStructure gam} : IsRing W.
  Proof.
    snrefine (Build_IsRing _ _ _ _ _ _ _ (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _).
    - snrefine (Build_IsAbGroup _ _ _ _ (Build_IsGroup _ _ _ _
                  (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _) _).
      + exact _.
      + intros u v w. apply path_weil; [cbn; cring_paths | intro i; cbn; cring_paths].
      + intro u. apply path_weil; [cbn; cring_paths | intro i; cbn; cring_paths].
      + intro u. apply path_weil; [cbn; cring_paths | intro i; cbn; cring_paths].
      + intro u. apply path_weil; [cbn; cring_paths | intro i; cbn; cring_paths].
      + intro u. apply path_weil; [cbn; cring_paths | intro i; cbn; cring_paths].
      + intros u v. apply path_weil; [cbn; cring_paths | intro i; cbn; cring_paths].
    - exact _.
    - intros u v w. apply path_weil; [cbn; cring_paths | intro i; cbn].
      rewrite !weil_nu_plus_l, !weil_nu_plus_r, !weil_nu_scal_l, !weil_nu_scal_r, weil_nu_assoc by exact _.
      cring_paths.
    - intro u. apply path_weil; [cbn; cring_paths | intro i; cbn].
      rewrite weil_nu_zero_l. cring_paths.
    - intro u. apply path_weil; [cbn; cring_paths | intro i; cbn].
      rewrite weil_nu_zero_r. cring_paths.
    - intros u v w. apply path_weil; [cbn; cring_paths | intro i; cbn].
      rewrite weil_nu_plus_r. cring_paths.
    - intros u v w. apply path_weil; [cbn; cring_paths | intro i; cbn].
      rewrite weil_nu_plus_l. cring_paths.
  Qed.

  Global Instance iscommutativering_weil `{Funext} `{!IsWeilStructure gam}
    : IsCommutativeRing W.
  Proof.
    refine (Build_IsCommutativeRing _ _ _ _ _ _ isring_weil _).
    intros u v. apply path_weil; [cbn; cring_paths | intro i; cbn].
    rewrite (weil_nu_comm gam (weil_nil u)) by exact _. cring_paths.
  Qed.

  (** * 2. Inclusion, generators and augmentation *)

  Definition weil_iota (a : A) : W := Build_weil_carrier gam a (fun _ => 0).
  Definition weil_gen (i : Fin r) : W := Build_weil_carrier gam 0 (fbasis r i).
  Definition weil_aug (u : W) : A := weil_re u.

  Example weil_aug_iota (a : A) : weil_aug (weil_iota a) = a := idpath.
  Example weil_gen_nil (i j : Fin r) : weil_nil (weil_gen i) j = fbasis r i j := idpath.

  Global Instance isringhom_weil_aug : IsRingHom weil_aug
    := Build_IsRingHom _ _ _ _ _ _ _ _ weil_aug (fun _ _ => idpath) (fun _ _ => idpath) idpath.

  Global Instance isringhom_weil_iota `{Funext} : IsRingHom weil_iota.
  Proof.
    constructor.
    - intros a b. apply path_weil; [reflexivity | intro i; cbn; cring_paths].
    - intros a b. apply path_weil; [reflexivity | intro i; cbn].
      rewrite weil_nu_zero_l. cring_paths.
    - reflexivity.
  Qed.

  Lemma weil_gen_mult `{Funext} (j l : Fin r)
    : weil_gen j * weil_gen l = Build_weil_carrier gam 0 (fun i => gam i j l).
  Proof.
    apply path_weil; [cbn; cring_paths | intro i; cbn].
    rewrite weil_nu_basis. cring_paths.
  Qed.

  Lemma weil_re_sum (n : nat) (f : Fin n -> W)
    : weil_re (sum_fin n f) = sum_fin n (fun k => weil_re (f k)).
  Proof. exact (sum_fin_hom (A := W) (B := A) weil_re idpath (fun _ _ => idpath) n f). Qed.

  Lemma weil_nil_sum (n : nat) (f : Fin n -> W) (i : Fin r)
    : weil_nil (sum_fin n f) i = sum_fin n (fun k => weil_nil (f k) i).
  Proof. exact (sum_fin_hom (A := W) (B := A) (fun u => weil_nil u i) idpath (fun _ _ => idpath) n f). Qed.

  (** Every element is [ι a + Σ_i ι (x i) · e_i]. *)
  Lemma weil_decompose `{Funext} (u : W)
    : u = weil_iota (weil_re u) + sum_fin r (fun i => weil_iota (weil_nil u i) * weil_gen i).
  Proof.
    apply path_weil; cbn.
    - rewrite weil_re_sum. transitivity (weil_re u + 0); [cring_paths |].
      apply ap. symmetry. apply sum_fin_vanish; intro k. cbn. cring_paths.
    - intro i. rewrite weil_nil_sum. cbn.
      refine (weil_fbasis_expand (weil_nil u) i @ _).
      refine (_ @ (monoid_unit_l _)^). apply sum_fin_ext; intro k.
      rewrite weil_nu_zero_l. cring_paths.
  Qed.

End Algebra.

(** * 3. Base change *)

Section Base.
  Context {A B : Type} `{IsCommutativeRing A} `{IsCommutativeRing B} (f : A -> B)
    `{!IsRingHom f} {r : nat} (gam : Fin r -> Fin r -> Fin r -> A).

  Local Notation fgam := (fun i j l => f (gam i j l)).

  Definition weil_map (u : weil_carrier gam) : weil_carrier fgam
    := Build_weil_carrier _ (f (weil_re u)) (fun i => f (weil_nil u i)).

  Example weil_map_re (u : weil_carrier gam) : weil_re (weil_map u) = f (weil_re u) := idpath.

  Global Instance isringhom_weil_map `{Funext} : IsRingHom weil_map.
  Proof.
    constructor.
    - intros u v. apply (path_weil fgam); [exact (ringhom_plus f _ _) | intro i; exact (ringhom_plus f _ _)].
    - intros u v. apply (path_weil fgam); [exact (ringhom_mult f _ _) | intro i; cbn].
      rewrite !(ringhom_plus f), !(ringhom_mult f), (weil_nu_map f gam). reflexivity.
    - apply (path_weil fgam); [exact (ringhom_one f) | intro i; exact (ringhom_zero f)].
  Qed.

End Base.
