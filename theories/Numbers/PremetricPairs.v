(** Maps out of and into products of premetric spaces. A map of two
    arguments that is [L1]-Lipschitz in its second argument and
    [L2]-Lipschitz in its first, uncurried, is [(L1 + L2)]-Lipschitz on
    the product, and similarly for uniform continuity with the
    smaller of the two moduli at [e / 2]. Pairing with a fixed point,
    the projections, swapping the factors and reassociating are
    nonexpanding, and [functor_prod f g] is nonexpanding, Lipschitz
    with the larger constant, or continuous when [f] and [g] are.

    Re-proved from Coq-HoTT Classes.theory.premetric (section currying:
    [uncurry_lipschitz], [uncurry_uniform]; section pair:
    [pair_nonexpanding_l], [pair_nonexpanding_r], [fst_nonexpanding],
    [snd_nonexpanding]; section prod_equiv:
    [equiv_prod_symm_nonexpanding], [equiv_prod_symm_inv_nonexpanding],
    [equiv_prod_assoc_nonexpanding], [equiv_prod_assoc_inc_nonexpanding];
    section map2: [map2], [map2_nonexpanding], [map2_lipschitz],
    [map2_continuous]) onto Numbers/PremetricProd and
    Numbers/PremetricMaps. Differences: upstream's [map2] is HoTT's
    [functor_prod], and its [uncurry f] is [fun p => f (fst p) (snd p)];
    pairing asks for a premetric space where upstream asks only for
    reflexive closeness, as for constants in Numbers/PremetricMaps;
    names put the conclusion first, so [pair_nonexpanding_l] is
    [nonexpanding_pair_l]; the larger and smaller indices are
    Numbers/QPos' [qpos_max] and [qpos_min], upstream's join and meet in
    [Q+].

    Contents:
    1. Uncurrying
    2. Pairs and projections
    3. Swapping and reassociating
    4. Maps of pairs, [functor_prod]

    Layer: Numbers.
    Dependencies: QPos, Premetric, PremetricQ, PremetricProd,
    PremetricMaps, Int, Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsTactic,
    RationalsMinMax, Linarith; Hierarchy Operations, Notations, Orders; HoTT
    Basics, Types, Truncations; Stdlib Setoid, Field.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Numbers Require Import Int Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic RationalsMinMax Linarith QPos Premetric PremetricQ
  PremetricProd PremetricMaps.
From Stdlib Require Import Setoid Field.
Local Open Scope hierarchy_scope.

(** * 1. Uncurrying *)

Section Uncurry.

  Context {A B C : Type} `{Closeness A} `{Closeness B} `{Closeness C} `{!IsTriangular C}
    (f : A -> B -> C).

  Global Instance lipschitz_uncurry (L1 L2 : Qpos)
    `{!forall x, IsLipschitz (f x) L1} `{!forall y, IsLipschitz (fun x => f x y) L2}
    : IsLipschitz (fun p : A * B => f (fst p) (snd p)) (qpos_plus L1 L2).
  Proof.
    intros e [u1 u2] [v1 v2] [xi1 xi2]. cbn in xi1, xi2 |- *.
    assert (r : qpos_plus (qpos_mult L1 e) (qpos_mult L2 e) = qpos_mult (qpos_plus L1 L2) e)
      by (apply path_qpos; cbn; q_ring).
    rewrite <- r.
    exact (within_triangular _ (f u1 v2) _ _ _
             (lipschitz (f u1) L1 xi2) (lipschitz (fun x => f x v2) L2 xi1)).
  Qed.

  Lemma uniform_uncurry `{!IsRounded A} `{!IsRounded B} (mu mu' : Qpos -> Qpos)
    `{!forall x, IsUniform (f x) mu} `{!forall y, IsUniform (fun x => f x y) mu'}
    : IsUniform (fun p : A * B => f (fst p) (snd p))
        (fun e => qpos_min (mu (qpos_half e)) (mu' (qpos_half e))).
  Proof.
    intros e [u1 u2] [v1 v2] [xi1 xi2]. cbn in xi1, xi2 |- *.
    rewrite (qpos_split2 e).
    apply (within_triangular _ (f u1 v2)).
    - apply (uniform (f u1) mu).
      exact (within_le _ _ _ xi2 _ (Q_min_le_l _ _)).
    - apply (uniform (fun x => f x v2) mu').
      exact (within_le _ _ _ xi1 _ (Q_min_le_r _ _)).
  Qed.

End Uncurry.

Example lipschitz_uncurry_plus_Q
  : IsLipschitz (fun p : Q * Q => (fun x y : Q => x + y) (fst p) (snd p))
      (qpos_plus qpos_one qpos_one).
Proof.
  apply lipschitz_uncurry; intro; apply lipschitz_nonexpanding; intros e q r [a b];
    split; cbn in *; linarith.
Qed.

(** * 2. Pairs and projections *)

Section Pair.

  Context {A B : Type} `{Closeness A} `{Closeness B}.

  Global Instance nonexpanding_pair_l `{!IsPreMetric A} (x : A)
    : IsNonExpanding (fun y : B => (x, y)).
  Proof. intros e u v xi. exact (premetric_refl e x, xi). Qed.

  Global Instance nonexpanding_pair_r `{!IsPreMetric B} (y : B)
    : IsNonExpanding (fun x : A => (x, y)).
  Proof. intros e u v xi. exact (xi, premetric_refl e y). Qed.

  Global Instance nonexpanding_fst : IsNonExpanding (@fst A B).
  Proof. intros e u v xi. exact (fst xi). Qed.

  Global Instance nonexpanding_snd : IsNonExpanding (@snd A B).
  Proof. intros e u v xi. exact (snd xi). Qed.

End Pair.

(** * 3. Swapping and reassociating *)

Section ProdEquiv.

  Context {A B C : Type} `{Closeness A} `{Closeness B} `{Closeness C}.

  Global Instance nonexpanding_equiv_prod_symm : IsNonExpanding (equiv_prod_symm A B).
  Proof. intros e u v xi. exact (snd xi, fst xi). Qed.

  Global Instance nonexpanding_equiv_prod_symm_inv
    : IsNonExpanding (equiv_prod_symm A B)^-1.
  Proof. intros e u v xi. exact (snd xi, fst xi). Qed.

  Global Instance nonexpanding_equiv_prod_assoc : IsNonExpanding (equiv_prod_assoc A B C).
  Proof. intros e u v xi. exact ((fst xi, fst (snd xi)), snd (snd xi)). Qed.

  Global Instance nonexpanding_equiv_prod_assoc_inv
    : IsNonExpanding (equiv_prod_assoc A B C)^-1.
  Proof. intros e u v xi. exact (fst (fst xi), (snd (fst xi), snd xi)). Qed.

End ProdEquiv.

(** * 4. Maps of pairs, [functor_prod] *)

Section FunctorProd.

  Context {A B C D : Type} `{Closeness A} `{Closeness B} `{Closeness C} `{Closeness D}
    (f : A -> C) (g : B -> D).

  Global Instance nonexpanding_functor_prod `{!IsNonExpanding f} `{!IsNonExpanding g}
    : IsNonExpanding (functor_prod f g).
  Proof.
    intros e u v xi. exact (non_expanding f (fst xi), non_expanding g (snd xi)).
  Qed.

  Global Instance lipschitz_functor_prod `{!IsRounded C} `{!IsRounded D} (Lf Lg : Qpos)
    `{!IsLipschitz f Lf} `{!IsLipschitz g Lg}
    : IsLipschitz (functor_prod f g) (qpos_max Lf Lg).
  Proof.
    intros e u v xi. pose proof e.2 as he. split.
    - refine (within_le _ _ _ (lipschitz f Lf (fst xi)) _ _).
      exact (Q_mult_le_r _ _ _ (Q_lt_le _ _ he) (Q_le_max_l _ _)).
    - refine (within_le _ _ _ (lipschitz g Lg (snd xi)) _ _).
      exact (Q_mult_le_r _ _ _ (Q_lt_le _ _ he) (Q_le_max_r _ _)).
  Qed.

  Global Instance continuous_functor_prod `{!IsRounded A} `{!IsRounded B}
    `{!IsPremetricContinuous f} `{!IsPremetricContinuous g}
    : IsPremetricContinuous (functor_prod f g).
  Proof.
    intros u e.
    pose proof (premetric_continuous f (fst u) e) as m1.
    pose proof (premetric_continuous g (snd u) e) as m2.
    strip_truncations. destruct m1 as [d1 E1], m2 as [d2 E2].
    apply tr. exists (qpos_min d1 d2). intros v xi. split.
    - exact (E1 (fst v) (within_le _ _ _ (fst xi) _ (Q_min_le_l _ _))).
    - exact (E2 (snd v) (within_le _ _ _ (snd xi) _ (Q_min_le_r _ _))).
  Qed.

End FunctorProd.

Example nonexpanding_functor_prod_Q
  : IsNonExpanding (functor_prod (fun q : Q => q) (fun q : Q => q)) := _.
