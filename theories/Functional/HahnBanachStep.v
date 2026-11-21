(** One step of the Hahn–Banach extension: a linear functional on a
    subspace [U] of a real normed space, dominated there by [c · ‖·‖],
    extends to [U + Rh] with the same bound.

    A functional on a subspace is a total map [V -> R] that is linear on
    [U] ([linear_on]) and bounded there ([dominated_on]), so that two
    extensions compare as maps on [V]. [add_line U h] is the subspace
    [U + Rh]. The value of the extension at [h] is the supremum of
    Axler's lower bounds ([extension_constant]); the extension itself
    ([extend_line]) decides by [ExcludedMiddle] whether [h] lies in [U]
    and whether a vector lies in [U + Rh], and reads the unique
    coordinates [u + a h] off the mere decomposition.

    Written here, following Axler, *Measure, Integration & Real
    Analysis* (2020), 6.63 (Extension Lemma) and its proof through 6.64,
    6.65 and 6.66, p. 178. Axler bounds by [‖ψ‖] and assumes
    [h ∉ U]; here the bound is any [c ≥ 0], and [h ∈ U] is allowed, the
    extension then being [ψ] itself.

    Contents:
    1. Functionals on a subspace
    2. The subspace [U + Rh]
    3. The value at [h]
    4. The extension
    5. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Monoid Group CRingTactic.
From Quince.Reals Require Import Axioms Inequalities Abs AbsTriangle Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module Subgroup Submodule.
From Quince.Functional Require Import Normed NormedInstances.

Local Open Scope hierarchy_scope.

Section Subspace.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {V : Type} `{Plus V, Zero V, Neg V, Scalar R V}
    `{!IsLeftModule R V}.

  (** * 1. Functionals on a subspace *)

  Definition linear_on (U : V -> Type) (phi : V -> R) : Type
    := forall (a b : R) (u v : V), U u -> U v
       -> phi (scalar a u + scalar b v) = a * phi u + b * phi v.

  Lemma linear_on_scalar (U : V -> Type) (phi : V -> R) (lp : linear_on U phi)
    (a : R) (u : V) (hu : U u) : phi (scalar a u) = a * phi u.
  Proof.
    pose proof (lp a 0 u u hu hu) as e. rewrite scalar_zero_l, monoid_unit_r in e.
    refine (e @ _). cring_paths.
  Qed.

  Lemma linear_on_minus (U : V -> Type) (phi : V -> R) (lp : linear_on U phi)
    (u v : V) (hu : U u) (hv : U v) : phi (u - v) = phi u - phi v.
  Proof.
    pose proof (lp 1 (- 1) u v hu hv) as e. rewrite scalar_one, scalar_neg_l, scalar_one in e.
    refine (e @ _). cring_paths.
  Qed.

  (** * 2. The subspace [U + Rh] *)

  Definition add_line (U : V -> Type) (h : V) (v : V) : Type
    := merely {u : V & {a : R & prod (U u) (v = u + scalar a h)}}.

  Lemma add_line_incl (U : V -> Type) (h u : V) (hu : U u) : add_line U h u.
  Proof.
    exact (tr (u; 0; (hu, (ap (plus u) (scalar_zero_l h) @ monoid_unit_r u)^))).
  Qed.

  Global Instance issubmodule_add_line (U : V -> Type) `{!IsSubmodule (R := R) U} (h : V)
    : IsSubmodule (R := R) (add_line U h).
  Proof.
    apply issubmodule_criterion; [exact _ | exact (add_line_incl U h 0 (subgroup_unit U)) | |].
    - intros m m' pm pm'. strip_truncations.
      destruct pm as [u [a [hu e]]], pm' as [u' [a' [hu' e']]].
      refine (tr (u + u'; a + a'; (subgroup_op U u u' hu hu', _))).
      rewrite e, e', scalar_plus_l. exact (abgroup_interchange _ _ _ _).
    - intros r m pm. strip_truncations. destruct pm as [u [a [hu e]]].
      refine (tr (scalar r u; r * a; (submodule_scalar U r u hu, _))).
      rewrite e, scalar_plus_r, scalar_mult. reflexivity.
  Qed.

  (** When [h ∈ U], [U + Rh] is [U]. *)
  Lemma add_line_in (U : V -> Type) `{!IsSubmodule (R := R) U} (h : V) (hh : U h)
    (v : V) (p : add_line U h v) : U v.
  Proof.
    revert p. apply Trunc_rec. intros [u [a [hu e]]]. rewrite e.
    exact (subgroup_op U _ _ hu (submodule_scalar U a h hh)).
  Qed.

  (** When [h ∉ U], the coefficient of [h] is unique. *)
  Lemma add_line_unique
    (U : V -> Type) `{!IsSubmodule (R := R) U} (h : V) (nh : ~ U h)
    (u u' : V) (a a' : R) (hu : U u) (hu' : U u') (e : u + scalar a h = u' + scalar a' h)
    : a = a'.
  Proof.
    destruct (LEM (a - a' = 0) _) as [z|nz].
    - transitivity ((a - a') + a'); [cring_paths |]. rewrite z. cring_paths.
    - apply Empty_rec, nh.
      assert (w : scalar (a - a') h = - (u - u')).
      { apply group_inv_unique. rewrite scalar_plus_l, scalar_neg_l.
        rewrite <- abgroup_minus_interchange, e. exact (group_inv_r _). }
      assert (hw : U (scalar (a - a') h)).
      { rewrite w. exact (subgroup_inv U _ (subgroup_op U _ _ hu (subgroup_inv U _ hu'))). }
      pose proof (submodule_scalar U (inv (a - a')) _ hw) as hh. rewrite <- scalar_mult in hh.
      assert (one : inv (a - a') * (a - a') = 1).
      { transitivity ((a - a') * inv (a - a')); [cring_paths | exact (Rinv_l _ nz)]. }
      rewrite one, scalar_one in hh. exact hh.
  Qed.

  (** So the decomposition [v = u + a h] is a proposition, and can be read
      off its mere existence. *)
  Lemma ishprop_add_line_coord (U : V -> Type) `{!IsSubmodule (R := R) U} (h : V)
    (nh : ~ U h) (v : V) : IsHProp {u : V & {a : R & prod (U u) (v = u + scalar a h)}}.
  Proof.
    apply hprop_allpath. intros [u [a [hu e]]] [u' [a' [hu' e']]].
    destruct (add_line_unique U h nh u u' a a' hu hu' (e^ @ e')).
    destruct (group_cancel_r _ _ _ (e^ @ e')).
    apply (ap (fun x => (u; x))), (ap (fun x => (a; x))), path_prod; apply path_ishprop.
  Qed.

  Definition add_line_coord (U : V -> Type) `{!IsSubmodule (R := R) U} (h : V)
    (nh : ~ U h) (v : V) (p : add_line U h v)
    : {u : V & {a : R & prod (U u) (v = u + scalar a h)}}
    := Trunc_rec (IsTrunc0 := ishprop_add_line_coord U h nh v) idmap p.

End Subspace.

Section Extension.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (nrm : V -> R) `{!IsNormed V nrm}
    (c : R) (hc : 0 ≤ c).

  Definition dominated_on (U : V -> Type) (phi : V -> R) : Type
    := forall u, U u -> Rabs (phi u) ≤ c * nrm u.

  (** * 3. The value at [h] *)

  Context (U : V -> Type) `{!IsSubmodule (R := R) U} (phi : V -> R)
    (lp : linear_on U phi) (dp : dominated_on U phi) (h : V).

  (** Axler's 6.66, before the supremum and the infimum are taken. *)
  Lemma extension_gap (f g : V) (hf : U f) (hg : U g)
    : - (c * nrm (f + h)) - phi f ≤ c * nrm (g + h) - phi g.
  Proof.
    assert (hgf : U (g - f)) by exact (subgroup_op U _ _ hg (subgroup_inv U _ hf)).
    pose proof (linear_on_minus U phi lp g f hg hf) as e1.
    pose proof (dp _ hgf) as b1.
    pose proof (Rle_abs (phi (g - f))) as b0.
    assert (b2 : nrm (g - f) ≤ nrm (g + h) + nrm (f + h)).
    { rewrite <- (normed_neg Rabs nrm (f + h)).
      assert (p : (g + h) + - (f + h) = g - f).
      { rewrite abgroup_minus_interchange, group_inv_r, monoid_unit_r. reflexivity. }
      rewrite <- p. exact (normed_triangle (abs := Rabs) _ _). }
    assert (b3 : c * nrm (g - f) ≤ c * (nrm (g + h) + nrm (f + h))).
    { apply Rmult_le_compat_l; assumption. }
    rewrite e1 in b0, b1. linarith.
  Qed.

  Definition extension_lower (r : R) : HProp
    := Build_HProp (merely {f : V & prod (U f) (r = - (c * nrm (f + h)) - phi f)}).

  Lemma extension_constant
    : {a : R & forall u, U u -> Rabs (phi u + a) ≤ c * nrm (u + h)}.
  Proof.
    assert (h0 : U 0) by exact (subgroup_unit U).
    assert (bd : bound extension_lower).
    { refine (tr (c * nrm (0 + h) - phi 0; _)). intros r. apply Trunc_rec.
      intros [f [hf e]]. rewrite e. exact (extension_gap f 0 hf h0). }
    destruct (completeness extension_lower bd (tr (_; tr (0; (h0, idpath)))))
      as [m [mub mleast]].
    exists m. intros u hu.
    assert (lo : - (c * nrm (u + h)) - phi u ≤ m) by exact (mub _ (tr (u; (hu, idpath)))).
    assert (hi : m ≤ c * nrm (u + h) - phi u).
    { apply mleast. intros r. apply Trunc_rec. intros [f [hf e]]. rewrite e.
      exact (extension_gap f u hf hu). }
    apply Rabs_le; linarith.
  Defined. (* data: the value at [h], which [extend_line] reads *)

  (** Axler's 6.64: the bound at [u + a h], from the one at [a = 1] by
      scaling [u] by [a⁻¹]. *)
  Lemma extension_constant_scaled (u : V) (a : R) (hu : U u)
    : Rabs (phi u + a * extension_constant.1) ≤ c * nrm (u + scalar a h).
  Proof.
    destruct extension_constant as [k hk]; cbn.
    destruct (LEM (a = 0) _) as [z | nz].
    { rewrite z, scalar_zero_l, (monoid_unit_r (op := plus) u).
      assert (q : phi u + 0 * k = phi u) by cring_paths. rewrite q. exact (dp u hu). }
    set (w := scalar (inv a) u).
    assert (hw : U w) by exact (submodule_scalar U _ u hu).
    assert (eu : u = scalar a w).
    { unfold w. rewrite <- scalar_mult, (Rinv_l _ nz), scalar_one. reflexivity. }
    assert (ep : phi u + a * k = a * (phi w + k)).
    { rewrite eu, (linear_on_scalar U phi lp a w hw). cring_paths. }
    assert (en : nrm (u + scalar a h) = Rabs a * nrm (w + h)).
    { rewrite eu, <- scalar_plus_r. exact (normed_scalar (abs := Rabs) _ _). }
    rewrite ep, en, Rabs_mult.
    pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos a) (hk w hw)) as b.
    refine (transport (fun x => _ ≤ x) _ b). cring_paths.
  Qed.

  (** * 4. The extension *)

  (** [ψ] itself when [h ∈ U]; otherwise [u + a h ↦ ψ u + a k] on
      [U + Rh], with [k] the value of [extension_constant], and [0] off it. *)
  Definition extend_line : V -> R
    := match LEM (U h) _ with
       | inl _ => phi
       | inr nh => fun v =>
           match LEM (add_line U h v) _ with
           | inl p => let d := add_line_coord U h nh v p in
                      phi d.1 + d.2.1 * extension_constant.1
           | inr _ => 0
           end
       end.

  Lemma extend_line_in (hh : U h) (v : V) : extend_line v = phi v.
  Proof.
    unfold extend_line. destruct (LEM (U h) _) as [_ | nh]; [reflexivity | contradiction].
  Qed.

  Lemma extend_line_on_line (nh : ~ U h) (u : V) (a : R) (hu : U u)
    : extend_line (u + scalar a h) = phi u + a * extension_constant.1.
  Proof.
    unfold extend_line. destruct (LEM (U h) _) as [hh | nh']; [contradiction |].
    destruct (LEM (add_line U h (u + scalar a h)) _) as [p | np].
    - cbn. destruct (add_line_coord U h nh' _ p) as [u' [a' [hu' e]]]. cbn.
      destruct (add_line_unique U h nh u u' a a' hu hu' e).
      destruct (group_cancel_r _ _ _ e). reflexivity.
    - destruct (np (tr (u; a; (hu, idpath)))).
  Qed.

  Theorem extend_line_on (u : V) (hu : U u) : extend_line u = phi u.
  Proof.
    destruct (LEM (U h) _) as [hh | nh]; [exact (extend_line_in hh u) |].
    refine (ap extend_line (ap (plus u) (scalar_zero_l h) @ monoid_unit_r u)^ @ _).
    refine (extend_line_on_line nh u 0 hu @ _). cring_paths.
  Qed.

  Theorem extend_line_linear : linear_on (add_line U h) extend_line.
  Proof.
    intros a b v w pv pw.
    destruct (LEM (U h) _) as [hh | nh].
    { rewrite !(extend_line_in hh).
      exact (lp a b v w (add_line_in U h hh v pv) (add_line_in U h hh w pw)). }
    unfold add_line in pv, pw. strip_truncations.
    destruct pv as [u1 [a1 [hu1 e1]]], pw as [u2 [a2 [hu2 e2]]].
    assert (e : scalar a v + scalar b w
                = (scalar a u1 + scalar b u2) + scalar (a * a1 + b * a2) h).
    { rewrite e1, e2, !scalar_plus_r, scalar_plus_l, !scalar_mult.
      exact (abgroup_interchange _ _ _ _). }
    assert (hu : U (scalar a u1 + scalar b u2))
      by exact (subgroup_op U _ _ (submodule_scalar U a u1 hu1) (submodule_scalar U b u2 hu2)).
    rewrite e, e1, e2, (extend_line_on_line nh _ _ hu1), (extend_line_on_line nh _ _ hu2),
      (extend_line_on_line nh _ _ hu), (lp a b u1 u2 hu1 hu2).
    cring_paths.
  Qed.

  Theorem extend_line_dominated : dominated_on (add_line U h) extend_line.
  Proof.
    intros v pv.
    destruct (LEM (U h) _) as [hh | nh].
    { rewrite (extend_line_in hh). exact (dp v (add_line_in U h hh v pv)). }
    unfold add_line in pv. strip_truncations. destruct pv as [u [a [hu e]]].
    rewrite e, (extend_line_on_line nh _ _ hu). exact (extension_constant_scaled u a hu).
  Qed.

  (** Axler's 6.63, with the bound [c] for [‖ψ‖]. *)
  Definition extension_lemma
    : {phi' : V -> R & prod (prod (linear_on (add_line U h) phi')
        (dominated_on (add_line U h) phi')) (forall u, U u -> phi' u = phi u)}
    := (extend_line; ((extend_line_linear, extend_line_dominated), extend_line_on)).

End Extension.

(** * 5. Examples *)

Section Examples.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (nrm : V -> R) `{!IsNormed V nrm}
    (U : V -> Type) `{!IsSubmodule (R := R) U}.

  (** The zero functional is linear on any subspace, and dominated there
      by any [c ≥ 0]. *)
  Example linear_on_zero : linear_on U (fun _ => 0).
  Proof. intros a b u v _ _. cring_paths. Qed.

  Example dominated_on_zero (c : R) (hc : 0 ≤ c) : dominated_on nrm c U (fun _ => 0).
  Proof.
    intros u _. rewrite Rabs_R0. pose proof (normed_nonneg (abs := Rabs) u).
    exact (Rmult_le_pos _ _ hc X).
  Qed.

  (** [h] lies in [U + Rh], as [0 + 1 h]. *)
  Example add_line_self (h : V) : add_line U h h
    := tr (0; 1; (subgroup_unit U, (monoid_unit_l h)^ @ ap (plus 0) (scalar_one h)^)).

  (** The coordinates of [u + a h], read off the decomposition itself, by
      computation. *)
  Example add_line_coord_tr (h : V) (nh : ~ U h) (u : V) (a : R) (hu : U u)
    : add_line_coord U h nh (u + scalar a h) (tr (u; a; (hu, idpath))) = (u; a; (hu, idpath))
    := idpath.

  (** The lower bound at [f = 0] belongs to the set whose supremum is the
      value at [h]. *)
  Example extension_lower_zero (c : R) (phi : V -> R) (h : V)
    : extension_lower nrm c U phi h (- (c * nrm (0 + h)) - phi 0)
    := tr (0; (subgroup_unit U, idpath)).

  (** For [h = 0], already in [U], the extension is [ψ] itself, and
      [extension_lemma] packages [extend_line]. *)
  Example extend_line_zero (c : R) (hc : 0 ≤ c) (phi : V -> R) (lp : linear_on U phi)
    (dp : dominated_on nrm c U phi) (v : V)
    : extend_line nrm c hc U phi lp dp 0 v = phi v
    := extend_line_in nrm c hc U phi lp dp 0 (subgroup_unit U) v.

  Example extension_lemma_map (c : R) (hc : 0 ≤ c) (phi : V -> R) (lp : linear_on U phi)
    (dp : dominated_on nrm c U phi) (h : V)
    : (extension_lemma nrm c hc U phi lp dp h).1 = extend_line nrm c hc U phi lp dp h
    := idpath.

End Examples.
