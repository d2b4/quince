(** The Hahn–Banach theorem for any real normed space, with the prime
    filter principle as a hypothesis: a linear functional on a subspace
    [U], dominated there by [c · ‖·‖], extends to a linear functional on
    the whole space with the same bound.

    The finite stage gives, for each finite list
    [l] of vectors, the nonempty set [extension_set l] of maps linear
    and dominated on [U + span l] that agree with the functional on
    [U], and no finite meet of these sets is empty. The principle
    [HasPrimeFilters] on the subsets of [V -> R] then gives a lattice
    homomorphism [h] into [Bool] that is [true] on every one of them: an
    ultrafilter on the candidate maps. The extension takes [v] to the
    limit of [ψ v] along [h], the supremum of the [t] with
    [h {ψ | t ≤ ψ v} = true] ([ultra_limit]), so no choice is made
    beyond the principle. Linearity, the bound and the agreement each
    involve finitely many vectors and hold on one [extension_set l], and
    so pass to the limit.

    Written here. Axler, *Measure, Integration & Real Analysis* (2020),
    proves the Hahn–Banach Theorem 6.69, p. 179, by Zorn's lemma over
    the Extension Lemma 6.63, p. 178; this file proves its real case,
    with any [c ≥ 0] in place of Axler's [‖ψ‖], by the limit along a
    prime filter in place of Zorn's lemma. That the theorem follows from
    the Boolean prime ideal theorem is from memory (Luxemburg, 1962),
    not read; the route is original. The complex case is not here.

    Contents:
    1. Homomorphisms into [Bool] as ultrafilters
    2. The limit along a prime filter
    3. Linearity, agreement and the bound
    4. The theorem
    5. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations List Subsets LatticeHom Monoid.
From Quince.Reals Require Import Derived Inequalities Abs AbsTriangle Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module Subgroup Submodule ModuleHom.
From Quince.Functional Require Import Normed HahnBanachStep McShane HahnBanachFinite.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Homomorphisms into [Bool] as ultrafilters *)

(** A bounded lattice homomorphism [h] from the subsets of [X] into
    [Bool] marks the sets it sends to [true] as large: they are closed
    upwards and under meets, a constant set [{_ | P}] is large only when
    [P] holds, and of a set and its complement one is large. *)
Section Ultra.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type}
    (h : (X -> HProp) -> Bool) `{!IsBoundedLatticeHom h}.

  Lemma ultra_mono (A B : X -> HProp) (hA : h A = true) (s : subset A B) : h B = true.
  Proof.
    assert (e : A ⊓ B = A)
      by exact (path_subset _ _ (subset_meet_l A B) (fun x a => (a, s x a))).
    pose proof (latticehom_meet (f := h) A B) as m. rewrite e, hA in m. exact m^.
  Qed.

  Lemma ultra_meet (A B : X -> HProp) (hA : h A = true) (hB : h B = true) : h (A ⊓ B) = true.
  Proof. rewrite latticehom_meet, hA, hB. reflexivity. Qed.

  Lemma ultra_prop (P : HProp) (hP : h (fun _ => P) = true) : P.
  Proof.
    destruct (LEM P _) as [p | np]; [exact p |].
    assert (e : (fun _ : X => P) = ⊥)
      by exact (path_subset _ _ (fun _ p => np p) (fun _ q => Empty_rec q)).
    rewrite e, latticehom_bot in hP. destruct (false_ne_true hP).
  Qed.

  (** A proposition that holds at every point of a large set holds. *)
  Lemma ultra_elim (A : X -> HProp) (P : HProp) (hA : h A = true) (s : forall x, A x -> P)
    : P.
  Proof. exact (ultra_prop P (ultra_mono A _ hA s)). Qed.

  Lemma ultra_cases (A : X -> HProp) : (h A = true) + (h (complement A) = true).
  Proof.
    assert (e : A ⊔ complement A = ⊤).
    { refine (path_subset _ _ (fun _ _ => tt) _). intros x _.
      destruct (LEM (A x) _) as [a | na]; [exact (tr (inl a)) | exact (tr (inr na))]. }
    pose proof (latticehom_join (f := h) A (complement A)) as m.
    rewrite e, latticehom_top in m.
    destruct (h A); [left; reflexivity | right; exact m^].
  Qed.

End Ultra.

(** * 2. The limit along a prime filter *)

Section Limit.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (nrm : V -> R) `{!IsNormed V nrm}
    (c : R) (U : V -> Type) `{!IsSubmodule (R := R) U} (phi : V -> R)
    (h : ((V -> R) -> HProp) -> Bool) `{!IsBoundedLatticeHom h}
    (hE : forall l, h (extension_set nrm c U phi l) = true).

  (** The maps dominated at [v] form a large set, since
      [extension_set [v]] is large. *)
  Lemma ultra_dominated_at (v : V)
    : h (fun psi => Build_HProp (Rabs (psi v) ≤ c * nrm v)) = true.
  Proof.
    apply (ultra_mono h _ _ (hE (v :: nil))). intros psi p. strip_truncations.
    exact (snd (fst p) v (add_line_self nrm U v)).
  Qed.

  (** The [t] below [ψ v] for a large set of [ψ]. *)
  Definition ultra_set (v : V) : R -> HProp
    := fun t => Build_HProp (h (fun psi => Build_HProp (t ≤ psi v)) = true).

  Lemma ultra_set_bound (v : V) : bound (ultra_set v).
  Proof.
    refine (tr (c * nrm v; _)). intros t ht.
    refine (ultra_elim h _ (Build_HProp (t ≤ c * nrm v))
              (ultra_meet h _ _ ht (ultra_dominated_at v)) _).
    intros psi [p q]. pose proof (Rle_abs (psi v)). cbn in *. linarith.
  Qed.

  Lemma ultra_set_inhabited (v : V) : merely {t : R & ultra_set v t}.
  Proof.
    refine (tr (- (c * nrm v); _)). apply (ultra_mono h _ _ (ultra_dominated_at v)).
    intros psi p. exact (fst (Rabs_le_bounds _ _ p)).
  Qed.

  Definition ultra_limit (v : V) : R
    := (completeness (ultra_set v) (ultra_set_bound v) (ultra_set_inhabited v)).1.

  Lemma ultra_limit_ge (v : V) (t : R) (ht : ultra_set v t) : t ≤ ultra_limit v.
  Proof.
    exact (fst (completeness (ultra_set v) (ultra_set_bound v) (ultra_set_inhabited v)).2 t ht).
  Qed.

  Lemma ultra_limit_le (v : V) (m : R) (hm : forall t, ultra_set v t -> t ≤ m)
    : ultra_limit v ≤ m.
  Proof.
    exact (snd (completeness (ultra_set v) (ultra_set_bound v) (ultra_set_inhabited v)).2 m hm).
  Qed.

  (** The maps within [e] of the limit at [v] form a large set: below
      [L - e] the large sets would make [L - e] an upper bound, and above
      [L + e] they would put [L + e] in [ultra_set v]. *)
  Lemma ultra_limit_near (v : V) (e : R) (he : 0 < e)
    : h (fun psi => Build_HProp (Rabs (psi v - ultra_limit v) < e)) = true.
  Proof.
    set (L := ultra_limit v).
    assert (lo : h (fun psi => Build_HProp (L - e < psi v)) = true).
    { destruct (ultra_cases h (fun psi => Build_HProp (L - e < psi v))) as [p | p];
        [exact p |].
      assert (b : L ≤ L - e).
      { apply ultra_limit_le. intros t ht.
        refine (ultra_elim h _ (Build_HProp (t ≤ L - e)) (ultra_meet h _ _ ht p) _).
        intros psi [q r]. cbn in q, r |- *.
        destruct (Rle_lt_dec (psi v) (L - e)) as [s | s]; [linarith | destruct (r s)]. }
      assert (f : Empty) by linarith. destruct f. }
    assert (hi : h (fun psi => Build_HProp (psi v < L + e)) = true).
    { destruct (ultra_cases h (fun psi => Build_HProp (psi v < L + e))) as [p | p];
        [exact p |].
      assert (b : L + e ≤ L).
      { apply ultra_limit_ge. refine (ultra_mono h _ _ p _).
        intros psi r. cbn in r |- *.
        destruct (Rle_lt_dec (L + e) (psi v)) as [s | s]; [exact s | destruct (r s)]. }
      assert (f : Empty) by linarith. destruct f. }
    refine (ultra_mono h _ _ (ultra_meet h _ _ lo hi) _).
    intros psi [q r]. cbn in q, r |- *. apply Rabs_def1; linarith.
  Qed.

  (** * 3. Linearity, agreement and the bound *)

  Theorem ultra_limit_on (u : V) (hu : U u) : ultra_limit u = phi u.
  Proof.
    assert (b : forall e, 0 < e -> Rabs (ultra_limit u - phi u) < e).
    { intros e he.
      refine (ultra_elim h _ (Build_HProp _)
                (ultra_meet h _ _ (ultra_limit_near u e he) (hE nil)) _).
      intros psi [q p]. strip_truncations. cbn in q, p |- *. rewrite <- (snd p u hu).
      rewrite Rabs_minus_sym. exact q. }
    apply Rle_antisym; apply Rle_of_le_plus; intros e he;
      destruct (Rabs_def2 _ _ (b e he)); linarith.
  Qed.

  Theorem ultra_limit_dominated (v : V) : Rabs (ultra_limit v) ≤ c * nrm v.
  Proof.
    apply Rle_of_le_plus. intros e he.
    refine (ultra_elim h _ (Build_HProp _)
              (ultra_meet h _ _ (ultra_limit_near v e he) (ultra_dominated_at v)) _).
    intros psi [q p]. cbn in q, p |- *.
    destruct (Rabs_def2 _ _ q), (Rabs_le_bounds _ _ p). apply Rabs_le; linarith.
  Qed.

  (** Near [v], [w] and [a v + b w] at once, a map of
      [extension_set [v; w]] is linear on a subspace holding [v] and
      [w], so the limit misses linearity by at most [(1 + |a| + |b|) δ]
      for every [δ > 0]. *)
  Theorem ultra_limit_linear (hc : 0 ≤ c) (a b : R) (v w : V)
    : ultra_limit (scalar a v + scalar b w) = a * ultra_limit v + b * ultra_limit w.
  Proof.
    set (z := scalar a v + scalar b w).
    assert (bd : forall d, 0 < d
              -> Rabs (ultra_limit z - (a * ultra_limit v + b * ultra_limit w))
                 ≤ (1 + Rabs a + Rabs b) * d).
    { intros d hd.
      refine (ultra_elim h _ (Build_HProp _) (ultra_meet h _ _
        (ultra_meet h _ _ (ultra_limit_near v d hd) (ultra_limit_near w d hd))
        (ultra_meet h _ _ (ultra_limit_near z d hd) (hE (v :: w :: nil)))) _).
      intros psi [[qv qw] [qz p]]. strip_truncations. cbn in qv, qw, qz, p |- *.
      pose proof (fst (fst p) a b v w (add_line_self nrm (add_line U w) v)
                    (add_line_incl _ _ _ (add_line_self nrm U w))) as e.
      pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos a) (Rlt_le_incl _ _ qv)) as ba.
      pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos b) (Rlt_le_incl _ _ qw)) as bb.
      rewrite <- Rabs_mult in ba, bb.
      destruct (Rabs_le_bounds _ _ ba), (Rabs_le_bounds _ _ bb), (Rabs_def2 _ _ qz).
      change (scalar a v + scalar b w) with z in e.
      apply Rabs_le; linarith. }
    assert (hK : 0 ≤ 1 + Rabs a + Rabs b)
      by (pose proof (Rabs_pos a); pose proof (Rabs_pos b); linarith).
    pose proof (eq_zero_of_abs_le_mult c hc _ _ hK bd) as e0.
    apply Rle_antisym; linarith.
  Qed.

  Theorem ultra_limit_modulehom (hc : 0 ≤ c) : IsModuleHom (R := R) ultra_limit.
  Proof.
    snapply Build_IsModuleHom.
    - intros v w. pose proof (ultra_limit_linear hc 1 1 v w) as e.
      rewrite !scalar_one in e. refine (e @ _). apply Rle_antisym; linarith.
    - intros r v. pose proof (ultra_limit_linear hc r 0 v 0) as e.
      rewrite scalar_zero_l, (monoid_unit_r (op := plus)) in e. refine (e @ _).
      change (r * ultra_limit v + 0 * ultra_limit 0 = r * ultra_limit v).
      apply Rle_antisym; linarith.
  Qed.

End Limit.

(** * 4. The theorem *)

Section Main.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (nrm : V -> R) `{!IsNormed V nrm}
    (c : R) (hc : 0 ≤ c) (U : V -> Type) `{!IsSubmodule (R := R) U} (phi : V -> R)
    (lp : linear_on U phi) (dp : dominated_on nrm c U phi).

  (** Hahn–Banach, real case, from the prime filter principle on the
      subsets of [V -> R]. *)
  Theorem hahn_banach_prime `{!HasPrimeFilters ((V -> R) -> HProp)}
    : merely {Phi : V -> R & prod (prod (IsModuleHom (R := R) Phi)
                                        (forall u, U u -> Phi u = phi u))
                                  (forall v, Rabs (Phi v) ≤ c * nrm v)}.
  Proof.
    pose proof (prime_filter_above (list V) (extension_set nrm c U phi)
                  (extension_set_meet nrm c hc U phi lp dp)) as p.
    strip_truncations. destruct p as [h [hh hE]].
    exact (tr (ultra_limit nrm c U phi h hE;
               ((ultra_limit_modulehom nrm c U phi h hE hc, ultra_limit_on nrm c U phi h hE),
                ultra_limit_dominated nrm c U phi h hE))).
  Qed.

End Main.

(** * 5. Examples *)

Section Examples.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (nrm : V -> R) `{!IsNormed V nrm}
    (c : R) (U : V -> Type) `{!IsSubmodule (R := R) U} (phi : V -> R)
    (h : ((V -> R) -> HProp) -> Bool) `{!IsBoundedLatticeHom h}
    (hE : forall l, h (extension_set nrm c U phi l) = true).

  (** Membership in [ultra_set] is a value of [h], by computation. *)
  Example ultra_set_at (v : V) (t : R)
    : ultra_set h v t = Build_HProp (h (fun psi => Build_HProp (t ≤ psi v)) = true)
    := idpath.

  (** The limit at [0 ∈ U] is [φ 0]. *)
  Example ultra_limit_at_zero : ultra_limit nrm c U phi h hE 0 = phi 0
    := ultra_limit_on nrm c U phi h hE 0 (subgroup_unit U).

End Examples.
