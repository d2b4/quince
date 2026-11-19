(** Smooth partitions of unity indexed by the cover, the last step of
    Michor's Theorem 1.5. Given a sequence [ρₖ], locally finite with
    sum [1], and labels [α : nat -> option J] such that [ρₖ] is a bump
    in [W j] when [α k = Some j] and [0] when [α k = None], Michor's
    [φ_j = Σ_{k : α k = j} ρₖ] ([cover_fun]) is a locally finite sum
    (Differential/LocalSum), a bump in [W j], and near each point
    [φ_j = 0] for [j] off the list of labels below some [N]
    (Differential/LabelSum), over which [Σ φ_j = 1]
    ([IsLocallySumOneOn]). With Differential/Partition this gives
    [smooth_partition_of_unity_cover]. Examples: the constant [1] on
    one index sums locally to [1]; with every label [j], [1, 0, 0, ...]
    gives [φ_j = 1].

    Original, following Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), author's PDF, the end of
    the proof of Theorem 1.5 (p. 5).

    Contents:
    1. Locally summing to one over a list
    2. The partition indexed by the cover

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders Subsets RangeSum
  Projective List CRingTactic.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space FilterLimit Base Compact Interior.
From Quince.Differential Require Import Atlas BumpCover LocalSum Partition LabelSum.

Local Open Scope hierarchy_scope.

(** * 1. Locally summing to one over a list *)

Section Cover.

  (** Near each point, [rho j = 0] off a list [l], and [rho] summed
      over [l] is [1]. *)
  Definition IsLocallySumOneOn {M : Type} {H0 : Open M} {J : Type} (rho : J -> M -> R) : Type
    := forall x, merely {O : M -> HProp & {l : list J & (is_open O * O x
         * (forall j y, O y -> ~ InList j l -> rho j y = 0)
         * (forall y, O y -> list_sum (list_map (fun j => rho j y) l) = 1))%type}}.

  Example islocallysumoneon_unit `{ua : Univalence}
      {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      : IsLocallySumOneOn (fun (_ : Unit) (_ : M) => 1).
  Proof.
    intro x. refine (tr (⊤; (cons tt nil; (open_top, tt, fun j _ _ nl => _, fun _ _ => _)))).
    - destruct j. destruct (nl (inl idpath)).
    - change (1 + 0 = 1). cring_paths.
  Qed.

  (** Finitely many open neighbourhoods of [x] meet in one. *)
  Lemma open_meet_below
      {M : Type} {H0 : Open M} `{H1 : !IsTopology M} (x : M) (P : nat -> M -> Type) (N : nat)
    (h : forall k, (k < N)%nat -> merely {U : M -> HProp & (is_open U * U x
                                   * (forall z, U z -> P k z))%type})
    : merely {U : M -> HProp & (is_open U * U x * (forall k z, (k < N)%nat -> U z -> P k z))%type}.
  Proof.
    induction N as [| N IH].
    - exact (tr (⊤; (open_top, tt, fun k z hk _ => Empty_rec (not_lt_zero_r _ hk)))).
    - pose proof (IH (fun k hk => h k (leq_succ_r hk))) as u. pose proof (h N (leq_refl _)) as v.
      strip_truncations. destruct u as [U [[oU ux] hU]], v as [V [[oV vx] hV]].
      refine (tr (U ⊓ V; (open_meet U V oU oV, (ux, vx), _))).
      intros k z hk [uz vz]. destruct (leq_succ_dichotomy hk) as [p | p].
      + destruct (path_nat_succ _ _ p)^. exact (hV z vz).
      + exact (hU k z p uz).
  Qed.

  (** * 2. The partition indexed by the cover *)

  Lemma label_locally_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} {J : Type} `{IsHSet0 : !IsHSet J} (rho : nat -> M -> R)
      (hr : IsLocallySumOne rho) (a : nat -> option J)
      (j : J) : IsLocallyFinite (fun k z => label_mask a j k * rho k z).
  Proof.
    intro x. pose proof (hr x) as h. strip_truncations. destruct h as [O [N [[[oO ox] hz] _]]].
    refine (tr (O; (N; (oO, ox, fun m y oy hm => _)))).
    rewrite (hz m y oy hm). cring_paths.
  Qed.

  (** Michor's [φ_j = Σ_{k : α k = j} ρₖ]. *)
  Definition cover_fun `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} {J : Type} `{IsHSet0 : !IsHSet J} (rho : nat -> M -> R)
      (hr : IsLocallySumOne rho) (a : nat -> option J) (j : J) : M -> R
    := lf_sum (fun k z => label_mask a j k * rho k z) (label_locally_finite rho hr a j).

  (** Where [ρₘ = 0] for [m ≥ N], [φ_j] is a sum of [N] terms. *)
  Lemma cover_fun_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} {J : Type} `{IsHSet0 : !IsHSet J} (rho : nat -> M -> R)
      (hr : IsLocallySumOne rho) (a : nat -> option J) (j : J) (O : M -> HProp) (N : nat)
    (hz : forall m y, O y -> (N <= m)%nat -> rho m y = 0) (y : M) (oy : O y)
    : cover_fun rho hr a j y = sum_range (fun k => label_mask a j k * rho k y) N.
  Proof.
    refine (lf_sum_eq _ _ O N (fun m z oz hm => _) y oy).
    rewrite (hz m z oz hm). cring_paths.
  Qed.

  Lemma cover_fun_smooth `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc} {J : Type}
      `{IsHSet0 : !IsHSet J} (rho : nat -> M -> R) (hs : forall k, IsSmoothFunction psi Vc (rho k))
      (hr : IsLocallySumOne rho) (a : nat -> option J)
      (j : J) : IsSmoothFunction psi Vc (cover_fun rho hr a j).
  Proof.
    refine (issmoothfunction_lf_sum Uc phi psi Vc _ _ (fun k => _)).
    exact (issmoothfunction_mult Uc phi psi Vc _ _ (issmoothfunction_const Uc phi psi Vc _) (hs k)).
  Qed.

  Lemma cover_fun_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} {J : Type} `{IsHSet0 : !IsHSet J} (rho : nat -> M -> R)
      (h0 : forall k z, 0 ≤ rho k z) (hr : IsLocallySumOne rho) (a : nat -> option J)
      (j : J) (z : M) : 0 ≤ (cover_fun rho hr a) j z.
  Proof.
    pose proof (hr z) as h. strip_truncations. destruct h as [O [N [[[oO oz] hz] _]]].
    rewrite (cover_fun_eq rho hr a j O N hz z oz).
    exact (sum_range_nonneg _ N (fun k _ => Rmult_le_pos _ _ (label_mask_nonneg a j k) (h0 k z))).
  Qed.

  (** [φ_j] vanishes off the closure of where it is not [0], a closed
      set inside [W j]. *)
  Lemma cover_fun_support `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M} {n : nat} {I : Type}
      (psi : I -> fvec (R := R) n -> M) (Vc : I -> fvec (R := R) n -> HProp) {J : Type}
      `{IsHSet0 : !IsHSet J} (W : J -> M -> HProp) (rho : nat -> M -> R) (hr : IsLocallySumOne rho)
      (a : nat -> option J)
      (ha : forall k, match a k with
                    | Some j => IsBumpIn psi Vc (W j) (rho k)
                    | None => forall z, rho k z = 0
                    end)
      (j : J)
    : merely {K : M -> HProp
        & (closed K * subset K (W j) * (forall z, ~ K z -> (cover_fun rho hr a) j z = 0))%type}.
  Proof.
    pose (Z := fun z => Build_HProp (cover_fun rho hr a j z = 0)).
    assert (nK : forall x, ~ complement (interior Z) x -> interior Z x).
    { intros x nk. destruct (LEM (interior Z x) _) as [h | h]; [exact h | destruct (nk h)]. }
    refine (tr (complement (interior Z); (_, _, fun z nk => interior_subset Z z (nK z nk)))).
    - exact (open_ext _ _ (fun x i ni => ni i) nK (open_interior Z)).
    - intros x kx. destruct (LEM (W j x) _) as [w | nw]; [exact w |].
      apply Empty_rec, kx, neighborhood_interior.
      pose proof (hr x) as h. strip_truncations. destruct h as [O [N [[[oO ox] hz] _]]].
      assert (u : merely {U : M -> HProp & (is_open U * U x
                    * (forall k z, (k < N)%nat -> U z
                         -> (label_mask a j k * rho k z)%hierarchy = 0))%type}).
      { apply open_meet_below. intros k _. pose proof (ha k) as hk. unfold label_mask. revert hk.
        destruct (a k) as [i |]; intro hk.
        - destruct (LEM (i = j) _) as [p | np].
          + destruct p. pose proof (snd hk) as c. strip_truncations. destruct c as [C [[cC sC] hC]].
            refine (tr (complement C; (cC, fun cx => nw (sC x cx), fun z cz => _))).
            rewrite (hC z cz). cring_paths.
          + refine (tr (⊤; (open_top, tt, fun z _ => _))).
            rewrite (label_delta_neq i j np). cring_paths.
        - refine (tr (⊤; (open_top, tt, fun z _ => _))). cring_paths. }
      strip_truncations. destruct u as [U [[oU ux] hU]].
      refine (tr (U ⊓ O; (open_meet U O oU oO, (ux, ox), fun z uoz => _))).
      change (cover_fun rho hr a j z = 0).
      refine (lf_sum_eq _ _ (U ⊓ O) 0 (fun m y uoy _ => _) z uoz).
      destruct (leq_dichotomy N m) as [hm | hm].
      + rewrite (hz m y (snd uoy) hm). cring_paths.
      + exact (hU m y hm (fst uoy)).
  Qed.

  (** Near each point, [φ_j = 0] off the labels below [N], and their
      [φ_j] sum to [Σ_{k < N} ρₖ = 1]. *)
  Theorem cover_fun_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) {J : Type} `{IsHSet0 : !IsHSet J} (W : J -> M -> HProp)
      (rho : nat -> M -> R) (hr : IsLocallySumOne rho) (a : nat -> option J)
      (ha : forall k, match a k with
                    | Some j => IsBumpIn psi Vc (W j) (rho k)
                    | None => forall z, rho k z = 0
                    end)
      : IsLocallySumOneOn (cover_fun rho hr a).
  Proof.
    intro x. pose proof (hr x) as h. strip_truncations. destruct h as [O [N [[[oO ox] hz] h1]]].
    destruct (label_list_spec a N) as [_ hl].
    refine (tr (O; (label_list a N; (oO, ox, fun j y oy nl => _, fun y oy => _)))).
    - refine (lf_sum_eq _ _ O 0 (fun m z oz _ => _) y oy).
      destruct (leq_dichotomy N m) as [hm | hm]; [rewrite (hz m z oz hm); cring_paths |].
      pose proof (hl m hm) as c. unfold label_mask. revert c.
      destruct (a m) as [i |]; intro c; [| cring_paths].
      destruct (LEM (i = j) _) as [p | np].
      + destruct p. destruct (R1_neq_R0 (c^ @ label_count_not_in _ i nl)).
      + rewrite (label_delta_neq i j np). cring_paths.
    - refine (_ @ h1 y oy).
      refine (ap (fun g => list_sum (list_map g (label_list a N)))
                (path_forall _ _ (fun j => (cover_fun_eq rho hr a) j O N hz y oy)) @ _).
      apply label_sum. intros k hk. pose proof (hl k hk) as c. pose proof (ha k) as b. revert c b.
      destruct (a k) as [i |]; intros c b; [exact c | exact (b y)].
  Qed.

End Cover.

(** With every label [j], [1, 0, 0, ...] gives [φ_j = 1]. *)
Example cover_fun_first `{lem : ExcludedMiddle} `{ua : Univalence} `{PropResizing} {M : Type}
  `{IsTopology M} {J : Type} `{IsHSet J} (j : J) (z : M)
  : cover_fun (fun k _ => match k with O => 1 | S _ => 0 end) islocallysumone_first
      (fun _ => Some j) j z = 1.
Proof.
  refine (cover_fun_eq _ islocallysumone_first _ j ⊤ 1 (fun m y _ hm => _) z tt @ _).
  - destruct m as [| m]; [destruct (not_lt_zero_r _ hm) | reflexivity].
  - change (0 + label_delta j j * 1 = 1). rewrite label_delta_eq. cring_paths.
Qed.

(** Michor's Theorem 1.5: an open cover of a Hausdorff manifold with a
    countable base has a smooth partition of unity indexed by the
    cover, each [ρ_j] a bump in [W j]. *)
Theorem smooth_partition_of_unity_cover `{lem : ExcludedMiddle} `{ua : Univalence} `{PropResizing}
  {M : Type} `{IsTopology M} `{!IsHausdorff M} {n : nat} {I : Type}
  (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
  (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
  `{HasTrChoice 0 nat} `{!IsSecondCountable M}
  {J : Type} `{IsHSet J} (W : J -> M -> HProp) (oW : forall j, is_open (W j))
  (cW : forall x, merely {j : J & W j x})
  : merely {rho : J -> M -> R
      & ((forall j, IsBumpIn psi Vc (W j) (rho j)) * IsLocallySumOneOn rho)%type}.
Proof.
  pose proof (smooth_partition_of_unity Uc phi psi Vc W oW cW) as p. strip_truncations.
  destruct p as [rho [[[hs h0] hb] hr]].
  pose (a k := match hb k with inl _ => None | inr b => Some b.1 end).
  assert (ha : forall k, match a k with
                         | Some j => IsBumpIn psi Vc (W j) (rho k)
                         | None => forall z, rho k z = 0
                         end).
  { intro k. unfold a. destruct (hb k) as [z | [j b]]; [exact z | exact b]. }
  exact (tr (cover_fun rho hr a; (fun j => (cover_fun_smooth Uc phi psi Vc rho hs hr a j,
                                            cover_fun_nonneg rho h0 hr a j,
                                            cover_fun_support psi Vc W rho hr a ha j),
                                  cover_fun_sum psi Vc W rho hr a ha))).
Qed.
