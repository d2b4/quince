(** The coefficients of a power series in several variables are
    determined by its sum near the centre: if [Σ_d mhom a d x = 0] at
    every [x] of a diamond [|x_1| + ⋯ + |x_n| < s], then [a_α = 0] for
    every [α] ([mps_identity]); so two series with the same sum on a
    diamond have the same coefficients ([mps_unique]).

    The proof runs along lines through the centre. At a fixed [x], the
    sums at the points [t x] form a power series in one variable with
    coefficients [mhom a d x] ([MultiPowerSeries.mhom_scal_x]); it
    vanishes for [|t|] small, so by [PsIdentity.ps_identity] every
    degree part vanishes at [x], and so everywhere. A degree part that
    vanishes everywhere has zero coefficients ([mhom_zero_coef]), by
    induction on the number of variables: in [n + 1] variables it is a
    polynomial in the last one whose coefficients are degree parts in
    the first [n] ([mhom_snoc]), and a polynomial vanishing everywhere
    has zero coefficients ([poly_coef_zero], again from [ps_identity]).
    No bound on the coefficients is assumed: the sums are given.

    Original, following T. Gantumur, MATH 580 Lecture Notes 2: The
    Cauchy-Kovalevskaya theorem (2011), the sentence before (25), p. 7,
    and J. Lebl, Tasty Bits of Several Complex Variables, version 4.4,
    Proposition 1.2.2 and the paragraph after it, p. 22, both over C;
    the route along lines is docs/hints/05-analysis.md, Power series (d),
    form G2. Gantumur gives (25), the coefficients as Taylor
    coefficients, without proof, and Lebl proves it from Cauchy's
    integral formula, which is not available over R; what is proved
    here is their consequence, that the coefficients depend only on the
    sum near the centre. (25) itself is not stated.

    Contents:
    1. A degree part split at the last variable
    2. Polynomials in one variable
    3. A degree part vanishing everywhere
    4. The identity theorem and uniqueness

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets FinSnoc.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Pow Sum Dist.
From Quince.Hierarchy Require Import CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import ListSum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Series MultiIndex MultiPowerSeries PsIdentity.
Local Open Scope hierarchy_scope.

(** * 1. A degree part split at the last variable *)

(** In [n + 1] variables, the part of degree [d] is
    [Σ_(k ≤ d) mhom a_k (d - k) x' · t^k], with [x = (x', t)] and
    [a_k β = a (β, k)]. *)
Lemma mhom_snoc `{ua : Univalence} (n d : nat) (a : (Fin (S n) -> nat) -> R) (x : Fin (S n) -> R)
  : mhom a d x
    = sum_f_R0 (fun k => mhom (fun β => a (fin_snoc β k)) (d - k) (fun i => x (inl i))
                         * pow (x (inr tt)) k) d.
Proof.
  unfold mhom. rewrite msum_succ. apply sum_eq; intros k _.
  rewrite Rmult_comm, <- msum_scal. apply msum_ext; intros β _.
  change (mpow x (fin_snoc β k))
    with (mpow (fun i => x (inl i)) β * pow (x (inr tt)) k).
  cring_paths.
Qed.

(** * 2. Polynomials in one variable *)

(** A series with no terms after the [d]-th sums to its partial sum. *)
Lemma infinite_sum_finite `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : nat -> R) (d : nat) (h : forall k, (d < k)%nat -> g k = 0)
  : infinite_sum g (sum_f_R0 g d).
Proof.
  assert (E : forall j, sum_f_R0 g (j + d)%nat = sum_f_R0 g d).
  { intros j. induction j as [| j IH].
    - reflexivity.
    - change (sum_f_R0 g (S (j + d)) = sum_f_R0 g d).
      rewrite tech5, IH, (h _ (leq_succ (leq_add_l d j))). cring_paths. }
  intros eps he. refine (tr (d; fun m hm => _)).
  rewrite <- (nat_add_sub_l_cancel hm), E, Rdist_eq. exact he.
Qed.

(** A polynomial vanishing at every point has zero coefficients. *)
Lemma poly_coef_zero `{lem : ExcludedMiddle} `{ua : Univalence} (c : nat -> R) (d : nat)
  (h : forall t, sum_f_R0 (fun k => c k * pow t k) d = 0) (k : nat) (hk : (k <= d)%nat)
  : c k = 0.
Proof.
  set (c' := fun k => if dec (k <= d)%nat then c k else 0).
  assert (E : forall t, infinite_sum (fun k => c' k * pow t k) 0).
  { intros t. rewrite <- (h t).
    assert (e : sum_f_R0 (fun k => c' k * pow t k) d = sum_f_R0 (fun k => c k * pow t k) d).
    { apply sum_eq; intros j hj. unfold c'. destruct (dec (j <= d)%nat) as [_ | nj].
      - reflexivity.
      - destruct (nj hj). }
    rewrite <- e. apply infinite_sum_finite; intros j hj. unfold c'.
    destruct (dec (j <= d)%nat) as [p | _].
    - destruct (lt_irrefl d (leq_trans hj p)).
    - cring_paths. }
  assert (one : (0 : R) < 1) by linarith.
  pose proof (ps_identity c' 1 one (fun t _ => E t) k) as K.
  unfold c' in K. destruct (dec (k <= d)%nat) as [_ | nk].
  - exact K.
  - destruct (nk hk).
Qed.

(** * 3. A degree part vanishing everywhere *)

(** If [mhom a d x = 0] at every [x], then [a_α = 0] for every [α] of
    degree [d]. [Funext] identifies a multi-index with its split
    [fin_snoc (α ∘ inl) (α (inr tt))]. *)
Lemma mhom_zero_coef `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (n : nat)
  : forall (a : (Fin n -> nat) -> R) (d : nat), (forall x, mhom a d x = 0)
    -> forall α, mdeg α = d -> a α = 0.
Proof.
  induction n as [| n IH]; intros a d h α hα.
  - change (0%nat = d) in hα. destruct hα.
    assert (e : α = fun i => Empty_rec i) by (apply path_forall; intros []).
    rewrite e. pose proof (h (fun _ => 0)) as H0.
    change (a (fun i => Empty_rec i) * 1 = 0) in H0.
    rewrite <- H0. cring_paths.
  - rewrite <- (fin_snoc_eta α) in hα |- *.
    set (β := fun j : Fin n => α (inl j)) in *. set (k := α (inr tt)) in *.
    change ((mdeg β + k)%nat = d) in hα. destruct hα.
    refine (IH (fun β' => a (fin_snoc β' k)) (mdeg β) (fun x' => _) β idpath).
    rewrite <- (nat_add_sub_cancel_r (mdeg β) k).
    refine (poly_coef_zero
              (fun j => mhom (fun β' => a (fin_snoc β' j)) (mdeg β + k - j) x')
              (mdeg β + k) (fun t => _) k (leq_add_l k (mdeg β))).
    exact ((mhom_snoc n _ a (fin_snoc x' t))^ @ h _).
Qed.

(** * 4. The identity theorem and uniqueness *)

(** G2: a power series in several variables whose sum vanishes on a
    diamond about [0] has every coefficient zero. *)
Theorem mps_identity `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} {n : nat} (a : (Fin n -> nat) -> R) (s : R) (hs : 0 < s)
  (hz : forall x, sum_fin n (fun i => Rabs (x i)) < s -> mps_sum a x 0)
  (α : Fin n -> nat)
  : a α = 0.
Proof.
  refine (mhom_zero_coef n a (mdeg α) (fun x => _) α idpath).
  set (L := sum_fin n (fun i => Rabs (x i))).
  assert (L0 : 0 ≤ L) by (apply sum_fin_nonneg_R; intros i; apply Rabs_pos).
  assert (L1 : 0 < L + 1) by linarith.
  assert (r0 : 0 < s / (L + 1)) by exact (Rmult_lt_0_compat _ _ hs (Rinv_pos _ L1)).
  refine (ps_identity (fun d => mhom a d x) (s / (L + 1)) r0 (fun t ht => _) (mdeg α)).
  assert (ef : (fun i => Rabs (t * x i)) = (fun i => Rabs t * Rabs (x i)))
    by (apply path_forall; intros i; apply Rabs_mult).
  assert (hin : sum_fin n (fun i => Rabs (t * x i)) < s).
  { rewrite ef, sum_fin_scal_R. fold L.
    pose proof (Rmult_le_compat_r _ _ _ L0 (Rlt_le_incl _ _ ht)) as K.
    assert (e : s - s / (L + 1) * L = s / (L + 1))
      by (cfield_paths; exact (Rlt_neq _ L1)).
    linarith. }
  refine (infinite_sum_ext _ _ _ (fun d => _) (hz _ hin)).
  rewrite mhom_scal_x. cring_paths.
Qed.

(** Two power series with the same sum on a diamond about [0] have the
    same coefficients. *)
Corollary mps_unique `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} {n : nat} (a b : (Fin n -> nat) -> R) (s : R) (hs : 0 < s)
  (f : (Fin n -> R) -> R)
  (ha : forall x, sum_fin n (fun i => Rabs (x i)) < s -> mps_sum a x (f x))
  (hb : forall x, sum_fin n (fun i => Rabs (x i)) < s -> mps_sum b x (f x))
  (α : Fin n -> nat)
  : a α = b α.
Proof.
  assert (K : a α + -1 * b α = 0).
  { refine (mps_identity (fun β => a β + -1 * b β) s hs (fun x hx => _) α).
    pose proof (mps_sum_plus _ _ _ _ _ (ha x hx) (mps_sum_scal (-1) _ _ _ (hb x hx))) as D.
    assert (e : f x + -1 * f x = 0) by cring_paths.
    rewrite e in D. exact D. }
  assert (e : a α = (a α + -1 * b α) + b α) by cring_paths.
  rewrite e, K. cring_paths.
Qed.
