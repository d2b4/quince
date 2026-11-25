(** Derived families of two expansions of one function (docs/hints/28-pde.md, The
    Cauchy–Kowalevski theorem by majorants, sub-node (h2c2b)). If [a] at [p] and [b] at
    [p'] are expansions of one function [g], then for every multi-index [γ] the sums
    of [∂^γ a] at [x - p] and of [∂^γ b] at [x - p'] agree at each [x] where both
    diamonds, shrunk to [mps_rad r |γ|] and [mps_rad r' |γ|], meet
    ([mps_dmulti_sum_agree]): both are [∂^γ g (x)]. The proof never names [∂^γ g]: by
    induction on the steps of [∂^γ], the two sums at the previous step agree near [x]
    on the line [x + t e_l] ([sum_fin_abs_line_le]), so their partials along [e_l],
    which [mps_partial] gives as the sums at the next step, agree too
    ([rpartial_line_unique]).

    Original, for T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya theorem
    (McGill, 2011), Corollary 20, p. 11: the step "by uniqueness of the solution to the
    Cauchy problem, [u_ζ] and [u_ζ'] must coincide", where the data [∂^(α') ψ_(i,k)] at a
    point [ζ''] are the same whichever expansion of [ψ_(i,k)] they are computed from.
    Differences: real variables in place of complex ones, and the radii are those of
    [mps_rad] rather than the largest.

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Dist.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Combinatorics Require Import FiniteSum.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import FreeModule.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import PartialIncrement.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiIndexStep.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiDerivIter.
From Quince.Analysis Require Import MultiPartial.
From Quince.Analysis Require Import RealAnalytic.
From Quince.PDE Require Import CauchyKowalevskiZero.
From Quince.PDE Require Import CauchyKowalevskiHigherAt.
Local Open Scope hierarchy_scope.

(** * 1. Along a line *)

(** On the line [x + t e_l] the weighted distance to [p] grows by at most [|t|]. *)
Lemma sum_fin_abs_line_le `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (x p : Fin n -> R) (l : Fin n) (t : R)
  : sum_fin n (fun i => Rabs ((x + scalar (M := fvec n) t (fbasis n l)) i - p i))
    ≤ sum_fin n (fun i => Rabs (x i - p i)) + Rabs t.
Proof.
  pose proof (sum_fin_abs_plus_le n (fun i => x i - p i)
                (fun i => scalar (M := fvec n) t (fbasis n l) i)) as h.
  assert (e : sum_fin n (fun i => Rabs (scalar (M := fvec n) t (fbasis n l) i)) = Rabs t).
  { rewrite (sum_fin_single n _ l).
    - change (Rabs (t * kronecker n l l) = Rabs t). rewrite kronecker_refl.
      apply ap. cring_paths.
    - intros k nk. change (Rabs (t * kronecker n k l) = 0).
      rewrite (kronecker_neq n k l nk).
      refine (ap Rabs (_ : t * 0 = 0) @ Rabs_R0). cring_paths. }
  rewrite e in h. refine (transport (fun s => s ≤ _) _ h).
  apply ap. apply path_forall; intro i. apply ap.
  change (x i - p i + scalar (M := fvec n) t (fbasis n l) i
          = x i + scalar (M := fvec n) t (fbasis n l) i - p i).
  cring_paths.
Qed.

(** Two maps equal on the line [x + t e_l], [|t| < δ], have the same partial along
    [e_l] at [x]. *)
Lemma rpartial_line_unique `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (F G : (Fin n -> R) -> R) (x : Fin n -> R) (l : Fin n) (L L' δ : R) (hδ : 0 < δ)
  (h : forall t, Rabs t < δ ->
     F (x + scalar (M := fvec n) t (fbasis n l)) = G (x + scalar (M := fvec n) t (fbasis n l)))
  (hF : rpartial F x l L) (hG : rpartial G x l L')
  : L = L'.
Proof.
  refine (uniqueness_limite _ 0 L L' _ hG).
  refine (derivable_pt_lim_local _ _ 0 L δ hδ _ hF).
  intros t ht. rewrite Rdist_0_r in ht. exact (h t ht).
Qed.

(** * 2. The derived families *)

Section Agree.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (a b : (Fin n -> nat) -> R) (r r' M M' : R) (hr : 0 < r) (hr' : 0 < r')
    (hM : 0 < M) (hM' : 0 < M')
    (ha : forall α, Rabs (a α) * pow r (mdeg α) ≤ M)
    (hb : forall α, Rabs (b α) * pow r' (mdeg α) ≤ M')
    (p p' : Fin n -> R) (g : (Fin n -> R) -> R).

  Local Notation D c x := (sum_fin n (fun i => Rabs (x i - c i))).

  (** [a] at [p] and [b] at [p'] are expansions of [g]. *)
  Context (hga : forall x, D p x < r -> mps_sum a (fun i => x i - p i) (g x))
    (hgb : forall x, D p' x < r' -> mps_sum b (fun i => x i - p' i) (g x)).

  (** One step of [∂^γ]: if the sums of [A] and [B] agree where both diamonds of radii
      [ρ], [ρ'] meet, so do those of [∂_l A] and [∂_l B] on the radii halved. *)
  Lemma mps_deriv_sum_agree (A B : (Fin n -> nat) -> R) (ρ ρ' K K' : R)
    (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hA : forall α, Rabs (A α) * pow ρ (mdeg α) ≤ K)
    (hB : forall α, Rabs (B α) * pow ρ' (mdeg α) ≤ K')
    (IH : forall x, D p x < ρ -> D p' x < ρ' -> forall L L',
       mps_sum A (fun i => x i - p i) L -> mps_sum B (fun i => x i - p' i) L' -> L = L')
    (l : Fin n) (x : Fin n -> R) (hx : D p x < ρ / 2) (hx' : D p' x < ρ' / 2) (L L' : R)
    (hL : mps_sum (mps_deriv n l A) (fun i => x i - p i) L)
    (hL' : mps_sum (mps_deriv n l B) (fun i => x i - p' i) L')
    : L = L'.
  Proof.
    pose proof (Rhalf_lt_self _ hρ) as h2r. pose proof (Rhalf_lt_self _ hρ') as h2r'.
    assert (h2 : 0 < ρ / 2) by exact (Rmult_lt_0_compat _ _ hρ (Rinv_pos _ Rlt_0_2)).
    assert (h2' : 0 < ρ' / 2) by exact (Rmult_lt_0_compat _ _ hρ' (Rinv_pos _ Rlt_0_2)).
    destruct (mps_sum_fun A ρ (fun z hz => mps_cv A ρ K hρ hA z hz)) as [SA hSA].
    destruct (mps_sum_fun B ρ' (fun z hz => mps_cv B ρ' K' hρ' hB z hz)) as [SB hSB].
    pose proof (mps_deriv_coef_bound A ρ K (ρ / 2) h2 h2r hA l) as dA.
    pose proof (mps_deriv_coef_bound B ρ' K' (ρ' / 2) h2' h2r' hB l) as dB.
    destruct (mps_sum_fun (mps_deriv n l A) (ρ / 2) (fun z hz => mps_cv _ _ _ h2 dA z hz))
      as [GA hGA].
    destruct (mps_sum_fun (mps_deriv n l B) (ρ' / 2) (fun z hz => mps_cv _ _ _ h2' dB z hz))
      as [GB hGB].
    assert (hA2 : forall α, Rabs (A α) * pow (ρ / 2) (mdeg α) ≤ K).
    { intros α. refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rabs_pos _) _) (hA α)).
      exact (pow_incr _ _ _ (Rlt_le_incl _ _ h2) (Rlt_le_incl _ _ h2r)). }
    assert (hB2 : forall α, Rabs (B α) * pow (ρ' / 2) (mdeg α) ≤ K').
    { intros α. refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rabs_pos _) _) (hB α)).
      exact (pow_incr _ _ _ (Rlt_le_incl _ _ h2') (Rlt_le_incl _ _ h2r')). }
    pose proof (mps_partial A (ρ / 2) K h2 hA2 l SA GA
                  (fun z hz => hSA z (Rlt_trans _ _ _ hz h2r)) hGA _ hx) as pA.
    pose proof (mps_partial B (ρ' / 2) K' h2' hB2 l SB GB
                  (fun z hz => hSB z (Rlt_trans _ _ _ hz h2r')) hGB _ hx') as pB.
    pose proof (rpartial_shift SA (fun k => - p k) x l _ pA) as qA.
    pose proof (rpartial_shift SB (fun k => - p' k) x l _ pB) as qB.
    refine (infinite_sum_unique _ _ _ hL (hGA _ hx) @ _
            @ (infinite_sum_unique _ _ _ hL' (hGB _ hx'))^).
    refine (rpartial_line_unique _ _ x l _ _ (Rmin (ρ / 2) (ρ' / 2)) (Rmin_pos _ _ h2 h2')
              _ qA qB).
    intros t ht. pose proof (Rmin_l (ρ / 2) (ρ' / 2)). pose proof (Rmin_r (ρ / 2) (ρ' / 2)).
    pose proof (sum_fin_abs_line_le x p l t) as e1.
    pose proof (sum_fin_abs_line_le x p' l t) as e2.
    set (y := x + scalar (M := fvec n) t (fbasis n l)) in *.
    assert (hy : D p y < ρ) by linarith.
    assert (hy' : D p' y < ρ') by linarith.
    exact (IH y hy hy' _ _ (hSA _ hy) (hSB _ hy')).
  Qed.

  (** At the fuel [d] of [mps_dmulti_fuel]. *)
  Lemma mps_dmulti_fuel_sum_agree (d : nat)
    : forall γ x, D p x < mps_rad r d -> D p' x < mps_rad r' d -> forall L L',
      mps_sum (mps_dmulti_fuel d γ a) (fun i => x i - p i) L
      -> mps_sum (mps_dmulti_fuel d γ b) (fun i => x i - p' i) L' -> L = L'.
  Proof.
    induction d as [| d IH]; intros γ x hx hx' L L' hL hL'.
    - exact (infinite_sum_unique _ _ _ hL (hga x hx)
             @ (infinite_sum_unique _ _ _ hL' (hgb x hx'))^).
    - cbn in hL, hL'. destruct (mlast_nz γ) as [l | u].
      + exact (mps_deriv_sum_agree _ _ _ _ _ _ (mps_rad_pos r hr d) (mps_rad_pos r' hr' d)
                 (mps_dmulti_fuel_bound r M hr hM a ha d (mdec l γ))
                 (mps_dmulti_fuel_bound r' M' hr' hM' b hb d (mdec l γ))
                 (IH (mdec l γ)) l x hx hx' L L' hL hL').
      + pose proof (mps_rad_le r hr (leq_zero_l (S d))) as e.
        pose proof (mps_rad_le r' hr' (leq_zero_l (S d))) as e'.
        cbn in e, e'. change (D p x < mps_rad r d / 2) in hx.
        change (D p' x < mps_rad r' d / 2) in hx'.
        assert (h1 : D p x < r) by linarith. assert (h1' : D p' x < r') by linarith.
        exact (infinite_sum_unique _ _ _ hL (hga x h1)
               @ (infinite_sum_unique _ _ _ hL' (hgb x h1'))^).
  Qed.

  (** Two expansions of one function: the sums of [∂^γ a] at [x - p] and of [∂^γ b] at
      [x - p'] agree where both diamonds of radius [mps_rad] meet. *)
  Theorem mps_dmulti_sum_agree (γ : Fin n -> nat) (x : Fin n -> R)
    (hx : D p x < mps_rad r (mdeg γ)) (hx' : D p' x < mps_rad r' (mdeg γ)) (L L' : R)
    (hL : mps_sum (mps_dmulti γ a) (fun i => x i - p i) L)
    (hL' : mps_sum (mps_dmulti γ b) (fun i => x i - p' i) L')
    : L = L'.
  Proof. exact (mps_dmulti_fuel_sum_agree (mdeg γ) γ x hx hx' L L' hL hL'). Qed.

End Agree.
