(** Systems of ordinary equations of higher order, [u_i^(q_i) = f_i (z, u, u', …)] with
    [u_i^(k) (0) = e_(i,k)] for [k < q_i] (docs/hints/28-pde.md, The Cauchy–Kowalevski
    theorem by majorants, sub-node (h1c1)). The order of [u_i] is [S (q i)], and the unknowns
    of the first-order system are the [u_i^(k)] for [k ≤ q i], indexed by
    [{i : Fin m & Fin (S (q i))}] and numbered by an equivalence [τ] with [Fin m']. The right
    side of the unknown [(i, k)] is [f_i] when [k] is last, and otherwise the variable at the
    slot [(i, k + 1)] plus the constant [e_(i,k+1)], since [cauchy_kowalevski_ode] states the
    right sides at [u − e] ([ck_ode_hi_f]). [cauchy_kowalevski_ode_higher] applies
    [CauchyKowalevskiOde.cauchy_kowalevski_ode] to them, and
    [cauchy_kowalevski_ode_higher_unique] gives uniqueness from
    [CauchyKowalevskiOde.cauchy_kowalevski_ode_unique].

    Original, following T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya
    theorem (McGill, 2011), Corollary 16, p. 9, for the system (36), p. 8, and the initial
    values (39), p. 9, whose proof is left as Exercise 17; the reduction is the one the notes
    write for partial equations in the proof of Corollary 20, (55)–(56), p. 11. The notes
    print (39) as [u_i^(k) (0) = e_(j,k)]; the index [j] there is [i]. Differences: real
    variables, as in [cauchy_kowalevski_ode]; [f_i] is a family of coefficients at
    [(0, e)], with [|(f_i)_β| r^|β| ≤ M], not a function analytic at [0]; the derivatives
    [u_i^(k)] are functions given with the solution, each the derivative of the one before;
    the radius is shown to exist, not computed; and uniqueness is among solutions that are
    sums of families bounded at some radius.

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Fin.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Combinatorics Require Import FiniteSumRing.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiPower.
From Quince.Analysis Require Import MultiPowerSum.
From Quince.Analysis Require Import MultiDelta.
From Quince.Analysis Require Import MultiSliceScale.
From Quince.Analysis Require Import MultiVar.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiSums.
From Quince.PDE Require Import CauchyKowalevskiZero.
From Quince.PDE Require Import CauchyKowalevskiUnique.
From Quince.PDE Require Import CauchyKowalevskiOde.
Local Open Scope hierarchy_scope.

(** * 1. The first-order system *)

(** The right side of the unknown [a], with [τ a = (i, k)]: [f_i] when [k] is last, and
    otherwise the variable at the slot of [(i, k + 1)] plus the constant [e_(i,k+1)]. *)
Definition ck_ode_hi_f {m m' N : nat} (q : Fin m -> nat)
  (τ : Fin m' -> {i : Fin m & Fin (S (q i))})
  (τ' : {i : Fin m & Fin (S (q i))} -> Fin m') (σ' : ck_slot 0 m' -> Fin N)
  (f : Fin m -> (Fin N -> nat) -> R) (e : {i : Fin m & Fin (S (q i))} -> R) (a : Fin m')
  : (Fin N -> nat) -> R
  := match τ a with
     | (i; inr _) => f i
     | (i; inl k) => fun β => mvar (σ' (ck_u (τ' (i; fsucc k)))) β + e (i; fsucc k) * mone β
     end.

(** [u'' = f]: the unknowns [u] and [u'], the slots [z], [u], [u']. *)
Example ck_ode_hi_f_low (f : Fin 1 -> (Fin 3 -> nat) -> R)
  (e : {i : Fin 1 & Fin (S ((fun _ => 1%nat) i))} -> R)
  : ck_ode_hi_f (fun _ : Fin 1 => 1%nat) (fun a : Fin 2 => exist (fun _ : Fin 1 => Fin 2) (inr tt) a)
      (fun x => x.2)
      (fun t => match t with ck_z _ => fin_zero | ck_u a => fsucc a | ck_p l _ => Empty_rec l end)
      f e (inl (inr tt))
    = fun β => mvar (n := 3) (inr tt) β
                + e (exist (fun _ : Fin 1 => Fin 2) (inr tt) (inr tt)) * mone β
  := idpath.

(** [|c · 1_β| r^|β| ≤ |c|]. *)
Lemma mone_scal_bound `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (c r : R)
  (β : Fin n -> nat) : Rabs (c * mone β) * pow r (mdeg β) ≤ Rabs c.
Proof.
  rewrite mone_mdelta.
  destruct (MultiSliceScale.mdelta_cases n (fun _ => 0%nat) β) as [z | [z hβ]].
  - rewrite z. assert (e0 : c * 0 = 0) by cring_paths. rewrite e0, Rabs_R0.
    assert (e1 : (0 : R) * pow r (mdeg β) = 0) by cring_paths. rewrite e1.
    exact (Rabs_pos c).
  - rewrite z, <- (path_forall _ _ hβ), mdeg_zero.
    assert (e1 : c * 1 = c) by cring_paths. rewrite e1. cbn.
    assert (e2 : Rabs c * 1 = Rabs c) by cring_paths. rewrite e2. exact (Rle_refl _).
Qed.

Section OdeHigher.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {m m' N : nat} (q : Fin m -> nat)
    (τ : Fin m' <~> {i : Fin m & Fin (S (q i))})
    (σ : Fin N <~> ck_slot 0 m') (M r : R) (hM : 0 < M) (hr : 0 < r)
    (f : Fin m -> (Fin N -> nat) -> R)
    (hfM : forall i β, Rabs (f i β) * pow r (mdeg β) ≤ M)
    (e : {i : Fin m & Fin (S (q i))} -> R).

  Local Notation g := (ck_ode_hi_f q τ τ^-1 σ^-1 f e).
  Local Notation Me := (M + r + sum_fin m' (fun a => Rabs (e (τ a)))).

  (** The arguments of [f_i]: [z] at the slot [z], [w_a] at the slot [u_a]. *)
  Local Notation arg z w
    := (fun t => ck_arg (fun _ : Fin 1 => z) w (fun l _ => Empty_rec l) (σ t)).

  Lemma ck_ode_hi_f_bound (a : Fin m') (β : Fin N -> nat)
    : Rabs (g a β) * pow r (mdeg β) ≤ Me.
  Proof.
    assert (hS : 0 ≤ sum_fin m' (fun a0 : Fin m' => Rabs (e (τ a0))))
      by exact (sum_fin_nonneg m' _ (fun _ => Rabs_pos _)).
    assert (hP : 0 ≤ pow r (mdeg β)) by exact (pow_le r (mdeg β) (Rlt_le_incl _ _ hr)).
    unfold ck_ode_hi_f. destruct (τ a) as [i [k | []]].
    2: { pose proof (hfM i β). pose proof (Rlt_le_incl _ _ hr). linarith. }
    pose proof (Rabs_le_sum_fin_abs (fun a => e (τ a)) (τ^-1 (i; fsucc k))) as hb.
    cbn in hb. rewrite (eisretr τ) in hb.
    pose proof (mvar_bound (σ^-1 (ck_u (τ^-1 (i; fsucc k)))) r (Rlt_le_incl _ _ hr) β) as h1.
    pose proof (mone_scal_bound (e (i; fsucc k)) r β) as h2.
    pose proof (Rmult_le_compat_r _ _ _ hP
                  (Rabs_triang (mvar (σ^-1 (ck_u (τ^-1 (i; fsucc k)))) β)
                     (e (i; fsucc k) * mone β))) as h3.
    linarith.
  Qed.

  (** Corollary 16 at one point, existence: on [|z| < ε] there are functions [u_(i,k)], for
      [k ≤ q i], with [u_(i,k) − e_(i,k)] the sum of the formal solution of the first-order
      system, [u_(i,k) (0) = e_(i,k)], [u_(i,k)' = u_(i,k+1)] for [k < q i], and
      [u_(i,q i)' (z)] the sum of [f_i] at [(z, u (z) − e)]: [u_(i,0)] solves the system of
      order [S (q i)] and [u_(i,k)] is its [k]-th derivative. *)
  Theorem cauchy_kowalevski_ode_higher
    : {ε : R & ((0 < ε) * {u : {i : Fin m & Fin (S (q i))} -> R -> R &
       ((forall x z, Rabs z < ε -> mps_sum (ck_coef σ g (τ^-1 x)) (fun _ => z) (u x z - e x))
        * (forall x, u x 0 = e x)
        * (forall i (k : Fin (q i)) z, Rabs z < ε ->
             derivable_pt_lim (u (i; fin_incl k)) z (u (i; fsucc k) z))
        * (forall i z, Rabs z < ε -> {l : R & (derivable_pt_lim (u (i; fin_last)) z l
             * mps_sum (f i) (arg z (fun a => u (τ a) z - e (τ a))) l)%type}))%type})%type}.
  Proof.
    assert (hMe : 0 < Me).
    { pose proof (sum_fin_nonneg m' (fun a => Rabs (e (τ a))) (fun _ => Rabs_pos _)).
      linarith. }
    destruct (cauchy_kowalevski_ode σ _ r hMe hr g ck_ode_hi_f_bound (fun a => e (τ a)))
      as [ε [hε [v [[hs h0] hd]]]].
    exists ε. split; [exact hε |]. exists (fun x z => v (τ^-1 x) z).
    refine (_, _, _, _).
    - intros x z hz. pose proof (hs (τ^-1 x) z hz) as h. cbn in h.
      rewrite (eisretr τ) in h. exact h.
    - intros x. cbn. rewrite (h0 (τ^-1 x)). exact (ap e (eisretr τ x)).
    - intros i k z hz. destruct (hd (τ^-1 (i; fin_incl k)) z hz) as [l [hl hsum]].
      unfold ck_ode_hi_f in hsum. rewrite (eisretr τ) in hsum. cbn in hsum.
      pose (Y := arg z (fun a => v a z - e (τ a))).
      pose (b := τ^-1 (i; fsucc k)).
      pose proof (mps_sum_plus _ _ Y _ _ (mps_sum_mvar (σ^-1 (ck_u b)) Y)
                    (mps_sum_scal (e (i; fsucc k)) mone Y 1 (mps_sum_mone Y))) as h2.
      pose proof (infinite_sum_unique _ _ _ hsum h2) as eL.
      assert (eY : Y (σ^-1 (ck_u b)) = v b z - e (i; fsucc k)).
      { unfold Y. rewrite (eisretr σ). cbn. unfold b. rewrite (eisretr τ). reflexivity. }
      rewrite eY in eL.
      assert (eV : v b z - e (i; fsucc k) + e (i; fsucc k) * 1 = v b z) by cring_paths.
      rewrite eV in eL. rewrite <- eL. exact hl.
    - intros i z hz. destruct (hd (τ^-1 (i; fin_last)) z hz) as [l [hl hsum]].
      exists l. split; [exact hl |].
      unfold ck_ode_hi_f in hsum. rewrite (eisretr τ) in hsum.
      assert (ew : (fun a => v (τ^-1 (τ a)) z - e (τ a)) = (fun a => v a z - e (τ a))).
      { apply path_forall; intros a. rewrite (eissect τ a). reflexivity. }
      cbn. rewrite ew. exact hsum.
  Qed.

  (** Corollary 16 at one point, uniqueness: functions [u_(i,k)] on [|z| < t] with the
      derivatives of the existence part, and with [u_(i,k) − e_(i,k)] the sum of a family
      [b_(i,k)] with [|(b_(i,k))_α| t^|α| ≤ C], have [b_(i,k)] the formal solution. *)
  Theorem cauchy_kowalevski_ode_higher_unique
    (b : {i : Fin m & Fin (S (q i))} -> (Fin 1 -> nat) -> R) (C t : R) (ht : 0 < t)
    (hbC : forall x α, Rabs (b x α) * pow t (mdeg α) ≤ C)
    (u : {i : Fin m & Fin (S (q i))} -> R -> R) (du : Fin m -> R -> R)
    (hu : forall x z, Rabs z < t -> mps_sum (b x) (fun _ => z) (u x z - e x))
    (hdu : forall i (k : Fin (q i)) z, Rabs z < t ->
             derivable_pt_lim (u (i; fin_incl k)) z (u (i; fsucc k) z))
    (hdl : forall i z, Rabs z < t -> derivable_pt_lim (u (i; fin_last)) z (du i z))
    (heq : forall i z, Rabs z < t ->
             mps_sum (f i) (arg z (fun a => u (τ a) z - e (τ a))) (du i z))
    (h0 : forall x, u x 0 = e x)
    (x : {i : Fin m & Fin (S (q i))}) (α : Fin 1 -> nat)
    : b x α = ck_coef σ g (τ^-1 x) α.
  Proof.
    pose (du' := fun a z => match τ a with
                            | (i; inr _) => du i z
                            | (i; inl k) => u (i; fsucc k) z
                            end).
    assert (hdu' : forall a z, Rabs z < t -> derivable_pt_lim (u (τ a)) z (du' a z)).
    { intros a z hz. unfold du'. destruct (τ a) as [i [k | []]].
      - exact (hdu i k z hz).
      - exact (hdl i z hz). }
    assert (heq' : forall a z, Rabs z < t ->
                     mps_sum (g a) (arg z (fun a => u (τ a) z - e (τ a))) (du' a z)).
    { intros a z hz. unfold du', ck_ode_hi_f.
      pose (Y := arg z (fun a => u (τ a) z - e (τ a))). change (arg z _) with Y.
      destruct (τ a) as [i [k | []]].
      2: exact (heq i z hz).
      pose proof (mps_sum_plus _ _ Y _ _ (mps_sum_mvar (σ^-1 (ck_u (τ^-1 (i; fsucc k)))) Y)
                    (mps_sum_scal (e (i; fsucc k)) mone Y 1 (mps_sum_mone Y))) as h2.
      assert (eY : Y (σ^-1 (ck_u (τ^-1 (i; fsucc k)))) + e (i; fsucc k) * 1
                   = u (i; fsucc k) z).
      { unfold Y. rewrite (eisretr σ). cbn. rewrite (eisretr τ). cring_paths. }
      rewrite eY in h2. exact h2. }
    pose proof (cauchy_kowalevski_ode_unique σ _ r hr _ ck_ode_hi_f_bound (fun a => e (τ a))
                  (fun a => b (τ a)) C t ht (fun a => hbC (τ a)) (fun a => u (τ a)) du'
                  (fun a => hu (τ a)) hdu' heq' (fun a => h0 (τ a)) (τ^-1 x) α) as h.
    cbn in h. rewrite (eisretr τ) in h. exact h.
  Qed.

End OdeHigher.
