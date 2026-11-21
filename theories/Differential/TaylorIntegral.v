(** Taylor's formula with integral remainder for a real-valued map with
    a derivative tower ([Differential/DerivTower]): if [D] is a tower of
    order [n + 1] for [f : E -> R], then
    [f (x + h) = Σ_{k ≤ n} D k x (h, …, h) / k!
                 + ∫₀¹ (1 - t)ⁿ / n! D (n + 1) (x + t h) (h, …, h) dt]
    ([taylor_integral]), whenever the integrand is Riemann integrable.

    Along the line, [gₖ (t) = D k (x + t h) (h, …, h)] has derivative
    [gₖ₊₁ (t)] ([derivable_tower_line]). Section 5's Taylor polynomial
    [Σ_{k ≤ n} gₖ (t) (1 - t)ᵏ / k!] of the family [g], centred at [t]
    and read at [1], has derivative [gₙ₊₁ (t) (1 - t)ⁿ / n!] in [t]
    ([Analysis/TaylorPoly.derivable_pt_lim_taylor]): the other terms
    cancel. The fundamental theorem of calculus
    ([Analysis/FTC.FTC_Riemann]) integrates it from [0], where the
    polynomial is the Taylor sum, to [1], where it is [g₀ (1) = f (x + h)].
    This takes one integration in place of [n] integrations by parts. A
    Fréchet derivative of a map [R -> R] is a derivative in section 5's
    sense ([derivable_pt_lim_of_fderiv]).

    The results take [ExcludedMiddle] and, through the reals,
    [Univalence], but no choice.

    Original; C.-L. Wang, *Banach Calculus*, lecture notes, National
    Taiwan University (dated 2012-04-26), 2.3.3, p. 8, for the formula,
    there for [f] in [Cᵖ⁺¹] with values in a Banach space. Here the
    values are real, since section 5's integral is real-valued, and the
    tower need not have continuous derivatives: the integrability of
    the remainder's integrand is a hypothesis.

    Contents:
    1. Fréchet derivatives of real functions
    2. The derivatives along a line
    3. Taylor's formula

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc Operations Notations Monoid CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Dist Pow.
From Quince.Analysis Require Import Sequences Derivatives TaylorPoly Integral FTC.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Functional Require Import Normed NormedInstances BoundedMultilinearSpace.
From Quince.Differential Require Import FDeriv FDerivChain MeanValueIneq TaylorCurve DerivTower
  Schwarz TaylorLittleO.

Local Open Scope hierarchy_scope.

(** * 1. Fréchet derivatives of real functions *)

(** A Fréchet derivative [r ↦ r c] of [g : R -> R] at [t] makes [c]
    the derivative of [g] at [t] in section 5's sense. *)
Lemma derivable_pt_lim_of_fderiv `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : R -> R) (t c : R) (hg : HasFDerivAt Rabs Rabs g t (fun r => r * c))
  : derivable_pt_lim g t c.
Proof.
  intros eps pe.
  refine (Trunc_functor _ _ (snd hg (eps / 2) (Rhalf_pos eps pe))). intros [d [pd hd]].
  refine (d; (pd, fun k nk sk => _)).
  rewrite Rdist_0_r in sk.
  pose proof (hd k sk) as b. unfold fremainder in b. unfold Rdist.
  pose proof (Rabs_pos_lt k nk) as pk.
  assert (q : Rabs ((g (t + k) - g t) / k - c) ≤ eps / 2).
  { refine (Rmult_le_reg_r _ _ _ pk _). rewrite (quotient_error g t c k nk).
    rewrite (Rmult_comm c k). exact b. }
  exact (Rle_lt_trans _ _ _ q (Rlt_rewrite_r (Rhalf_sum eps) (Rlt_plus_pos _ _ (Rhalf_pos eps pe)))).
Qed.

(** Section 5's Taylor polynomial of a family [g], centred at [0] and
    read at [1], is the Taylor curve of the values [gₖ (0)] at [1]. *)
Lemma taylor_zero_one `{lem : ExcludedMiddle} `{ua : Univalence} (g : nat -> R -> R) (n : nat)
  : taylor g n 0 1 = taylor_curve (fun k => g k 0) n 1.
Proof.
  induction n as [| n IH].
  - refine (ap (plus 0) (taylor_term_O g 0 1) @ _). exact (Rplus_0_l _).
  - refine (ap011 plus IH _). unfold taylor_term.
    change (scalar (tcoef (S n) 1) (g (S n) 0)) with (pow 1 (S n) / Rfact (S n) * g (S n) 0).
    assert (e : (1 : R) - 0 = 1) by cring_paths. rewrite e. cring_paths.
Qed.

(** * 2. The derivatives along a line *)

Section Line.

  Context {E : Type} `{Plus E, Zero E, Neg E, Scalar R E} `{lem : ExcludedMiddle}
    `{ua : Univalence} (nE : E -> R) `{!IsNormed E nE}.

  Local Notation L k := (BoundedMultilinear R nE Rabs k).

  (** [t ↦ D k (x + t h) (h, …, h)]. *)
  Definition tower_line (D : forall k : nat, E -> L k) (x h : E) (k : nat) (t : R) : R
    := D k (x + scalar t h) (fun _ => h).

  Example tower_line_zero (D : forall k : nat, E -> L k) (x h : E) (t : R)
    : tower_line D x h 0 t = D 0%nat (x + scalar t h) fin_zero_vec
    := ap (D 0%nat (x + scalar t h)) (path_forall _ _ (fun i : Fin 0 => match i with end)).

  Lemma derivable_tower_line (n : nat) (f : E -> R) (D : forall k : nat, E -> L k)
      (hD : IsDerivTower nE Rabs n f D) (x h : E) (k : nat) (hk : (k < n)%nat) (t : R)
    : derivable_pt_lim (tower_line D x h k) t (tower_line D x h (S k) t).
  Proof.
    apply derivable_pt_lim_of_fderiv.
    pose proof (fderiv_compose Rabs nE Rabs (fun s => x + scalar s h)
                  (fun y => D k y (fun _ => h)) t _ _ (fderiv_line nE x h t)
                  (fderiv_bml_apply nE Rabs (D k) _ _ (snd hD k _ hk) (fun _ => h))) as d.
    refine (transport (fun M => HasFDerivAt Rabs Rabs _ t M) _ d).
    apply path_forall; intro r.
    change (D (S k) (x + scalar t h) (fin_snoc (fun _ => h) (scalar r h))
            = r * tower_line D x h (S k) t).
    pose proof (ismodulehom_bml_last nE Rabs (D (S k) (x + scalar t h)) (fun _ => h)) as mh.
    rewrite (modulehom_scalar (fun h' => D (S k) (x + scalar t h) (fin_snoc (fun _ => h) h')) r h).
    unfold tower_line. apply ap, ap.
    apply path_forall. intros [i | []]; reflexivity.
  Qed.

  (** * 3. Taylor's formula *)

  (** Taylor's formula with integral remainder: for a tower of order
      [n + 1] of [f : E -> R],
      [f (x + h) = Σ_{k ≤ n} D k x (h, …, h) / k!
                   + ∫₀¹ (1 - t)ⁿ / n! D (n + 1) (x + t h) (h, …, h) dt]. *)
  Theorem taylor_integral (n : nat) (f : E -> R) (D : forall k : nat, E -> L k)
      (hD : IsDerivTower nE Rabs (S n) f D) (x h : E)
      (pr : Riemann_integrable
              (fun t => pow (1 - t) n / Rfact n * D (S n) (x + scalar t h) (fun _ => h)) 0 1)
    : f (x + h) = taylor_sum nE Rabs D x h n
        + RiemannInt (fun t => pow (1 - t) n / Rfact n * D (S n) (x + scalar t h) (fun _ => h))
            0 1 pr.
  Proof.
    set (g := tower_line D x h).
    assert (hg : forall t, 0 ≤ t -> t ≤ 1 -> derivable_pt_lim (fun s => taylor g n s 1) t
                   (pow (1 - t) n / Rfact n * D (S n) (x + scalar t h) (fun _ => h))).
    { intros t _ _.
      refine (derivable_pt_lim_value _ _ _ _ _
                (derivable_pt_lim_taylor g n 1 t
                   (fun k hk => derivable_tower_line (S n) f D hD x h k (leq_succ hk) t))).
      unfold g, tower_line. cring_paths. }
    rewrite (FTC_Riemann _ _ 0 1 pr hg), (taylor_centre g n 1), (taylor_zero_one g n).
    assert (e0 : (fun k => g k 0) = (fun k => D k x (fun _ => h))).
    { apply path_forall; intro k. unfold g, tower_line.
      rewrite scalar_zero_l, (monoid_unit_r (op := plus) (unit := 0) x). reflexivity. }
    assert (e1 : g 0%nat 1 = f (x + h)).
    { unfold g, tower_line. rewrite scalar_one. refine (_ @ fst hD (x + h)).
      change (D 0%nat (x + h) (fun _ => h) = D 0%nat (x + h) fin_zero_vec).
      apply ap. apply path_forall; intros []. }
    rewrite e0, e1.
    change (taylor_sum nE Rabs D x h n) with (taylor_curve (fun k => D k x (fun _ => h)) n 1).
    cring_paths.
  Qed.

End Line.
