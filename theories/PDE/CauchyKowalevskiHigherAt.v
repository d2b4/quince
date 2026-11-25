(** Higher-order Cauchy–Kowalevski at an initial point [(ζ, 0)]
    (docs/hints/28-pde.md, The Cauchy–Kowalevski theorem by majorants, sub-node (h2c2a)).
    [CauchyKowalevskiHigherFun] solves the problem near [0], with data given by families
    at [0] and [F_i] expanded at the initial values there. Here the data are families at
    [ζ], so [U_x (ζ + h, 0)] is the sum of [Ψ_x] at [h], and [F_i] is expanded at the
    initial values at [(ζ, 0)]. Shifting [F_i] by [ζ] in its variable slots and
    translating the unknowns by [(ζ, 0)] turns the problem into that of
    [CauchyKowalevskiHigherFun], which gives a solution near [(ζ, 0)]
    ([cauchy_kowalevski_higher_at]) and its uniqueness ([ck_hi_unique_at]).

    Original, for T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya theorem
    (McGill, 2011), Corollary 20, p. 11, at one point [ζ] of [Ω], existence and
    uniqueness. Differences: those of [CauchyKowalevskiHigherFun], and the data are
    given by bounded families at [ζ] rather than as functions analytic on [Ω].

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
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Pow.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import FreeModule.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import PartialIncrement.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiDerivComm.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiZero.
From Quince.PDE Require Import CauchyKowalevskiHigher.
From Quince.PDE Require Import CauchyKowalevskiHigherData.
From Quince.PDE Require Import CauchyKowalevskiHigherCoef.
From Quince.PDE Require Import CauchyKowalevskiHigherFun.
Local Open Scope hierarchy_scope.

(** * 1. Partials of a translate *)

(** The partials of [y ↦ f (y + c)] at [y] are those of [f] at [y + c]. *)
Lemma rpartial_shift `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (f : (Fin n -> R) -> R) (c y : Fin n -> R) (j : Fin n) (l : R)
  (h : rpartial f (fun k => y k + c k) j l)
  : rpartial (fun x => f (fun k => x k + c k)) y j l.
Proof.
  refine (transport (fun g => derivable_pt_lim g 0 l) _ h).
  apply path_forall; intro t. apply ap. apply path_forall; intro k.
  generalize (scalar (M := fvec n) t (fbasis n j)); intro s.
  change ((y k + c k) + s k = (y k + s k) + c k). cring_paths.
Qed.

(** * 2. The problem at [(ζ, 0)] *)

(** The initial point [(ζ, 0)] of [R^(n'+1)]. *)
Definition ck_at_point `{ua : Univalence} {n' : nat} (ζ : Fin n' -> R) : Fin (S n') -> R
  := fun j => match j with inl l => ζ l | inr _ => 0 end.

Example ck_at_point_last `{ua : Univalence} (ζ : Fin 2 -> R)
  : (ck_at_point ζ (inl (inr tt)), ck_at_point ζ (inr tt)) = (ζ (inr tt), 0)
  := idpath.

Section At.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m m' N : nat} (q : Fin m -> nat)
    (Q : nat) (hQ : forall i, (q i <= Q)%nat)
    (τ : Fin m' <~> ck_hi_ix n' q) (σ : Fin N <~> ck_slot n' m')
    (M r : R) (hM : 0 < M) (hr : 0 < r) (f : Fin m -> (Fin N -> nat) -> R)
    (hfM : forall i β, Rabs (f i β) * pow r (mdeg β) ≤ M)
    (ψ : Fin m -> nat -> (Fin n' -> nat) -> R)
    (hψ : forall i k β, Rabs (ψ i k β) * pow r (mdeg β) ≤ M)
    (F : Fin m -> (Fin N -> R) -> R) (ζ : Fin n' -> R).

  Local Notation ζh := (ck_at_point ζ).
  Local Notation D y := (sum_fin (S n') (fun i => Rabs (y i - ζh i))).
  Local Notation Ψ := (ck_hi_data ψ).
  (** The initial values at [(ζ, 0)]: [(ζ, 0)] in the variables, [ψ (0)] and
      [∂' ψ (0)] in the unknowns. *)
  Local Notation w0
    := (fun s => ck_arg ζh (fun a => Ψ (τ a) (fun _ => 0%nat))
                   (fun l a => mps_deriv n' l (Ψ (τ a)) (fun _ => 0%nat)) (σ s)).
  Local Notation A U P y
    := ((fun s => ck_arg y (fun a => U (τ a) y%function)
                    (fun l a => P (τ a) (inl l) y%function) (σ s)))%hierarchy.
  (** [F_i] shifted by [ζ] in its variable slots. *)
  Local Notation shift := (fun s => ck_arg ζh (fun _ => 0) (fun _ _ => 0) (σ s)).
  Local Notation Fζ := (fun i w => F i (fun s => w s + shift s)).

  (** [F_i] has the expansion [f_i] of radius [r] at the initial values at [(ζ, 0)]. *)
  Context (hF : forall i h, sum_fin N (fun s => Rabs (h s)) < r ->
             mps_sum (f i) h (F i (fun s => w0 s + h s))).

  (** The shifted [F_i] has the expansion [f_i] at the initial values at [0]. *)
  Lemma ck_at_shift_expansion (i : Fin m) (h : Fin N -> R)
    (hh : sum_fin N (fun s => Rabs (h s)) < r)
    : mps_sum (f i) h
        (Fζ i (fun s => ck_arg (fun _ => 0) (fun a => Ψ (τ a) (fun _ => 0%nat))
                         (fun l a => mps_deriv n' l (Ψ (τ a)) (fun _ => 0%nat)) (σ s)
                       + h s)).
  Proof.
    refine (transport (mps_sum (f i) h) _ (hF i h hh)). cbn beta. apply ap.
    apply path_forall; intro s. destruct (σ s) as [l | k | l k]; cbn; cring_paths.
  Qed.

  (** The arguments of [F_i] for the translated unknowns are those of the shifted [F_i]
      for the unknowns. *)
  Lemma ck_at_arg (U : ck_hi_ix n' q -> (Fin (S n') -> R) -> R)
    (P : ck_hi_ix n' q -> Fin (S n') -> (Fin (S n') -> R) -> R) (y : Fin (S n') -> R)
    : A (fun x y => U x (fun j => y j - ζh j)) (fun x j y => P x j (fun j' => y j' - ζh j')) y
      = (fun s => A U P (fun j => y j - ζh j) s + shift s).
  Proof.
    apply path_forall; intro s. cbn beta. destruct (σ s) as [l | k | l k]; cbn; cring_paths.
  Qed.

  (** Corollary 20 at [(ζ, 0)], existence: the solution of [cauchy_kowalevski_higher_fun]
      for the shifted [F_i], translated by [(ζ, 0)]. *)
  Theorem cauchy_kowalevski_higher_at
    : {ε : R & ((0 < ε) *
       {U : ck_hi_ix n' q -> (Fin (S n') -> R) -> R &
        {P : ck_hi_ix n' q -> Fin (S n') -> (Fin (S n') -> R) -> R &
         ((forall x y, D y < ε ->
             mps_sum (ck_hi_coef q τ σ f Ψ x) (fun j => y j - ζh j) (U x y))
          * (forall x j y, D y < ε -> rpartial (U x) y j (P x j y))
          * (forall x y, D y < ε -> y (inr tt) = 0 ->
               mps_sum (Ψ x) (fun l => y (inl l) - ζ l) (U x y))
          * (forall i α' h y, D y < ε -> P (i; (α'; (q i; h))) (inr tt) y = F i (A U P y))
          * (forall i α' k h h' y, D y < ε ->
               P (i; (α'; (k; h))) (inr tt) y = U (i; (α'; (S k; h'))) y)
          * (forall i α' k (l : Fin n') h h' y, D y < ε ->
               P (i; (α'; (k; h))) (inl l) y = U (i; (minc l α'; (k; h'))) y))%type}})%type}.
  Proof.
    destruct (cauchy_kowalevski_higher_fun q Q hQ τ σ M r hM hr f hfM ψ hψ Fζ
                ck_at_shift_expansion) as [ε [hε [U [P [[[[[hs hp] h0] h53] h56] hsp]]]]].
    exists ε. split; [exact hε |].
    exists (fun x y => U x (fun j => y j - ζh j)), (fun x j y => P x j (fun j' => y j' - ζh j')).
    refine (_, _, _, _, _, _).
    - exact (fun x y hy => hs x _ hy).
    - exact (fun x j y hy => rpartial_shift (U x) (fun k => - ζh k) y j _ (hp x j _ hy)).
    - intros x y hy h0y. refine (h0 x _ hy _). cbn. rewrite h0y. cring_paths.
    - intros i α' h y hy. rewrite ck_at_arg. exact (h53 i α' h _ hy).
    - exact (fun i α' k h h' y hy => h56 i α' k h h' _ hy).
    - exact (fun i α' k l h h' y hy => hsp i α' k l h h' _ hy).
  Qed.

  (** Uniqueness at [(ζ, 0)]: a solution given by families at [(ζ, 0)] with
      [|(v_x)_α| t^|α| ≤ C] has the coefficients [ck_hi_coef]. *)
  Theorem ck_hi_unique_at (v : ck_hi_ix n' q -> (Fin (S n') -> nat) -> R) (C t : R)
    (ht : 0 < t) (hvC : forall x α, Rabs (v x α) * pow t (mdeg α) ≤ C)
    (U : ck_hi_ix n' q -> (Fin (S n') -> R) -> R)
    (P : ck_hi_ix n' q -> Fin (S n') -> (Fin (S n') -> R) -> R)
    (hU : forall x y, D y < t -> mps_sum (v x) (fun j => y j - ζh j) (U x y))
    (hP : forall x j y, D y < t -> rpartial (U x) y j (P x j y))
    (h0 : forall x y, D y < t -> y (inr tt) = 0 ->
       mps_sum (Ψ x) (fun l => y (inl l) - ζ l) (U x y))
    (h53 : forall i α' h y, D y < t -> P (i; (α'; (q i; h))) (inr tt) y = F i (A U P y))
    (h56 : forall i α' k h h' y, D y < t ->
       P (i; (α'; (k; h))) (inr tt) y = U (i; (α'; (S k; h'))) y)
    (hsp : forall i α' k (l : Fin n') h h' y, D y < t ->
       P (i; (α'; (k; h))) (inl l) y = U (i; (minc l α'; (k; h'))) y)
    (x : ck_hi_ix n' q)
    : v x = ck_hi_coef q τ σ f Ψ x.
  Proof.
    pose (U0 := fun x y => U x (fun j => y j + ζh j)).
    pose (P0 := fun x j y => P x j (fun j' => y j' + ζh j')).
    assert (e : forall y : Fin (S n') -> R, (fun j => (y j + ζh j) - ζh j) = y)
      by (intro y; apply path_forall; intro j; cring_paths).
    assert (hD : forall y : Fin (S n') -> R, D (fun j => y j + ζh j)
                                             = sum_fin (S n') (fun i => Rabs (y i)))
      by (intro y; apply (ap (sum_fin (S n'))); apply path_forall; intro i;
          apply (ap Rabs); cring_paths).
    refine (ck_hi_unique_fun q Q hQ τ σ M r hM hr f hfM ψ hψ Fζ ck_at_shift_expansion
              v C t ht hvC U0 P0 _ _ _ _ _ _ x).
    - intros x' y hy. rewrite <- hD in hy. pose proof (hU x' _ hy) as h1.
      rewrite e in h1. exact h1.
    - intros x' j y hy. rewrite <- hD in hy.
      exact (rpartial_shift (U x') ζh y j _ (hP x' j _ hy)).
    - intros x' y hy h0y. rewrite <- hD in hy.
      pose proof (h0 x' _ hy) as h1. cbn in h1.
      assert (e' : (fun l => y (inl l) + ζ l - ζ l) = (fun l => y (inl l)))
        by (apply path_forall; intro l; cring_paths).
      rewrite e' in h1. apply h1. rewrite h0y. cring_paths.
    - intros i α' h y hy. rewrite <- hD in hy. unfold P0. rewrite (h53 i α' h _ hy).
      apply ap. apply path_forall; intro s. unfold U0. cbn beta.
      destruct (σ s) as [l | k | l k]; cbn; cring_paths.
    - intros i α' k h h' y hy. rewrite <- hD in hy. exact (h56 i α' k h h' _ hy).
    - intros i α' k l h h' y hy. rewrite <- hD in hy. exact (hsp i α' k l h h' _ hy).
  Qed.

End At.
