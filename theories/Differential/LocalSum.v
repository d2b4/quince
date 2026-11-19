(** Locally finite sums of smooth functions on a manifold, the step of
    Michor's partition of unity that sums the bumps. Smoothness is
    local: a function equal near every point to a smooth function is
    smooth ([issmoothfunction_local]), read through each chart by
    Differential/SmoothLocal. Finite sums and products of smooth
    functions are smooth. A sequence [f] of functions on [M] is locally
    finite ([IsLocallyFinite f]) when each point has an open
    neighbourhood [O] and a bound [N] with [f m = 0] on [O] for
    [m ≥ N]. Its sum ([lf_sum]) is, at each point, the value at which
    the partial sums stop: on [O] it is [Σ_{m<N} f m]
    ([lf_sum_eq]), so it is smooth when every [f m] is
    ([issmoothfunction_lf_sum]). Example: the zero sequence is locally
    finite, with sum [0].

    Original, following Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), author's PDF, proof of
    1.5 (p. 5): "g := Σₙ gₙ is smooth, since it is locally only a
    finite sum".

    Contents:
    1. Partial sums that stop
    2. Smoothness is local on a manifold
    3. Finite sums and products
    4. Locally finite sums

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets RangeSum.
From Quince.Reals Require Import Axioms Derived.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space.
From Quince.Differential Require Import SmoothLocal Chart Atlas.

Local Open Scope hierarchy_scope.

(** * 1. Partial sums that stop *)

(** A sequence [0] from [N] on has its partial sums fixed from [N] on. *)
Lemma sum_range_stable `{ua : Univalence}
    (a : nat -> R) (N : nat) (ha : forall d, a (N + d)%nat = 0) (d : nat)
  : sum_range a (N + d)%nat = sum_range a N.
Proof.
  induction d as [| d IH].
  - exact (ap (sum_range a) (nat_add_zero_r N)).
  - rewrite nat_add_succ_r. change (sum_range a (N + d)%nat + a (N + d)%nat = sum_range a N).
    rewrite IH, ha. exact (Rplus_0_r _).
Qed.

(** The value at which the partial sums stop, if they do, is unique. *)
Definition StopValue (a : nat -> R) : Type
  := {v : R & merely {N : nat & forall d, sum_range a (N + d)%nat = v}}.

Global Instance ishprop_stopvalue `{ua : Univalence} (a : nat -> R) : IsHProp (StopValue a).
Proof.
  apply hprop_allpath. intros [v hv] [w hw]. apply path_sigma_hprop; cbn.
  strip_truncations. destruct hv as [N hN], hw as [K hK].
  exact ((hN K)^ @ ap (sum_range a) (nat_add_comm N K) @ hK N).
Qed.

Definition stop_value_at `{ua : Univalence}
    (a : nat -> R) (N : nat) (ha : forall m, (N <= m)%nat -> a m = 0)
  : StopValue a
  := (sum_range a N; tr (N; sum_range_stable a N (fun d => ha _ (leq_add_r N d)))).

Example stop_value_zero `{ua : Univalence}
    : (stop_value_at (fun _ => 0) 0 (fun _ _ => idpath)).1 = 0
  := idpath.

Section LocalSum.

  (** * 2. Smoothness is local on a manifold *)

  Theorem issmoothfunction_local `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !Funext} {M : Type} {H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc} (f : M -> R)
    (hf : forall x, merely {O : M -> HProp & {g : M -> R
           & (is_open O * O x * IsSmoothFunction psi Vc g * (forall y, O y -> f y = g y))%type}})
    : IsSmoothFunction psi Vc f.
  Proof.
    intro i. apply issmoothon_local. intros y vy.
    pose proof (hf (psi i y)) as h. strip_truncations. destruct h as [O [g [[[oO hx] hg] hfg]]].
    refine (tr (Vc i ⊓ preimage (psi i) O; (chart_open_image (IsChart := atlas_chart i) O oO,
                                             (vy, hx), fun z hz => fst hz, _))).
    refine (issmoothon_ext _ (fun z => g (psi i z)) _ (fun z hz => (hfg _ (snd hz))^) _).
    exact (issmoothon_subset (Vc i) _ (fun z hz => fst hz) _ (hg i)).
  Qed.

  (** * 3. Finite sums and products *)

  Lemma issmoothfunction_sum_range `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !Funext} {M : Type} {H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f : nat -> M -> R) (hf : forall m, IsSmoothFunction psi Vc (f m))
    (N : nat) : IsSmoothFunction psi Vc (fun x => sum_range (fun m => f m x) N).
  Proof.
    induction N as [| N IH].
    - exact (issmoothfunction_const Uc phi psi Vc 0).
    - exact (issmoothfunction_plus Uc phi psi Vc _ _ IH (hf N)).
  Qed.

  Lemma issmoothfunction_prod_range `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !Funext} {M : Type} {H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f : nat -> M -> R) (hf : forall m, IsSmoothFunction psi Vc (f m))
    (N : nat) : IsSmoothFunction psi Vc (fun x => prod_range (fun m => f m x) N).
  Proof.
    induction N as [| N IH].
    - exact (issmoothfunction_const Uc phi psi Vc 1).
    - exact (issmoothfunction_mult Uc phi psi Vc _ _ IH (hf N)).
  Qed.

  (** * 4. Locally finite sums *)

  (** Near each point, all but the first [N] terms vanish. *)
  Definition IsLocallyFinite {M : Type} {H0 : Open M} (f : nat -> M -> R) : Type
    := forall x, merely {O : M -> HProp & {N : nat
         & (is_open O * O x * (forall m y, O y -> (N <= m)%nat -> f m y = 0))%type}}.

  Example islocallyfinite_zero
      {M : Type} {H0 : Open M} `{H1 : !IsTopology M} : IsLocallyFinite (fun _ _ => 0)
    := fun x => tr (⊤; (0%nat; (open_top, tt, fun _ _ _ _ => idpath))).

  Definition lf_sum `{ua : Univalence}
      {M : Type} {H0 : Open M} (f : nat -> M -> R) (hf : IsLocallyFinite f) (x : M) : R.
  Proof.
    refine (Trunc_rec (A := {O : M -> HProp & {N : nat & _}})
              (fun h => stop_value_at (fun m => f m x) h.2.1 _) (hf x)).1.
    exact (fun m hm => snd h.2.2 m x (snd (fst h.2.2)) hm).
  Defined. (* computes: lf_sum_zero *)

  (** On a neighbourhood where the terms from [N] on vanish, the sum is
      the first [N] terms'. *)
  Lemma lf_sum_eq `{ua : Univalence}
      {M : Type} {H0 : Open M}
      (f : nat -> M -> R) (hf : IsLocallyFinite f) (O : M -> HProp) (N : nat)
    (hz : forall m y, O y -> (N <= m)%nat -> f m y = 0) (y : M) (oy : O y)
    : lf_sum f hf y = sum_range (fun m => f m y) N.
  Proof.
    unfold lf_sum.
    exact (ap pr1 (path_ishprop _ (stop_value_at (fun m => f m y) N (fun m hm => hz m y oy hm)))).
  Qed.

  Example lf_sum_zero `{ua : Univalence}
      {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      (x : M) : lf_sum (fun _ _ => 0) islocallyfinite_zero x = 0
    := idpath.

  Theorem issmoothfunction_lf_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !Funext} {M : Type} {H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f : nat -> M -> R) (hf : IsLocallyFinite f)
    (hs : forall m, IsSmoothFunction psi Vc (f m))
    : IsSmoothFunction psi Vc (lf_sum f hf).
  Proof.
    apply (issmoothfunction_local Uc phi psi Vc). intro x. pose proof (hf x) as h. strip_truncations.
    destruct h as [O [N [[oO ox] hz]]].
    exact (tr (O; (fun y => sum_range (fun m => f m y) N;
                   (oO, ox, (issmoothfunction_sum_range Uc phi psi Vc) f hs N, lf_sum_eq f hf O N hz)))).
  Qed.

End LocalSum.
