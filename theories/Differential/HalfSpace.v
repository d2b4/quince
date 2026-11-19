(** The half-space model of a manifold with boundary. [halfspace n] is
    [{x : Rⁿ⁺¹ | x₀ ≤ 0}], and [IsOpenHalf A] says [A] is an open subset of it.
    A map on such an [A] is smooth when near each point of [A] it is the
    restriction of a smooth map on an open set of [Rⁿ⁺¹] ([IsSmoothHalf]);
    these maps contain the identity and compose ([issmoothhalf_idmap],
    [issmoothhalf_compose]). A point off the boundary has a ball inside [A]
    ([isopenhalf_interior]).

    Original, following Michor, *Topics in Differential Geometry* (2008),
    author's PDF, 10.8 (p. 128), whose half-space [x₁ ≤ 0] this keeps, with
    the first coordinate indexed from [0]. Michor asks one smooth map on an open
    neighbourhood of the whole domain; asking it near each point is weaker, and
    [issmoothhalf_restrict] gives the local form from Michor's.

    Contents:
    1. The half-space and its open subsets
    2. Smooth maps

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import FrechetDerivative DirectionalDerivative OpenVec OpenSubsets.
From Quince.Differential Require Import CkOn SmoothOn C1On Atlas.

Local Open Scope hierarchy_scope.

(** * 1. The half-space and its open subsets *)

Definition halfspace `{ua : Univalence} (n : nat) : fvec (R := R) n.+1 -> HProp
  := fun x => Build_HProp (x fin_zero ≤ 0).

Example halfspace_at `{ua : Univalence} (n : nat) (x : fvec (R := R) n.+1)
  : halfspace n x = Build_HProp (x fin_zero ≤ 0)
  := idpath.

(** [A] lies in the half-space, and each of its points has a ball whose part
    in the half-space lies in [A]. *)
Definition IsOpenHalf `{ua : Univalence} {n : nat} (A : fvec (R := R) n.+1 -> HProp) : Type
  := prod (forall y, A y -> halfspace n y)
       (forall y, A y -> merely {r : R & prod (0 < r)
          (forall k, dot k k < r -> halfspace n (y + k) -> A (y + k))}).

Example isopenhalf_at `{ua : Univalence} {n : nat} (A : fvec (R := R) n.+1 -> HProp)
  : IsOpenHalf A
    = prod (forall y, A y -> halfspace n y)
        (forall y, A y -> merely {r : R & prod (0 < r)
           (forall k, dot k k < r -> halfspace n (y + k) -> A (y + k))})
  := idpath.

(** * 2. Smooth maps *)

(** Near each point of [A], [f] is the restriction of a smooth map. *)
Definition IsSmoothHalf `{lem : ExcludedMiddle} `{ua : Univalence}
    {n m : nat} (A : fvec (R := R) n.+1 -> HProp)
  (f : fvec (R := R) n.+1 -> fvec (R := R) m) : Type
  := forall y, A y -> merely {W : fvec (R := R) n.+1 -> HProp
       & {F : fvec (R := R) n.+1 -> fvec (R := R) m
          & prod (prod (IsOpenVec W) (W y))
              (prod (IsSmoothMapOn W F) (forall z, W z -> A z -> F z = f z))}}.

Example issmoothhalf_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {n m : nat} (A : fvec (R := R) n.+1 -> HProp)
  (f : fvec (R := R) n.+1 -> fvec (R := R) m)
  : IsSmoothHalf A f
    = forall y, A y -> merely {W : fvec (R := R) n.+1 -> HProp
        & {F : fvec (R := R) n.+1 -> fvec (R := R) m
           & prod (prod (IsOpenVec W) (W y))
               (prod (IsSmoothMapOn W F) (forall z, W z -> A z -> F z = f z))}}
  := idpath.

Section HalfSpace.

  (** ** Open subsets *)

  Lemma coord_sq_le_dot `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (k : fvec (R := R) n) (j : Fin n) : k j * k j ≤ dot k k.
  Proof.
    pose proof (cauchy_schwarz k (fbasis n j)) as h.
    rewrite (dot_fbasis_r k j), (dot_fbasis_r (fbasis n j) j) in h.
    assert (e : fbasis n j j = 1 :> R) by exact (kronecker_refl n j).
    assert (e1 : dot k k * 1 = dot k k) by cring_paths.
    rewrite e, e1 in h. exact h.
  Qed.

  (** A point off the boundary has a ball inside [A]. *)
  Lemma isopenhalf_interior `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (A : fvec (R := R) n.+1 -> HProp) (oA : IsOpenHalf A)
    (y : fvec (R := R) n.+1) (ay : A y) (hy : y fin_zero < 0)
    : merely {r : R & prod (0 < r) (forall k, dot k k < r -> A (y + k))}.
  Proof.
    pose proof (snd oA y ay) as h. strip_truncations. destruct h as [r [pr h]].
    assert (py : 0 < y fin_zero * y fin_zero).
    { apply Rsqr_pos. intro z. rewrite z in hy. exact (Rlt_irrefl _ hy). }
    apply tr. exists (Rmin r (y fin_zero * y fin_zero)). refine (Rmin_pos _ _ pr py, _).
    intros k hk. refine (h k (Rlt_le_trans _ _ _ hk (Rmin_l _ _)) _).
    pose proof (coord_sq_le_dot k fin_zero) as hc.
    pose proof (Rlt_le_trans _ _ _ hk (Rmin_r _ _)) as hm.
    assert (hs : k fin_zero * k fin_zero ≤ (- y fin_zero) * (- y fin_zero)).
    { assert (e : (- y fin_zero) * (- y fin_zero) = y fin_zero * y fin_zero) by cring_paths.
      rewrite e. linarith. }
    pose proof (Rle_abs (k fin_zero)) as ha.
    pose proof (abs_le_of_sq_le (k fin_zero) (- y fin_zero) ltac:(linarith) hs) as hb.
    change (y fin_zero + k fin_zero ≤ 0). linarith.
  Qed.

  (** ** Smooth maps *)

  (** Michor's form: one smooth map on an open neighbourhood of [A]. *)
  Theorem issmoothhalf_restrict `{lem : ExcludedMiddle} `{ua : Univalence}
      {n m : nat} (A : fvec (R := R) n.+1 -> HProp)
    (W : fvec (R := R) n.+1 -> HProp) (oW : IsOpenVec W) (sAW : forall y, A y -> W y)
    (F f : fvec (R := R) n.+1 -> fvec (R := R) m) (hF : IsSmoothMapOn W F)
    (e : forall z, A z -> F z = f z)
    : IsSmoothHalf A f.
  Proof.
    intros y ay. apply tr. exists W, F. exact ((oW, sAW y ay), (hF, fun z _ az => e z az)).
  Qed.

  Theorem issmoothhalf_idmap `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (A : fvec (R := R) n.+1 -> HProp)
    : IsSmoothHalf A idmap.
  Proof.
    refine (issmoothhalf_restrict A (fun _ => Build_HProp Unit) isopenvec_full
              (fun _ _ => tt) idmap idmap _ (fun _ _ => idpath)).
    intro i. exact (issmoothon_coord _ isopenvec_full i).
  Qed.

  Lemma issmoothmapon_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W)
    (F : fvec (R := R) n -> fvec (R := R) m) (hF : IsSmoothMapOn W F)
    (x : fvec (R := R) n) (wx : W x)
    : continuous_at_vec F x.
  Proof.
    pose proof (deriv_of_isckmapon W oW 0 F (fun i => issmoothon_isckon W _ (hF i) 1)) as hD.
    strip_truncations. destruct hD as [D [hD _]].
    exact (deriv_continuous F x _ (hD x wx)).
  Qed.

  Theorem issmoothhalf_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m k : nat} (A : fvec (R := R) n.+1 -> HProp)
    (B : fvec (R := R) m.+1 -> HProp) (f : fvec (R := R) n.+1 -> fvec (R := R) m.+1)
    (g : fvec (R := R) m.+1 -> fvec (R := R) k) (hAB : forall y, A y -> B (f y))
    (hf : IsSmoothHalf A f) (hg : IsSmoothHalf B g)
    : IsSmoothHalf A (fun y => g (f y)).
  Proof.
    intros y ay.
    pose proof (hf y ay) as h1. pose proof (hg (f y) (hAB y ay)) as h2.
    strip_truncations.
    destruct h1 as [W [F [[oW wy] [sF eF]]]], h2 as [W' [G [[oW' wy'] [sG eG]]]].
    apply tr. exists (W ⊓ preimage F W'), (fun z => G (F z)).
    assert (oV : IsOpenVec (W ⊓ preimage F W')).
    { exact (isopenvec_preimage W W' F oW oW' (issmoothmapon_continuous W oW F sF)). }
    refine ((oV, (wy, _)), (_, _)).
    - change (W' (F y)). rewrite (eF y wy ay). exact wy'.
    - refine (issmoothmapon_compose _ oV W' oW' F G (fun z hz => snd hz) _ sG).
      intro i. exact (issmoothon_subset W _ (fun z hz => fst hz) _ (sF i)).
    - intros z [wz wz'] az.
      pose proof (transport (fun u => W' u) (eF z wz az) wz') as wf.
      rewrite (eF z wz az). exact (eG (f z) wf (hAB z az)).
  Qed.

End HalfSpace.
