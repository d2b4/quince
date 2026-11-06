(** A chart with boundary restricts to a chart of the boundary. For a chart [i]
    meeting the boundary, [φ'] drops the [0]th coordinate of [φ], [ψ'] prepends
    [0] and applies [ψ], and the domain is the slice [V' t := Vc (0, t)]
    ([boundary_phi], [boundary_psi], [boundary_cod]). These make an [IsChart] on
    the subspace of boundary points ([ischart_boundary]).

    Original, following Michor, *Topics in Differential Geometry* (2008),
    author's PDF, 10.8 (p. 128). Since [ψ'] is a total map into the boundary,
    which may be empty, a chart of the boundary carries a boundary point in its
    domain as the value off [V'] ([boundary_index]).

    Contents:
    1. Dropping and prepending a coordinate
    2. The chart

    Layer: Differential.
    Dependencies: CkOn, SmoothOn, Chart, VecInsert, VecPrepend, PrependAlternating,
    HalfSpace, HalfAtlas, HalfBoundary; Topology Space, Subspace; Tensor WedgeOne; Analysis OpenVec;
    LinearAlgebra DotProduct, EuclideanNorm; Algebra FreeModule; Combinatorics ListSum;
    Reals Axioms, Derived, Ring, Inequalities; Hierarchy FinSets, Operations, Notations,
    Subsets; HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets.
From Quince.Reals Require Import Axioms Derived Ring Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Tensor Require Import WedgeOne.
From Quince.Analysis Require Import OpenVec.
From Quince.Topology Require Import Space Subspace.
From Quince.Differential Require Import CkOn SmoothOn Chart VecInsert VecPrepend
  PrependAlternating HalfSpace HalfAtlas HalfBoundary.

Local Open Scope hierarchy_scope.

(** * 1. Dropping and prepending a coordinate *)

Definition fdrop {k : nat} (x : fvec (R := R) k.+1) : fvec (R := R) k
  := fun q => x (fskip k fin_zero q).

Example fdrop_at {k : nat} (x : fvec (R := R) k.+1) (q : Fin k)
  : fdrop x q = x (fskip k fin_zero q)
  := idpath.

Section Surgery.

  Context `{Funext}.

  Lemma fdrop_prepend {k : nat} (a : R) (t : fvec (R := R) k) : fdrop (fprepend a t) = t.
  Proof. apply path_forall; intro q. exact (fprepend_skip a t q). Qed.

  Lemma fprepend_fdrop {k : nat} (x : fvec (R := R) k.+1) : fprepend (x fin_zero) (fdrop x) = x.
  Proof.
    apply path_forall. refine (fskip_cases k fin_zero _ _ _).
    - exact (fprepend_zero _ _).
    - intro q. exact (fprepend_skip _ _ q).
  Qed.

  (** A point with [x₀ = 0] is the slice point of its last coordinates. *)
  Lemma fprepend_zero_fdrop {k : nat} (x : fvec (R := R) k.+1) (h : x fin_zero = 0)
    : fprepend 0 (fdrop x) = x.
  Proof. rewrite <- h. exact (fprepend_fdrop x). Qed.

  Lemma dot_self_split {k : nat} (x : fvec (R := R) k.+1)
    : dot x x = x fin_zero * x fin_zero + dot (fdrop x) (fdrop x).
  Proof. exact (sum_fin_first k (fun i => x i * x i)). Qed.

  Lemma dot_fdrop_le {k : nat} (x : fvec (R := R) k.+1) : dot (fdrop x) (fdrop x) ≤ dot x x.
  Proof.
    rewrite (dot_self_split x).
    pose proof (Rle_0_sqr (x fin_zero)) as h. linarith.
  Qed.

  Lemma dot_prepend_zero {k : nat} (t : fvec (R := R) k)
    : dot (fprepend 0 t) (fprepend 0 t) = dot t t.
  Proof.
    rewrite (dot_self_split (fprepend 0 t)), (fprepend_zero (0 : R) t), (fdrop_prepend 0 t).
    ring_paths.
  Qed.

  Lemma fprepend_plus {k : nat} (t u : fvec (R := R) k)
    : fprepend 0 (t + u) = fprepend 0 t + fprepend 0 u.
  Proof.
    apply path_forall. refine (fskip_cases k fin_zero _ _ _).
    - change (fprepend (0 : R) (t + u) fin_zero = fprepend (0 : R) t fin_zero + fprepend (0 : R) u fin_zero).
      rewrite !fprepend_zero. ring_paths.
    - intro q.
      change (fprepend (0 : R) (t + u) (fskip k fin_zero q)
              = fprepend (0 : R) t (fskip k fin_zero q) + fprepend (0 : R) u (fskip k fin_zero q)).
      rewrite !fprepend_skip. reflexivity.
  Qed.

  Lemma isopenvec_fdrop {k : nat} (W : fvec (R := R) k -> HProp) (oW : IsOpenVec W)
    : IsOpenVec (fun x : fvec (R := R) k.+1 => W (fdrop x)).
  Proof.
    intros x wx. pose proof (oW _ wx) as h. strip_truncations. destruct h as [r [pr h]].
    apply tr. exists r. refine (pr, fun v hv => h (fdrop v) _).
    exact (Rle_lt_trans _ _ _ (dot_fdrop_le v) hv).
  Qed.

  (** The slice of an open subset of the half-space is open. *)
  Lemma isopenhalf_slice {k : nat} (A : fvec (R := R) k.+1 -> HProp) (oA : IsOpenHalf A)
    : IsOpenVec (fun t : fvec (R := R) k => A (fprepend 0 t)).
  Proof.
    intros t at'. pose proof (snd oA _ at') as h. strip_truncations. destruct h as [r [pr h]].
    apply tr. exists r. refine (pr, fun v hv => _).
    rewrite (fprepend_plus t v).
    refine (h (fprepend 0 v) _ _).
    - rewrite (dot_prepend_zero v). exact hv.
    - rewrite <- (fprepend_plus t v). change (fprepend (0 : R) (t + v) fin_zero ≤ 0).
      rewrite (fprepend_zero (0 : R) (t + v)). exact (Rle_refl 0).
  Qed.

  Lemma isopenvec_slice {k : nat} (W : fvec (R := R) k.+1 -> HProp) (oW : IsOpenVec W)
    : IsOpenVec (fun t : fvec (R := R) k => W (fprepend 0 t)).
  Proof.
    intros t wt. pose proof (oW _ wt) as h. strip_truncations. destruct h as [r [pr h]].
    apply tr. exists r. refine (pr, fun v hv => _).
    rewrite (fprepend_plus t v). refine (h (fprepend 0 v) _).
    rewrite (dot_prepend_zero v). exact hv.
  Qed.

End Surgery.

(** * 2. The chart *)

Section Chart.

  Context `{ExcludedMiddle} `{Funext} {M : Type} `{Open M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n.+1)
    (psi : I -> fvec (R := R) n.+1 -> M) (Vc : I -> fvec (R := R) n.+1 -> HProp)
    `{!IsHalfAtlas Uc phi psi Vc}.

  (** The boundary with the subspace topology. *)
  Definition boundary_space : Type := {x : M & boundary_point Uc phi x}.

  Global Instance open_boundary_space : Open boundary_space
    := open_sub (boundary_point Uc phi).

  (** A chart with a boundary point in its domain. *)
  Definition boundary_index : Type := {i : I & {p : boundary_space & Uc i p.1}}.

  Definition boundary_dom (c : boundary_index) : boundary_space -> HProp
    := fun p => Uc c.1 p.1.

  Definition boundary_phi (c : boundary_index) (p : boundary_space) : fvec (R := R) n
    := fdrop (phi c.1 p.1).

  Definition boundary_cod (c : boundary_index) : fvec (R := R) n -> HProp
    := fun t => Vc c.1 (fprepend 0 t).

  Example boundary_phi_at (c : boundary_index) (p : boundary_space) (q : Fin n)
    : boundary_phi c p q = phi c.1 p.1 (fskip n fin_zero q)
    := idpath.

  Example boundary_cod_at (c : boundary_index) (t : fvec (R := R) n)
    : boundary_cod c t = Vc c.1 (fprepend 0 t)
    := idpath.

  Lemma slice_boundary_point (i : I) (t : fvec (R := R) n) (h : Vc i (fprepend 0 t))
    : boundary_point Uc phi (psi i (fprepend 0 t)).
  Proof.
    apply tr. exists i.
    refine (hchart_maps_from (IsHalfChart := hatlas_chart i) _ h, _).
    rewrite (hchart_right (IsHalfChart := hatlas_chart i) _ h).
    exact (fprepend_zero (0 : R) t).
  Qed.

  Definition boundary_psi (c : boundary_index) (t : fvec (R := R) n) : boundary_space
    := match LEM (boundary_cod c t) _ with
       | inl h => (psi c.1 (fprepend 0 t); slice_boundary_point c.1 t h)
       | inr _ => c.2.1
       end.

  Lemma boundary_psi_on (c : boundary_index) (t : fvec (R := R) n) (h : boundary_cod c t)
    : (boundary_psi c t).1 = psi c.1 (fprepend 0 t).
  Proof.
    unfold boundary_psi. destruct (LEM (boundary_cod c t) _) as [p | p].
    - reflexivity.
    - exact (Empty_rec (p h)).
  Qed.

  (** At a boundary point in the chart, [φ] has [x₀ = 0]. *)
  Lemma boundary_phi_slice (c : boundary_index) (p : boundary_space) (u : boundary_dom c p)
    : fprepend 0 (boundary_phi c p) = phi c.1 p.1.
  Proof.
    exact (fprepend_zero_fdrop _ (fst (boundary_point_chart Uc phi psi Vc c.1 p.1 u) p.2)).
  Qed.

  Global Instance ischart_boundary (c : boundary_index)
    : IsChart (boundary_dom c) (boundary_phi c) (boundary_psi c) (boundary_cod c).
  Proof.
    pose proof (hatlas_chart c.1) as hc.
    snapply Build_IsChart.
    - intros p up. exact (tr (Uc c.1; (hchart_open_dom, up, fun q hq => hq))).
    - exact (isopenhalf_slice _ hchart_open_cod).
    - intros p u. change (Vc c.1 (fprepend 0 (boundary_phi c p))).
      rewrite (boundary_phi_slice c p u). exact (hchart_maps_to p.1 u).
    - intros t h. change (Uc c.1 (boundary_psi c t).1). rewrite (boundary_psi_on c t h).
      exact (hchart_maps_from _ h).
    - intros p u. apply path_sigma_hprop.
      assert (hv : boundary_cod c (boundary_phi c p)).
      { change (Vc c.1 (fprepend 0 (boundary_phi c p))).
        rewrite (boundary_phi_slice c p u). exact (hchart_maps_to p.1 u). }
      rewrite (boundary_psi_on c _ hv), (boundary_phi_slice c p u).
      exact (hchart_left p.1 u).
    - intros t h. unfold boundary_phi. rewrite (boundary_psi_on c t h).
      rewrite (hchart_right _ h). exact (fdrop_prepend 0 t).
    - intros O oO t [ht ot].
      pose proof (oO _ ot) as hU. strip_truncations. destruct hU as [U [[oU ut] sU]].
      rewrite (boundary_psi_on c t ht) in ut.
      pose proof (isopenhalf_slice _ (hchart_open_image U oU) t (ht, ut)) as hr.
      strip_truncations. destruct hr as [r [pr hr]].
      apply tr. exists r. refine (pr, fun k hk => _).
      destruct (hr k hk) as [h1 h2]. refine (h1, sU _ _).
      rewrite (boundary_psi_on c _ h1). exact h2.
    - intros W oW p [u wp].
      pose proof (hchart_open_preimage _ (isopenvec_fdrop W oW)) as hO.
      exact (tr (_; (hO, (u, wp), fun q hq => (fst hq, snd hq)))).
  Qed.

End Chart.
