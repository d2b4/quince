(** The boundary of a manifold with boundary is a manifold of one dimension
    less. The charts of [Differential/BoundaryChart] form a smooth atlas
    ([issmoothatlas_boundary]): near a point, a transition is the restriction to
    the slice [x₀ = 0] of a smooth extension of a transition of [M], with its
    [0]th coordinate dropped. A subspace of a Hausdorff space with a countable
    base has both ([ishausdorff_sub], [issecondcountable_sub]), so the boundary
    does ([ishausdorff_boundary], [issecondcountable_boundary]). In the half-space
    a chart of the boundary is defined on all of [Rⁿ] ([boundary_cod_model]).

    Original, following Michor, *Topics in Differential Geometry* (2008),
    author's PDF, 10.8 (p. 128), who calls this obvious. As in
    [Differential/HalfAtlas], a manifold here has one atlas and is Hausdorff with
    a countable base, where Michor's is second countable and metrizable with an
    equivalence class of atlases; that the boundary is metrizable is not proved.

    Contents:
    1. The smooth atlas
    2. Hausdorff with a countable base
    3. The half-space

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Algebra Require Import FreeModule.
From Quince.Tensor Require Import WedgeOne.
From Quince.Analysis Require Import OpenVec OpenSubsets.
From Quince.Topology Require Import Space Subspace Base FilterLimit.
From Quince.Differential Require Import CkOn SmoothOn SmoothLocal Chart Atlas VecInsert VecPrepend
  HalfSpace HalfAtlas HalfBoundary BoundaryChart.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The smooth atlas *)

Section BoundaryAtlas.

  Context `{Funext}.

  Lemma issmoothmapon_fprepend {k : nat} (U : fvec (R := R) k -> HProp) (oU : IsOpenVec U)
    : IsSmoothMapOn U (fun t => fprepend (0 : R) t).
  Proof.
    refine (fskip_cases k fin_zero (fun i => IsSmoothOn U (fun t => fprepend (0 : R) t i)) _ _).
    - exact (issmoothon_ext U _ _ (fun y _ => (fprepend_zero (0 : R) y)^) (issmoothon_const U oU 0)).
    - intro q.
      exact (issmoothon_ext U _ _ (fun y _ => (fprepend_skip (0 : R) y q)^) (issmoothon_coord U oU q)).
  Qed.

  Context {M : Type} `{Open M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n.+1)
    (psi : I -> fvec (R := R) n.+1 -> M) (Vc : I -> fvec (R := R) n.+1 -> HProp)
    `{!IsHalfAtlas Uc phi psi Vc}.

  Local Notation dom := (boundary_dom Uc phi).
  Local Notation chi := (boundary_phi Uc phi).
  Local Notation theta := (boundary_psi Uc phi psi Vc).
  Local Notation cod := (boundary_cod Uc phi Vc).

  Global Instance issmoothatlas_boundary : IsSmoothAtlas dom chi theta cod.
  Proof.
    snapply Build_IsSmoothAtlas.
    - exact (ischart_boundary Uc phi psi Vc).
    - intro p. pose proof (hatlas_cover p.1) as h. strip_truncations.
      destruct h as [i u]. exact (tr ((i; (p; u)); u)).
    - intros c d. apply issmoothmapon_local. intros t [ht ut].
      pose proof (transport (fun x => Uc d.1 x) (boundary_psi_on Uc phi psi Vc c t ht) ut) as ut'.
      pose proof (hatlas_smooth c.1 d.1 (fprepend 0 t) (ht, ut')) as h. strip_truncations.
      destruct h as [W [F [[oW wt] [sF eF]]]].
      pose proof (ischart_boundary Uc phi psi Vc c) as hc.
      pose proof (ischart_boundary Uc phi psi Vc d) as hd.
      assert (oDm : IsOpenVec (cod c ⊓ preimage (theta c) (dom d)))
        by exact (chart_open_image _ (chart_open_dom (IsChart := hd))).
      assert (oV : IsOpenVec ((cod c ⊓ preimage (theta c) (dom d))
                              ⊓ (fun s => W (fprepend 0 s))))
        by exact (isopenvec_meet _ _ oDm (isopenvec_slice W oW)).
      apply tr. exists ((cod c ⊓ preimage (theta c) (dom d)) ⊓ (fun s => W (fprepend 0 s))).
      refine (oV, ((ht, ut), wt), (fun s hs => fst hs), _).
      intro q.
      refine (issmoothon_ext _ (fun s => F (fprepend 0 s) (fskip n fin_zero q)) _ _ _).
      + intros s [[hs us] ws].
        pose proof (transport (fun x => Uc d.1 x) (boundary_psi_on Uc phi psi Vc c s hs) us) as us'.
        change (F (fprepend 0 s) (fskip n fin_zero q)
                = phi d.1 (theta c s).1 (fskip n fin_zero q)).
        rewrite (boundary_psi_on Uc phi psi Vc c s hs).
        exact (ap (fun v => v (fskip n fin_zero q)) (eF _ ws (hs, us'))).
      + exact (issmoothmapon_compose _ oV W oW _ F (fun s hs => snd hs)
                 (issmoothmapon_fprepend _ oV) sF (fskip n fin_zero q)).
  Qed.

End BoundaryAtlas.

(** * 2. Hausdorff with a countable base *)

Section Countable.

  Context `{Funext} {X : Type} `{Open X} (A : X -> HProp).

  Global Instance ishausdorff_sub `{!IsHausdorff X} : @IsHausdorff {x : X & A x} (open_sub A).
  Proof.
    intros x y ne.
    assert (ne' : x.1 <> y.1) by (intro p; exact (ne (path_sigma_hprop _ _ p))).
    pose proof (hausdorff x.1 y.1 ne') as h. strip_truncations.
    destruct h as [U [V [[[[oU oV] ux] vy] d]]].
    apply tr. exists (fun p => U p.1), (fun p => V p.1).
    refine (_, _, ux, vy, fun z => d z.1).
    - exact (fun p up => tr (U; (oU, up, fun q hq => hq))).
    - exact (fun p up => tr (V; (oV, up, fun q hq => hq))).
  Qed.

  Global Instance issecondcountable_sub `{!IsSecondCountable X}
    : @IsSecondCountable {x : X & A x} (open_sub A).
  Proof.
    pose proof (second_countable (M := X)) as h. unfold IsSecondCountable in *. strip_truncations.
    destruct h as [B [oB hB]].
    apply tr. exists (fun k p => B k p.1). refine (_, _).
    - exact (fun k p bp => tr (B k; (oB k, bp, fun q hq => hq))).
    - intros U oU p up.
      pose proof (oU p up) as h1. strip_truncations. destruct h1 as [O [[oO op] sO]].
      pose proof (hB O oO p.1 op) as h2. strip_truncations. destruct h2 as [j [bj sj]].
      exact (tr (j; (bj, fun q bq => sO q (sj _ bq)))).
  Qed.

End Countable.

Section Boundary.

  Context `{Funext} {M : Type} `{Open M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n.+1).

  Global Instance ishausdorff_boundary `{!IsHausdorff M} : IsHausdorff (boundary_space Uc phi)
    := ishausdorff_sub (boundary_point Uc phi).

  Global Instance issecondcountable_boundary `{!IsSecondCountable M}
    : IsSecondCountable (boundary_space Uc phi)
    := issecondcountable_sub (boundary_point Uc phi).

End Boundary.

(** * 3. The half-space *)

Example boundary_cod_model `{Funext} (n : nat)
  (c : boundary_index (I := Unit) (fun _ (_ : half_model n) => Build_HProp Unit) (fun _ => pr1))
  (t : fvec (R := R) n)
  : boundary_cod (fun _ (_ : half_model n) => Build_HProp Unit) (fun _ => pr1) (fun _ => halfspace n) c t.
Proof.
  change (fprepend (0 : R) t fin_zero ≤ 0).
  rewrite (fprepend_zero (0 : R) t). exact (Rle_refl 0).
Qed.

End Classical.
