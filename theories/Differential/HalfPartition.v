(** A finite partition of unity on a compact subset of a manifold with boundary, as fine as asked.
    Each point of a compact [K] is given a chart and a closed half-ball inside it, with whatever
    side condition [Sel] the caller needs; finitely many plateaus are [1] on open sets covering [K].
    The sweep [g₁, (1 - g₁) g₂, (1 - g₁)(1 - g₂) g₃, …] ([half_sweep]) of them sums to [1] wherever
    one of them is [1] ([half_sweep_sum]), and each term is a bump in its chart, [0] off the image of
    its half-ball ([half_partition_on]). No countable base and no choice are used: only the compact
    set is covered.

    Original. Michor, *Topics in Differential Geometry* (2008), author's PDF, proof of 1.5 (p. 5),
    builds a sum of the same shape, [gₙ = h(fₙ) h(1/n - f₁) ⋯ h(1/n - fₙ₋₁)] on a locally finite
    family, and divides by [Σ gₙ]; the sweep needs no division, since its plateaus are [1] on sets
    covering [K]. Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), Theorem 9.9,
    step 2 (p. 120), takes a locally finite partition of unity subordinate to the atlas (p. 118), of
    which finitely many members meet the compact support of [α]; here a finite family on a compact
    set is built directly.

    Contents:
    1. The sweep of a list
    2. The partition

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets List CRingTactic.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Topology Require Import Space FilterLimit Compact.
From Quince.Differential Require Import Chart LabelSum SmoothPlateau HalfAtlas HalfHull
  HalfForm HalfBump.

Local Open Scope hierarchy_scope.

(** * 1. The sweep of a list *)

Section Sweep.

  Context {M L J : Type} (lab : J -> L) (g : J -> M -> R).

  (** [h] is what is left: each term takes [g] of it, and leaves [1 - g]. *)
  Fixpoint half_sweep (h : M -> R) (l : list J) : list (L * (M -> R))
    := match l with
       | nil => nil
       | cons j m => cons (lab j, fun z => h z * g j z)
                       (half_sweep (fun z => h z * (1 - g j z)) m)
       end.

  Example half_sweep_nil (h : M -> R) : half_sweep h nil = nil := idpath.

  Lemma half_sweep_zero `{ua : Univalence} (h : M -> R) (l : list J) (z : M) (hz : h z = 0)
    : list_sum (list_map (fun e => snd e z) (half_sweep h l)) = 0.
  Proof.
    induction l as [| j m IH] in h, hz |- *.
    - reflexivity.
    - change (h z * g j z + list_sum (list_map (fun e => snd e z)
                (half_sweep (fun z => h z * (1 - g j z)) m)) = 0).
      rewrite (IH (fun z => h z * (1 - g j z))).
      + rewrite hz. cring_paths.
      + cbn beta. rewrite hz. cring_paths.
  Qed.

  (** Where one [g] of the list is [1], the sum is all of [h]. *)
  Theorem half_sweep_sum `{ua : Univalence}
      (h : M -> R) (l : list J) (z : M) (j : J) (ij : InList j l)
    (h1 : g j z = 1)
    : list_sum (list_map (fun e => snd e z) (half_sweep h l)) = h z.
  Proof.
    induction l as [| k m IH] in h, ij |- *.
    - destruct ij.
    - change (h z * g k z + list_sum (list_map (fun e => snd e z)
                (half_sweep (fun z => h z * (1 - g k z)) m)) = h z).
      destruct ij as [p | ij].
      + destruct p. rewrite h1, (half_sweep_zero (fun z => h z * (1 - g k z)) m z).
        * cring_paths.
        * cbn beta. rewrite h1. cring_paths.
      + rewrite (IH (fun z => h z * (1 - g k z)) ij). cbn beta. cring_paths.
  Qed.

  (** Each term is a factor [h'] times one [g]. *)
  Lemma half_sweep_term (P : (M -> R) -> Type) (h : M -> R) (ph : P h)
    (st : forall (h' : M -> R) (j : J), P h' -> P (fun z => h' z * (1 - g j z)))
    (l : list J) (e : L * (M -> R)) (ie : InList e (half_sweep h l))
    : {j : J & {h' : M -> R & prod (prod (InList j l) (P h'))
         (prod (fst e = lab j) (snd e = fun z => h' z * g j z))}}.
  Proof.
    induction l as [| k m IH] in h, ph, ie |- *.
    - destruct ie.
    - destruct ie as [p | ie].
      + destruct p. exact (k; (h; ((inl idpath, ph), (idpath, idpath)))).
      + destruct (IH _ (st h k ph) ie) as [j [h' [[ij ph'] es]]].
        exact (j; (h'; ((inr ij, ph'), es))).
  Qed.

End Sweep.

(** * 2. The partition *)

Section Partition.

  Context `{PropResizing} {M : Type} `{IsTopology M} `{!IsHausdorff M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n.+1) (psi : I -> fvec (R := R) n.+1 -> M)
    (Vc : I -> fvec (R := R) n.+1 -> HProp).

  Local Notation vec := (fvec (R := R) n.+1).
  Local Notation Bump := (IsHalfBumpIn psi Vc).
  Local Notation image := (half_ball_image psi).

  (** A chart at a point, with a half-ball inside it and the caller's condition. *)
  Definition half_selection `{ua : Univalence} (Sel : I -> vec -> R -> Type) : Type
    := {i : I & {c : vec & {r : R
         & prod (prod (0 < r) (subset (half_ball c r) (Vc i))) (Sel i c r)}}}.

  Example half_selection_at `{ua : Univalence} (Sel : I -> vec -> R -> Type)
    : half_selection Sel
      = {i : I & {c : vec & {r : R
           & prod (prod (0 < r) (subset (half_ball c r) (Vc i))) (Sel i c r)}}}
    := idpath.

  Local Definition sel_a `{lem : ExcludedMiddle} `{ua : Univalence}
      {Sel} (d : half_selection Sel) : R := d.2.2.1 * d.2.2.1 / 2.

  Local Lemma sel_a_lt `{lem : ExcludedMiddle} `{ua : Univalence}
      {Sel} (d : half_selection Sel) : sel_a d < d.2.2.1 * d.2.2.1.
  Proof.
    pose proof (Rmult_lt_0_compat _ _ (fst (fst d.2.2.2)) (fst (fst d.2.2.2))) as p.
    exact (Rhalf_lt_self _ p).
  Qed.

  Local Definition sel_g `{lem : ExcludedMiddle} `{ua : Univalence}
      {Sel} (d : half_selection Sel) : M -> R
    := half_plateau Uc phi d.1 d.2.1 (sel_a d) d.2.2.1.

  (** Where the plateau of [d] is [1], as an open set of [M]. *)
  Local Definition sel_set `{lem : ExcludedMiddle} `{ua : Univalence}
      {Sel} (d : half_selection Sel) : M -> HProp
    := Uc d.1 ⊓ preimage (phi d.1) (near_set d.2.1 (sel_a d)).

  Theorem half_partition_on `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      (K : M -> HProp) (cK : IsCompact K) (Sel : I -> vec -> R -> Type)
    (hs : forall x, K x -> merely {i : I & {u : Uc i x & {r : R
             & prod (prod (0 < r) (subset (half_ball (phi i x) r) (Vc i))) (Sel i (phi i x) r)}}})
    : merely {t : list (I * (M -> R))
        & prod (forall e, InList e t -> prod (Bump (Uc (fst e)) (snd e))
                  (merely {c : vec & {r : R & prod (prod (0 < r) (subset (half_ball c r) (Vc (fst e))))
                     (prod (Sel (fst e) c r) (forall z, ~ image (fst e) c r z -> snd e z = 0))}}))
            (forall p, K p -> list_sum (list_map (fun e => snd e p) t) = 1)}.
  Proof.
    assert (oS : forall d : half_selection Sel, is_open (sel_set d)).
    { intro d. exact (hchart_open_preimage (IsHalfChart := hatlas_chart d.1) _ (near_open _ _)). }
    assert (cov : covers (sel_set (Sel := Sel)) K).
    { intros x kx. refine (Trunc_functor (-1) _ (hs x kx)). intros [i [u [r [[pr sB] hS]]]].
      refine ((i; (phi i x; (r; ((pr, sB), hS)))); (u, _)).
      change (dot (phi i x - phi i x) (phi i x - phi i x) < r * r / 2).
      assert (e : phi i x - phi i x = 0).
      { apply path_forall; intro k. change (phi i x k + - phi i x k = 0). cring_paths. }
      rewrite e, dot_zero_l. exact (Rdiv_pos _ _ (Rmult_lt_0_compat _ _ pr pr) Rlt_0_2). }
    pose proof (cK _ _ oS cov) as f. strip_truncations. destruct f as [l hl].
    pose (P := fun h : M -> R => prod (IsHalfSmoothFunction psi Vc h) (forall z, 0 ≤ h z)).
    assert (st : forall (h' : M -> R) (d : half_selection Sel), P h'
              -> P (fun z => h' z * (1 - sel_g d z))).
    { intros h' d [sh nh].
      refine (ishalfsmoothfunction_mult psi Vc _ _ sh
                (ishalfsmoothfunction_one_minus psi Vc _
                   (half_plateau_smooth Uc phi psi Vc _ _ _ _ (sel_a_lt d) (snd (fst d.2.2.2)))),
              fun z => Rmult_le_pos _ _ (nh z) _).
      pose proof (half_plateau_le_one Uc phi d.1 d.2.1 _ _ (sel_a_lt d) z) as q.
      unfold sel_g. linarith. }
    assert (p1 : P (fun _ => 1)).
    { exact (ishalfsmoothfunction_const psi Vc 1, fun _ => Rlt_le_incl _ _ Rlt_0_1). }
    refine (tr (half_sweep (fun d : half_selection Sel => d.1) sel_g (fun _ => 1) l; (_, _))).
    - intros e ie.
      destruct (half_sweep_term _ _ P _ p1 st l e ie) as [d [h' [[_ [sh nh]] [e1 e2]]]].
      assert (sB : subset (half_ball d.2.1 d.2.2.1) (Vc d.1)) by exact (snd (fst d.2.2.2)).
      rewrite e1, e2. split.
      + refine (ishalfsmoothfunction_mult psi Vc _ _ sh
                  (half_plateau_smooth Uc phi psi Vc _ _ _ _ (sel_a_lt d) sB),
                fun z => Rmult_le_pos _ _ (nh z) (half_plateau_nonneg Uc phi _ _ _ _ (sel_a_lt d) z),
                tr (image d.1 d.2.1 d.2.2.1;
                    (half_ball_image_closed Uc phi psi Vc _ _ _ sB,
                     half_ball_image_sub Uc phi psi Vc _ _ _ sB, fun z nz => _))).
        unfold sel_g. rewrite (half_plateau_zero Uc phi psi Vc _ _ _ _ z nz). cring_paths.
      + refine (tr (d.2.1; (d.2.2.1; ((fst (fst d.2.2.2), sB), (snd d.2.2.2, fun z nz => _))))).
        unfold sel_g. rewrite (half_plateau_zero Uc phi psi Vc _ _ _ _ z nz). cring_paths.
    - intros p kp. pose proof (hl p kp) as q. strip_truncations. destruct q as [d [id [u hd]]].
      refine (half_sweep_sum _ sel_g (fun _ => 1) l p d id _).
      exact (half_plateau_one Uc phi d.1 d.2.1 _ _ (sel_a_lt d) p u (Rlt_le_incl _ _ hd)).
  Qed.

  (** With no condition asked: every compact set has a partition, since each point of a half-open
      set has a closed half-ball inside. *)
  Theorem half_partition_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (K : M -> HProp) (cK : IsCompact K)
    : merely {t : list (I * (M -> R))
        & prod (forall e, InList e t -> Bump (Uc (fst e)) (snd e))
            (forall p, K p -> list_sum (list_map (fun e => snd e p) t) = 1)}.
  Proof.
    refine (Trunc_functor (-1) (fun c => (c.1; (fun e ie => fst (fst c.2 e ie), snd c.2)))
              (half_partition_on K cK (fun _ _ _ => Unit) _)).
    intros x _. pose proof (hatlas_cover x) as c. strip_truncations. destruct c as [i u].
    pose proof (half_ball_inside (Vc i) (hchart_open_cod (IsHalfChart := hatlas_chart i)) (phi i x)
                  (hchart_maps_to (IsHalfChart := hatlas_chart i) x u)) as b.
    strip_truncations. destruct b as [r [pr sB]].
    exact (tr (i; (u; (r; ((pr, sB), tt))))).
  Qed.

End Partition.
