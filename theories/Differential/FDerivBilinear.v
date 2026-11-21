(** The Fréchet derivative of a bounded bilinear map, and the product rule.

    A bilinear [B] with [‖B u w‖ ≤ c ‖u‖ ‖w‖] has, at [p], the derivative
    [q ↦ B (fst p) (snd q) + B (fst q) (snd p)] for the max norm on the
    product ([fderiv_bilinear]): its remainder at [h] is [B (fst h) (snd h)],
    at most [c ‖h‖²]. A pair of differentiable maps is differentiable with
    the pair of derivatives ([fderiv_pair]), so the chain rule gives the
    product rule ([fderiv_mult_bilinear]), whose statement mentions no
    product space. Multiplication on [R] is the example: [y ↦ y * y] has the
    derivative [v ↦ x * v + v * x] ([fderiv_square]).

    The results take [ExcludedMiddle] but no choice.

    Original; C.-L. Wang, *Banach Calculus*, lecture notes, National Taiwan
    University (dated 2012-04-26), 2.1.2, p. 5, for the statement, there
    with Banach spaces and maps on an open set.

    Contents:
    1. Pairs
    2. Bounded bilinear maps are bounded in each argument
    3. The derivative of a bilinear map
    4. The product rule
    5. Example

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Operations Notations Monoid Group CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities MinMax Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module Bilinear ProductRing ProductModule.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear ProductNorm.
From Quince.Differential Require Import FDeriv FDerivChain.

Local Open Scope hierarchy_scope.

Lemma bilinear_remainder_step {G : Type} `{Plus G, Zero G, Neg G} `{!IsAbGroup (A := G) plus 0 neg}
  (a b c d : G) : (a + b + (c + d)) - a - (b + c) = d.
Proof.
  assert (e : a + b + (c + d) = a + ((b + c) + d)).
  { refine ((sg_assoc (op := plus) _ _ _)^ @ ap (plus a) (sg_assoc (op := plus) _ _ _)). }
  rewrite e, (abgroup_comm (op := plus) a ((b + c) + d)), (group_op_inv_cancel_r (op := plus)),
    (abgroup_comm (op := plus) (b + c) d).
  exact (group_op_inv_cancel_r (op := plus) _ _).
Qed.

Section Pairs.

  Context {D E F : Type} `{Plus D} `{Zero D} `{Neg D} `{Scalar R D} `{Plus E} `{Zero E} `{Neg E}
    `{Scalar R E} `{Plus F} `{Zero F} `{Neg F} `{Scalar R F} (nD : D -> R) (nE : E -> R)
    (nF : F -> R).

  (** * 1. Pairs *)

  Theorem fderiv_pair `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed D nD} (f : D -> E) (g : D -> F) (x : D) (L : D -> E) (M : D -> F)
    (hf : HasFDerivAt nD nE f x L) (hg : HasFDerivAt nD nF g x M)
    : HasFDerivAt nD (prod_norm nE nF) (fun y => (f y, g y)) x (fun v => (L v, M v)).
  Proof.
    destruct hf as [lf sf], hg as [lg sg].
    refine (isboundedlinear_pair Rabs nE nF nD L M, fun eps pe => _).
    refine (Trunc_rec _ (sf eps pe)). intros [d1 [pd1 h1]].
    refine (Trunc_functor (-1) _ (sg eps pe)). intros [d2 [pd2 h2]].
    refine (Rmin d1 d2; (Rmin_pos _ _ pd1 pd2, fun h hh => _)).
    apply Rmax_lub.
    - exact (h1 h (Rlt_le_trans _ _ _ hh (Rmin_l _ _))).
    - exact (h2 h (Rlt_le_trans _ _ _ hh (Rmin_r _ _))).
  Qed.

End Pairs.

Section Bilinear.

  Context {E F G : Type} `{Plus E} `{Zero E} `{Neg E} `{Scalar R E} `{Plus F} `{Zero F} `{Neg F}
    `{Scalar R F} `{Plus G} `{Zero G} `{Neg G} `{Scalar R G} (nE : E -> R) (nF : F -> R)
    (nG : G -> R) (B : E -> F -> G) `{!IsBilinear (R := R) B}
    (bB : merely {c : R & prod (0 ≤ c) (forall u w, nG (B u w) ≤ c * (nE u * nF w))}).

  (** * 2. Bounded bilinear maps are bounded in each argument *)

  Lemma isboundedlinear_bilinear_r `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} (u : E) : IsBoundedLinear (K := R) nF nG (B u).
  Proof.
    refine (Build_IsBoundedLinear _ _ _ _ _ _ _ _ _ _ _ _).
    refine (Trunc_functor (-1) _ bB). intros [c [pc hc]].
    refine (c * nE u; (Rmult_le_pos _ _ pc (normed_nonneg (abs := Rabs) u), fun w => _)).
    refine (Rle_rewrite_r _ (hc u w)). cring_paths.
  Qed.

  Lemma isboundedlinear_bilinear_l `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed1 : !IsNormed F nF} (w : F) : IsBoundedLinear (K := R) nE nG (fun u => B u w).
  Proof.
    refine (Build_IsBoundedLinear _ _ _ _ _ _ _ _ _ _ _ _).
    refine (Trunc_functor (-1) _ bB). intros [c [pc hc]].
    refine (c * nF w; (Rmult_le_pos _ _ pc (normed_nonneg (abs := Rabs) w), fun u => _)).
    refine (Rle_rewrite_r _ (hc u w)). cring_paths.
  Qed.

  (** * 3. The derivative of a bilinear map *)

  Lemma fremainder_bilinear `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed2 : !IsNormed G nG} (p h : E * F)
    : fremainder (fun q : E * F => B (fst q) (snd q)) p
        (fun q => B (fst p) (snd q) + B (fst q) (snd p)) h
      = B (fst h) (snd h).
  Proof.
    unfold fremainder.
    change (B (fst p + fst h) (snd p + snd h) - B (fst p) (snd p)
            - (B (fst p) (snd h) + B (fst h) (snd p)) = B (fst h) (snd h)).
    rewrite (bilinear_plus_l B), !(bilinear_plus_r B).
    exact (bilinear_remainder_step _ _ _ _).
  Qed.

  Lemma isboundedlinear_bilinear_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF} `{IsNormed2 : !IsNormed G nG}
      (p : E * F)
    : IsBoundedLinear (K := R) (prod_norm nE nF) nG
        (fun q => B (fst p) (snd q) + B (fst q) (snd p)).
  Proof.
    pose proof (isboundedlinear_bilinear_r (fst p)).
    pose proof (isboundedlinear_bilinear_l (snd p)).
    pose proof (isboundedlinear_compose (prod_norm nE nF) nF nG snd (B (fst p))).
    pose proof (isboundedlinear_compose (prod_norm nE nF) nE nG fst (fun u => B u (snd p))).
    exact (isboundedlinear_plus Rabs (prod_norm nE nF) nG _ _).
  Qed.

  Theorem fderiv_bilinear `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF} `{IsNormed2 : !IsNormed G nG}
      (p : E * F)
    : HasFDerivAt (prod_norm nE nF) nG (fun q => B (fst q) (snd q)) p
        (fun q => B (fst p) (snd q) + B (fst q) (snd p)).
  Proof.
    refine (isboundedlinear_bilinear_deriv p, fun eps pe => _).
    refine (Trunc_functor (-1) _ bB). intros [c [pc hc]].
    assert (pc1 : 0 < c + 1) by linarith.
    refine (eps / (c + 1); (Rdiv_pos _ _ pe pc1, fun h hh => _)).
    rewrite fremainder_bilinear.
    set (n := prod_norm nE nF h) in *.
    assert (n0 : 0 ≤ n) by exact (normed_nonneg (abs := Rabs) (nrm := prod_norm nE nF) h).
    assert (b1 : nE (fst h) ≤ n) by exact (Rmax_l _ _).
    assert (b2 : nF (snd h) ≤ n) by exact (Rmax_r _ _).
    pose proof (normed_nonneg (abs := Rabs) (nrm := nE) (fst h)) as p1.
    pose proof (normed_nonneg (abs := Rabs) (nrm := nF) (snd h)) as p2.
    assert (q1 : nE (fst h) * nF (snd h) ≤ n * n).
    { pose proof (Rmult_le_compat_l _ _ _ p1 b2) as r1.
      pose proof (Rmult_le_compat_l _ _ _ n0 b1) as r2.
      assert (e : n * nE (fst h) = nE (fst h) * n) by cring_paths.
      rewrite e in r2. exact (Rle_trans _ _ _ r1 r2). }
    pose proof (Rle_trans _ _ _ (hc (fst h) (snd h)) (Rmult_le_compat_l _ _ _ pc q1)) as q2.
    assert (q3 : (c + 1) * n ≤ eps).
    { pose proof (Rmult_lt_compat_l _ _ _ pc1 hh) as r.
      assert (r1 : (c + 1) * (eps / (c + 1)) = eps).
      { cfield_paths. repeat split; positivity. }
      rewrite r1 in r. exact (Rlt_le_incl _ _ r). }
    pose proof (Rmult_le_compat_l _ _ _ n0 q3) as q4.
    assert (e1 : n * ((c + 1) * n) = c * (n * n) + n * n) by cring_paths.
    assert (e2 : n * eps = eps * n) by cring_paths.
    rewrite e1, e2 in q4.
    pose proof (Rmult_le_pos _ _ n0 n0).
    linarith.
  Qed.

  (** * 4. The product rule *)

  Context {D : Type} `{Plus D} `{Zero D} `{Neg D} `{Scalar R D} (nD : D -> R).

  Theorem fderiv_mult_bilinear `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF} `{IsNormed2 : !IsNormed G nG}
      `{IsNormed3 : !IsNormed D nD} (f : D -> E) (g : D -> F) (x : D) (L : D -> E) (M : D -> F)
    (hf : HasFDerivAt nD nE f x L) (hg : HasFDerivAt nD nF g x M)
    : HasFDerivAt nD nG (fun y => B (f y) (g y)) x (fun v => B (f x) (M v) + B (L v) (g x)).
  Proof.
    exact (fderiv_compose nD (prod_norm nE nF) nG (fun y => (f y, g y))
             (fun q => B (fst q) (snd q)) x (fun v => (L v, M v))
             (fun q => B (f x) (snd q) + B (fst q) (g x))
             (fderiv_pair nD nE nF f g x L M hf hg) (fderiv_bilinear (f x, g x))).
  Qed.

End Bilinear.

(** * 5. Example *)

Example fderiv_square `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
  : HasFDerivAt Rabs Rabs (fun y : R => y * y) x (fun v => x * v + v * x).
Proof.
  refine (fderiv_mult_bilinear Rabs Rabs Rabs mult _ Rabs (fun y => y) (fun y => y) x
            (fun v => v) (fun v => v) (hasfderivat_id x) (hasfderivat_id x)).
  refine (tr (1; (Rlt_le_incl _ _ Rlt_0_1, fun u w => _))).
  rewrite Rmult_1_l, Rabs_mult. exact (Rle_refl _).
Qed.
