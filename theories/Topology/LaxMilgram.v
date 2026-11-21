(** The Lax-Milgram theorem. For a bilinear form [a] on a Hilbert
    space, bounded by [m] and coercive with constant [α > 0]
    ([BilinearForm]), every bounded linear functional [f] is [a u] for
    exactly one [u]: [lax_milgram] here, and [lax_milgram_unique] in
    [BilinearForm]. For existence, [Riesz] gives for each [u] the vector
    [A u] with [a u v = ip (A u) v]; [A] respects differences, with
    [‖A w‖ ≤ m ‖w‖]. With [z] representing [f], [M = m + α] and
    [ρ = α / M²], the map [T u = u - ρ (A u - z)] satisfies
    [‖T u - T v‖² ≤ (1 - α² / M²) ‖u - v‖²], so it is a contraction
    and the Banach fixed-point theorem of [Contraction] gives a fixed
    point, at which [A u = z], that is [a u v = f v] for all [v].

    The existence half inherits [Riesz]'s section hypotheses,
    [ExcludedMiddle] and countable choice for families of sets
    ([HasTrChoice 0 nat]).

    Original; the statement is the textbook one (Evans, Partial
    Differential Equations, section 6.2.1, theorem 1), and the proof by
    the contraction [T] follows the standard argument (Brezis,
    Functional Analysis, Sobolev Spaces and Partial Differential
    Equations, corollary 5.8). FormalML's CertRL/LM/lax_milgram
    covers it but is LGPL-3 and was not used.

    Contents:
    1. The operator of a bounded form
    2. The constants of the contraction
    3. The Lax-Milgram theorem

    Layer: Topology.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Operations Notations OrderedSquares Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Algebra Require Import Module ModuleHom Bilinear.
From Quince.Analysis Require Import Sqrt.
From Quince.Numbers Require Import Linarith.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Metric Contraction InnerNorm Hilbert Parallelogram
  LinearFunctional Riesz BilinearForm.

Local Open Scope hierarchy_scope.

(** * 1. The operator of a bounded form *)

Section Operator.

  Context `{HasTrChoice 0 nat} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    (a : V -> V -> R) `{!IsBilinear (R := R) a} (m : R).

  Definition form_op `{lem : ExcludedMiddle} `{ua : Univalence} `{IsHilbert0 : !IsHilbert V ip}
    (bm : IsBoundedForm ip a m) (u : V) : V
    := (riesz ip (a u) (isbounded_form_r ip a m bm u)).1.

  Lemma form_op_spec `{lem : ExcludedMiddle} `{ua : Univalence} `{IsHilbert0 : !IsHilbert V ip}
    (bm : IsBoundedForm ip a m) (u y : V) : a u y = ip (form_op bm u) y.
  Proof. exact ((riesz ip (a u) (isbounded_form_r ip a m bm u)).2 y). Qed.

  Lemma form_op_minus `{lem : ExcludedMiddle} `{ua : Univalence} `{IsHilbert0 : !IsHilbert V ip}
    (bm : IsBoundedForm ip a m) (u v : V)
    : form_op bm (u - v) = form_op bm u - form_op bm v.
  Proof.
    apply (inner_ext ip). intro y.
    rewrite <- (form_op_spec bm), (bilinear_minus_l a), !(form_op_spec bm).
    inner_expand ip. reflexivity.
  Qed.

  Lemma form_op_bound `{lem : ExcludedMiddle} `{ua : Univalence} `{IsHilbert0 : !IsHilbert V ip}
    (bm : IsBoundedForm ip a m) (w : V)
    : ip (form_op bm w) (form_op bm w) ≤ m * m * ip w w.
  Proof.
    pose (n := inner_norm ip (form_op bm w)). pose (s := inner_norm ip w).
    assert (hn : n ≤ m * s).
    { pose proof (Rle_trans _ _ _ (Rle_abs _) (snd bm w (form_op bm w))) as h.
      rewrite (form_op_spec bm), <- (inner_norm_square ip (form_op bm w)) in h. fold n s in h.
      destruct (inner_norm_nonneg ip (form_op bm w)) as [l | e].
      - apply le_of_sub_nonneg. refine (nonneg_of_mult_pos_l n _ l _).
        refine (Rle_rewrite_r (_ : m * s * n - n * n = _) (sub_nonneg_of_le _ _ _));
          [cring_paths |].
        refine (Rle_rewrite_r (_ : m * s * n = _) h). cring_paths.
      - exact (transport (fun t => t ≤ m * s) e
                 (Rmult_le_pos _ _ (fst bm) (inner_norm_nonneg ip w))). }
    rewrite <- (inner_norm_square ip (form_op bm w)), <- (inner_norm_square ip w). fold n s.
    refine (Rle_rewrite_r (_ : (m * s) * (m * s) = _)
              (square_le _ _ (inner_norm_nonneg ip _) hn)).
    unfold s. cring_paths.
  Qed.

End Operator.

(** * 2. The constants of the contraction *)

Lemma sqrt_lt_1 `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (h0 : 0 ≤ x) (h1 : x < 1) : sqrt x < 1.
Proof.
  destruct (Rle_lt_dec 1 (sqrt x)) as [l | l]; [| exact l].
  pose proof (square_le 1 (sqrt x) (Rlt_le_incl _ _ Rlt_0_1) l) as h.
  rewrite (sqrt_sqrt x h0) in h. assert (e : (1 : R) * 1 = 1) by cring_paths. rewrite e in h.
  apply Empty_rec. refine (Rlt_irrefl x _). linarith.
Qed.

(** With [ρ = α / M²] and [m ≤ M], the coefficient of [contraction_estimate] is at most
    [1 - α² / M²]. *)
Lemma lax_milgram_coef `{lem : ExcludedMiddle} `{ua : Univalence}
  (m al M : R) (hm : 0 ≤ m) (hal : 0 < al) (hM : 0 < M) (hmM : m ≤ M)
  : 1 - 2 * (al / (M * M)) * al + al / (M * M) * (al / (M * M)) * (m * m)
    ≤ 1 - al * al / (M * M).
Proof.
  set (rho := al / (M * M)).
  assert (hrho : 0 < rho) by exact (Rdiv_pos _ _ hal (Rmult_lt_0_compat _ _ hM hM)).
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hrho hrho))
                (square_le m M hm hmM)) as h.
  assert (e : 1 - 2 * rho * al + rho * rho * (M * M) = 1 - al * al / (M * M)).
  { unfold rho. cfield_paths. exact (Rlt_neq _ hM). }
  pose proof (Rle_of_eq _ _ e). linarith.
Qed.

Lemma lax_milgram_k2_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
  (al M : R) (hal : 0 < al) (hM : 0 < M) (haM : al ≤ M)
  : 0 ≤ 1 - al * al / (M * M).
Proof.
  apply le_of_sub_nonneg. refine (nonneg_of_mult_pos_l (M * M) _ (Rmult_lt_0_compat _ _ hM hM) _).
  pose proof (square_le al M (Rlt_le_incl _ _ hal) haM) as sq.
  refine (Rle_rewrite_r (_ : M * M - al * al = _) _).
  - cfield_paths. exact (Rlt_neq _ hM).
  - linarith.
Qed.

(** A step [ρ > 0] and a constant [k < 1] whose square bounds the coefficient: with
    [M = m + α], [ρ = α / M²] and [k = √(1 - α² / M²)]. *)
Lemma lax_milgram_constants `{lem : ExcludedMiddle} `{ua : Univalence}
  (m al : R) (hm : 0 ≤ m) (hal : 0 < al)
  : {rho : R & {k : R & prod (prod (prod (0 < rho) (0 ≤ k)) (k < 1))
                              (1 - 2 * rho * al + rho * rho * (m * m) ≤ k * k)}}.
Proof.
  set (M := m + al). assert (hM : 0 < M) by (unfold M; linarith).
  assert (hMM : 0 < M * M) by exact (Rmult_lt_0_compat _ _ hM hM).
  assert (hq : 0 < al * al / (M * M))
    by exact (Rdiv_pos _ _ (Rmult_lt_0_compat _ _ hal hal) hMM).
  pose proof (lax_milgram_k2_nonneg al M hal hM ltac:(unfold M; linarith)) as hk2.
  refine (al / (M * M); (sqrt (1 - al * al / (M * M)); (((_, sqrt_pos _), _), _))).
  - exact (Rdiv_pos _ _ hal hMM).
  - refine (sqrt_lt_1 _ hk2 _). linarith.
  - rewrite (sqrt_sqrt _ hk2). exact (lax_milgram_coef m al M hm hal hM ltac:(unfold M; linarith)).
Qed.

(** * 3. The Lax-Milgram theorem *)

Section LaxMilgram.

  Context `{HasTrChoice 0 nat} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    (a : V -> V -> R) `{!IsBilinear (R := R) a} (m : R).


  Lemma contraction_estimate `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsHilbert0 : !IsHilbert V ip}
    (bm : IsBoundedForm ip a m) (al : R) (ca : IsCoercive ip a al)
    (rho : R) (hr : 0 ≤ rho) (w : V)
    : ip (w - scalar rho (form_op ip a m bm w)) (w - scalar rho (form_op ip a m bm w))
      ≤ (1 - 2 * rho * al + rho * rho * (m * m)) * ip w w.
  Proof.
    pose proof (snd ca w) as c.
    pose proof (Rmult_le_compat_l _ _ _ hr c) as h1.
    pose proof (Rmult_le_compat_l _ _ _ hr (Rmult_le_compat_l _ _ _ hr (form_op_bound ip a m bm w)))
      as h2.
    assert (eL : ip (w - scalar rho (form_op ip a m bm w)) (w - scalar rho (form_op ip a m bm w))
                 = ip w w - 2 * (rho * a w w)
                   + rho * (rho * ip (form_op ip a m bm w) (form_op ip a m bm w))).
    { rewrite (inner_minus_self ip), (inner_scalar_r ip), (inner_scalar_l ip), (inner_scalar_r ip),
        (inner_sym ip w (form_op ip a m bm w)).
      rewrite <- (form_op_spec ip a m bm w w). cring_paths. }
    rewrite eL.
    refine (Rle_rewrite_r (_ : ip w w - 2 * (rho * (al * ip w w))
                               + rho * (rho * (m * m * ip w w)) = _) _); [cring_paths |].
    linarith.
  Qed.

  (** [T u = u - ρ (A u - z)] is a contraction with constant [k]. *)
  Lemma iteration_contraction `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsHilbert0 : !IsHilbert V ip}
    (bm : IsBoundedForm ip a m) (al : R) (ca : IsCoercive ip a al)
    (rho k : R) (hrho : 0 < rho) (hk : 0 ≤ k) (hk1 : k < 1)
    (hc : 1 - 2 * rho * al + rho * rho * (m * m) ≤ k * k) (z : V)
    : IsContraction (inner_dist ip) k (fun u => u - scalar rho (form_op ip a m bm u - z)).
  Proof.
    assert (eT : forall u v, (u - scalar rho (form_op ip a m bm u - z))
                             - (v - scalar rho (form_op ip a m bm v - z))
                             = (u - v) - scalar rho (form_op ip a m bm (u - v))).
    { intros u v. apply (inner_ext ip). intro y. rewrite (form_op_minus ip a m bm).
      inner_expand ip. inner_expand ip. inner_expand ip. cring_paths. }
    refine (Build_IsContraction _ _ _ _ hk hk1 (fun u v => _)).
    apply le_of_square_le; [exact (Rmult_le_pos _ _ hk (dist_nonneg _ u v)) |].
    unfold inner_dist. cbv beta. rewrite eT, !(inner_norm_square ip).
    refine (Rle_rewrite_r (_ : k * k * ip (u - v) (u - v) = _) _).
    { rewrite <- (inner_norm_square ip (u - v)). cring_paths. }
    refine (Rle_trans _ _ _ (contraction_estimate bm al ca rho (Rlt_le_incl _ _ hrho) (u - v)) _).
    exact (Rmult_le_compat_r _ _ _ (inner_self_nonneg ip _) hc).
  Qed.

  (** At a fixed point of [T], [A u = z]. *)
  Lemma iteration_fixed `{lem : ExcludedMiddle} `{ua : Univalence} `{IsHilbert0 : !IsHilbert V ip}
    (bm : IsBoundedForm ip a m)
    (rho : R) (hrho : 0 < rho) (z u : V)
    (fu : u - scalar rho (form_op ip a m bm u - z) = u) (v : V)
    : ip (form_op ip a m bm u) v = ip z v.
  Proof.
    pose proof (ap (fun x => ip x v) fu) as e. simpl in e.
    rewrite (inner_plus_l ip), (inner_neg_l ip), (inner_scalar_l ip), (inner_plus_l ip),
      (inner_neg_l ip) in e.
    assert (e3 : rho * (ip (form_op ip a m bm u) v + - ip z v) = 0).
    { pose proof (Rle_of_eq _ _ e). pose proof (Rle_of_eq _ _ e^).
      apply Rle_antisym; linarith. }
    assert (e4 : ip (form_op ip a m bm u) v
                 = ip z v + / rho * (rho * (ip (form_op ip a m bm u) v + - ip z v))).
    { cfield_paths. exact (Rlt_neq _ hrho). }
    rewrite e3 in e4. refine (e4 @ _). cring_paths.
  Qed.

  Theorem lax_milgram `{lem : ExcludedMiddle} `{ua : Univalence} `{IsHilbert0 : !IsHilbert V ip}
    (bm : IsBoundedForm ip a m) (al : R) (ca : IsCoercive ip a al)
    (f : V -> R) `{!IsModuleHom (R := R) f} (bf : IsBounded ip f)
    : {u : V & forall v : V, a u v = f v}.
  Proof.
    destruct (lax_milgram_constants m al (fst bm) (fst ca)) as [rho [k [[[hrho hk] hk1] hc]]].
    pose proof (iteration_contraction bm al ca rho k hrho hk hk1 hc (riesz ip f bf).1).
    destruct (banach_fixed_point (inner_dist ip) k _ (tr 0)) as [u fu].
    refine (u; fun v => _).
    rewrite (form_op_spec ip a m bm u v), ((riesz ip f bf).2 v).
    exact (iteration_fixed bm rho hrho _ u fu v).
  Qed.

End LaxMilgram.

