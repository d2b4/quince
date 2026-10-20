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
    2. The Lax-Milgram theorem

    Layer: Topology.
    Dependencies: Metric, CompleteMetric, Contraction,
    InnerNorm, Hilbert, Parallelogram, NearestPoint, LinearFunctional,
    Riesz, BilinearForm; LinearAlgebra InnerProduct; Analysis Sqrt; Algebra Bilinear, Module, ModuleHom; Numbers Linarith; Reals
    Axioms, Ring, Order, Inequalities, Abs, AbsTriangle; Hierarchy
    Operations, Notations, Orders, Monoid, Ring, Field, OrderedRing,
    OrderedField, OrderedSquares; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Projective.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Projective.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle.
From Quince.Algebra Require Import Module ModuleHom Bilinear.
From Quince.Analysis Require Import Sqrt.
From Quince.Numbers Require Import Linarith.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Metric CompleteMetric Contraction InnerNorm
  Hilbert Parallelogram NearestPoint LinearFunctional Riesz BilinearForm.

Local Open Scope hierarchy_scope.

(** * 1. The operator of a bounded form *)

Section Operator.

  Context `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R) `{!IsHilbert V ip}
    (a : V -> V -> R) `{!IsBilinear (R := R) a} (m : R) (bm : IsBoundedForm ip a m).

  Definition form_op (u : V) : V := (riesz ip (a u) (isbounded_form_r ip a m bm u)).1.

  Lemma form_op_spec (u y : V) : a u y = ip (form_op u) y.
  Proof. exact ((riesz ip (a u) (isbounded_form_r ip a m bm u)).2 y). Qed.

  Lemma form_op_minus (u v : V) : form_op (u - v) = form_op u - form_op v.
  Proof.
    apply (inner_ext ip). intro y.
    rewrite <- form_op_spec, (bilinear_minus_l a), !form_op_spec.
    inner_expand ip. reflexivity.
  Qed.

  Lemma form_op_bound (w : V) : ip (form_op w) (form_op w) ≤ m * m * ip w w.
  Proof.
    pose (n := inner_norm ip (form_op w)). pose (s := inner_norm ip w).
    assert (hn : n ≤ m * s).
    { pose proof (Rle_trans _ _ _ (Rle_abs _) (snd bm w (form_op w))) as h.
      rewrite form_op_spec, <- (inner_norm_square ip (form_op w)) in h. fold n s in h.
      destruct (inner_norm_nonneg ip (form_op w)) as [l | e].
      - apply le_of_sub_nonneg. refine (nonneg_of_mult_pos_l n _ l _).
        refine (Rle_rewrite_r (_ : m * s * n - n * n = _) (sub_nonneg_of_le _ _ _));
          [ring_paths |].
        refine (Rle_rewrite_r (_ : m * s * n = _) h). ring_paths.
      - exact (transport (fun t => t ≤ m * s) e
                 (Rmult_le_pos _ _ (fst bm) (inner_norm_nonneg ip w))). }
    rewrite <- (inner_norm_square ip (form_op w)), <- (inner_norm_square ip w). fold n s.
    refine (Rle_rewrite_r (_ : (m * s) * (m * s) = _)
              (square_le _ _ (inner_norm_nonneg ip _) hn)).
    unfold s. ring_paths.
  Qed.

End Operator.

(** * 2. The Lax-Milgram theorem *)

Section LaxMilgram.

  Context `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R) `{!IsHilbert V ip}
    (a : V -> V -> R) `{!IsBilinear (R := R) a} (m : R) (bm : IsBoundedForm ip a m)
    (al : R) (ca : IsCoercive ip a al).

  Let A := form_op ip a m bm.

  Lemma contraction_estimate (rho : R) (hr : 0 ≤ rho) (w : V)
    : ip (w - scalar rho (A w)) (w - scalar rho (A w))
      ≤ (1 - 2 * rho * al + rho * rho * (m * m)) * ip w w.
  Proof.
    pose proof (snd ca w) as c.
    pose proof (Rmult_le_compat_l _ _ _ hr c) as h1.
    pose proof (Rmult_le_compat_l _ _ _ hr (Rmult_le_compat_l _ _ _ hr (form_op_bound ip a m bm w)))
      as h2.
    assert (eL : ip (w - scalar rho (A w)) (w - scalar rho (A w))
                 = ip w w - 2 * (rho * a w w) + rho * (rho * ip (A w) (A w))).
    { rewrite (inner_minus_self ip), (inner_scalar_r ip), (inner_scalar_l ip), (inner_scalar_r ip),
        (inner_sym ip w (A w)).
      unfold A. rewrite <- (form_op_spec ip a m bm w w). ring_paths. }
    rewrite eL.
    refine (Rle_rewrite_r (_ : ip w w - 2 * (rho * (al * ip w w))
                               + rho * (rho * (m * m * ip w w)) = _) _); [ring_paths |].
    unfold A in *. linarith.
  Qed.

  Theorem lax_milgram (f : V -> R) `{!IsModuleHom (R := R) f} (bf : IsBounded ip f)
    : {u : V & forall v : V, a u v = f v}.
  Proof.
    pose (z := (riesz ip f bf).1).
    pose proof (fst ca) as hal. pose proof (fst bm) as hm.
    pose (M := m + al).
    assert (hM : 0 < M) by (unfold M; linarith).
    pose (rho := al / (M * M)).
    assert (hMM : 0 < M * M) by exact (Rmult_lt_0_compat _ _ hM hM).
    assert (hrho : 0 < rho) by exact (Rdiv_pos _ _ hal hMM).
    pose (k2 := 1 - al * al / (M * M)).
    assert (hq : 0 < al * al / (M * M)) by exact (Rdiv_pos _ _ (Rmult_lt_0_compat _ _ hal hal) hMM).
    assert (hk2 : 0 ≤ k2).
    { apply le_of_sub_nonneg. refine (nonneg_of_mult_pos_l (M * M) _ hMM _).
      pose proof (square_le al M (Rlt_le_incl _ _ hal) ltac:(unfold M; linarith)) as sq.
      refine (Rle_rewrite_r (_ : M * M - al * al = _) _).
      - unfold k2. field_paths. exact (Rlt_Req_neq' _ hM).
      - linarith. }
    assert (hcoef : 1 - 2 * rho * al + rho * rho * (m * m) ≤ k2).
    { pose proof (square_le m M hm ltac:(unfold M; linarith)) as sq.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hrho hrho)) sq)
        as h.
      assert (e : 1 - 2 * rho * al + rho * rho * (M * M) = k2).
      { unfold k2, rho. field_paths. exact (Rlt_Req_neq' _ hM). }
      pose proof (Rle_of_eq _ _ e). linarith. }
    pose (k := sqrt k2).
    assert (kk : k * k = k2) by exact (sqrt_sqrt k2 hk2).
    assert (hk : 0 ≤ k) by exact (sqrt_pos k2).
    assert (hk1 : k < 1).
    { destruct (Rle_lt_dec 1 k) as [l | l]; [| exact l].
      pose proof (square_le 1 k (Rlt_le_incl _ _ Rlt_0_1) l) as h.
      rewrite kk in h. assert (e : (1 : R) * 1 = 1) by ring_paths. rewrite e in h.
      unfold k2 in h. elim (Rlt_irrefl 0 ltac:(linarith)). }
    pose (T := fun u => u - scalar rho (A u - z)).
    assert (eT : forall u v, T u - T v = (u - v) - scalar rho (A (u - v))).
    { intros u v. apply (inner_ext ip). intro y. unfold A. rewrite (form_op_minus ip a m bm).
      unfold T. inner_expand ip. inner_expand ip. unfold A in *. inner_expand ip. ring_paths. }
    assert (cT : IsContraction (inner_dist ip) k T).
    { refine (Build_IsContraction _ _ _ _ hk hk1 (fun u v => _)).
      apply le_of_square_le; [exact (Rmult_le_pos _ _ hk (dist_nonneg _ u v)) |].
      unfold inner_dist. rewrite eT, !(inner_norm_square ip).
      refine (Rle_rewrite_r (_ : k2 * ip (u - v) (u - v) = _) _).
      { rewrite <- (inner_norm_square ip (u - v)), <- kk. ring_paths. }
      refine (Rle_trans _ _ _ (contraction_estimate rho (Rlt_le_incl _ _ hrho) (u - v)) _).
      exact (Rmult_le_compat_r _ _ _ (inner_self_nonneg ip _) hcoef). }
    destruct (banach_fixed_point (inner_dist ip) k T (tr 0)) as [u fu].
    refine (u; fun v => _).
    rewrite (form_op_spec ip a m bm u v), ((riesz ip f bf).2 v). fold z.
    pose proof (ap (fun x => ip x v) fu) as e. simpl in e. unfold T in e.
    inner_expand ip. inner_expand ip.
    rewrite (inner_plus_l ip), (inner_neg_l ip), (inner_scalar_l ip), (inner_plus_l ip),
      (inner_neg_l ip) in e.
    assert (e3 : rho * (ip (A u) v + - ip z v) = 0).
    { pose proof (Rle_of_eq _ _ e). pose proof (Rle_of_eq _ _ e^).
      apply Rle_antisym; linarith. }
    assert (e4 : ip (A u) v = ip z v + / rho * (rho * (ip (A u) v + - ip z v))).
    { field_paths. exact (Rlt_Req_neq' _ hrho). }
    rewrite e3 in e4. unfold A in e4. refine (e4 @ _). unfold z. ring_paths.
  Qed.

End LaxMilgram.

