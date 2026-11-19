(** The integral [∫ₐᵇ f (g t) g' t dt] of [f] along a path, as a relation: it
    is linear in [f], adds over adjacent intervals, and exists on a piecewise
    C¹ path for [f] continuous at the path's points.

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course
    in Complex Analysis, edition 1.6 (August 2025), Definition 4.1.1 (p. 60)
    and Proposition 4.1.8 (a) and (c) (p. 63), read in the authors' PDF on the
    rendered pages. The book's piecewise integral is a sum over the pieces;
    here it is one integral, whose integrand may jump at the break points, and
    the sum is [path_integral_concat]. Reversing a path, Proposition 4.1.8 (b),
    is not here: section 5's integral has [a ≤ b], so it needs a change of
    variables.

    Contents:
    1. The integral along a path
    2. Existence

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Monoid Ring
  Field CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Sequences Continuity Integral IntegralAdditive Complex.
From Quince.Complex Require Import CLimit CIntegral CPath.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The integral along a path *)

(** The one integral [∫ₐᵇ f (g t) g' t dt], which need not exist. *)
Definition has_path_integral `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : C -> C) (g g' : R -> C) (a b : R) (I : C) : Type
  := C_has_integral (fun t => f (g t) * g' t) a b I.

Example has_path_integral_one `{lem : ExcludedMiddle} `{ua : Univalence}
  : has_path_integral (fun _ => 1) C_of_R (fun _ => 1) 0 1 1.
Proof.
  pose proof (C_has_integral_const 1 0 1 (Rlt_le_incl _ _ Rlt_0_1)) as H.
  assert (e : 1 * C_of_R (1 - 0) = 1) by (apply path_C; cbn; cring_paths).
  rewrite e in H.
  refine (C_has_integral_ext _ _ 0 1 1 (fun t => _) H). cring_paths.
Qed.

Lemma path_integral_linear `{lem : ExcludedMiddle} `{ua : Univalence}
  (f k : C -> C) (c : C) (g g' : R -> C) (a b : R) (I J : C)
  (hf : has_path_integral f g g' a b I) (hk : has_path_integral k g g' a b J)
  : has_path_integral (fun z => f z + c * k z) g g' a b (I + c * J).
Proof.
  refine (C_has_integral_ext _ _ a b _ (fun t => _) (C_has_integral_linear _ _ c a b _ _ hf hk)).
  cring_paths.
Qed.

Lemma path_integral_concat `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : C -> C) (g g' : R -> C) (a c b : R) (I J : C)
  (h1 : has_path_integral f g g' a c I) (h2 : has_path_integral f g g' c b J)
  : has_path_integral f g g' a b (I + J).
Proof. exact (C_has_integral_Chasles _ a c b I J h1 h2). Qed.

(** * 2. Existence *)

Section Exists.

  (** On a C¹ path the integrand is continuous, since [f] is at each point of
      the path. *)
  Lemma path_integrand_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (g g' : R -> C) (a b : R) (hg : IsC1On g g' a b)
    (hf : forall t, a ≤ t -> t ≤ b -> C_continuous_at f (g t))
    : C_continuous_on (fun t => f (g t) * g' t) a b.
  Proof.
    destruct hg as [d [cr ci]].
    split; intros t t1 t2;
      pose proof (near_comp f g t (g t) (hf t t1 t2) (path_continuous_near g t _ (d t t1 t2))) as N;
      pose proof (limit_Re _ t _ N) as fr; pose proof (limit_Im _ t _ N) as fi.
    - exact (continuity_pt_minus _ _ t (continuity_pt_mult _ _ t fr (cr t t1 t2))
               (continuity_pt_mult _ _ t fi (ci t t1 t2))).
    - exact (continuity_pt_plus _ _ t (continuity_pt_mult _ _ t fr (ci t t1 t2))
               (continuity_pt_mult _ _ t fi (cr t t1 t2))).
  Qed.

  Lemma path_comp_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (g g' : R -> C) (a b : R) (hg : IsC1On g g' a b)
    (hf : forall t, a ≤ t -> t ≤ b -> C_continuous_at f (g t))
    : C_continuous_on (fun t => f (g t)) a b.
  Proof.
    destruct hg as [d _].
    split; intros t t1 t2;
      pose proof (near_comp f g t (g t) (hf t t1 t2) (path_continuous_near g t _ (d t t1 t2))) as N.
    - exact (limit_Re _ t _ N).
    - exact (limit_Im _ t _ N).
  Qed.

  (** A piece's integrand is its C¹ extension's off the ends. Integrability
      is a [forall] of truncations, so it leaves the truncated extension. *)
  Lemma piece_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (g g' : R -> C) (a b : R) (hg : IsC1Piece g g' a b)
    (hf : forall t, a ≤ t -> t ≤ b -> C_continuous_at f (g t))
    : C_integrable (fun t => f (g t) * g' t) a b.
  Proof.
    destruct hg as [hab Ext].
    assert (ext : forall h h', IsC1On h h' a b
                  -> (forall t, a ≤ t -> t ≤ b -> g t = h t)
                  -> (forall t, a < t -> t < b -> g' t = h' t)
                  -> C_integrable (fun t => f (g t) * g' t) a b).
    { intros h h' c1 e e'.
      assert (hf' : forall t, a ≤ t -> t ≤ b -> C_continuous_at f (h t)).
      { intros t t1 t2. rewrite <- (e t t1 t2). exact (hf t t1 t2). }
      destruct (C_continuous_integral _ a b hab (path_integrand_continuous f h h' a b c1 hf'))
        as [I HI].
      refine (C_has_integral_agree_open _ _ a b I hab (fun t t1 t2 => _) HI).1.
      rewrite (e t (Rlt_le_incl _ _ t1) (Rlt_le_incl _ _ t2)), (e' t t1 t2). reflexivity. }
    split; intros eps heps; refine (Trunc_rec _ Ext); intros [h [h' [[c1 e] e']]].
    - exact (fst (ext h h' c1 e e') eps heps).
    - exact (snd (ext h h' c1 e e') eps heps).
  Qed.

  Lemma path_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (g g' : R -> C) (ts : list R)
    : forall a b, IsPiecewiseC1 g g' a ts b
      -> (forall t, a ≤ t -> t ≤ b -> C_continuous_at f (g t))
      -> C_integrable (fun t => f (g t) * g' t) a b.
  Proof.
    induction ts as [|c ts IH]; intros a b hg hf.
    - exact (piece_integrable f g g' a b hg hf).
    - destruct hg as [h1 h2].
      pose proof (fst h1) as ac. pose proof (IsPiecewiseC1_le g g' ts c b h2) as cb.
      pose proof (piece_integrable f g g' a c h1
                    (fun t t1 t2 => hf t t1 (Rle_trans _ _ _ t2 cb))) as P.
      pose proof (IH c b h2 (fun t t1 t2 => hf t (Rle_trans _ _ _ ac t1) t2)) as Q.
      exact (Riemann_integrable_concat _ a c b (fst P) (fst Q),
             Riemann_integrable_concat _ a c b (snd P) (snd Q)).
  Qed.

  Lemma path_integral_exists `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (g g' : R -> C) (a b : R) (ts : list R)
    (hg : IsPiecewiseC1 g g' a ts b) (hf : forall t, a ≤ t -> t ≤ b -> C_continuous_at f (g t))
    : {I : C & has_path_integral f g g' a b I}.
  Proof.
    pose proof (path_integrable f g g' ts a b hg hf) as pr.
    exact (C_RiemannInt _ a b pr; (pr; idpath)).
  Qed.
End Exists.
