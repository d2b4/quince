(** [C¹ [a, b]] as a normed space, the carrier of the calculus of variations. Functions on
    [R] with the norm [max_{[a,b]} |y| + max_{[a,b]} |y'|] give only a seminorm, since two maps
    that agree on [[a, b]] have distance zero. So the carrier is the [C¹] maps [R → R] whose
    derivative is constant outside [[a, b]] ([C1ab]): such a map is affine outside [[a, b]], and
    it is determined by its values on [[a, b]]. A point of [C1ab a b] is a map with its
    derivative, and the proofs that it is one, is continuous, and is constant outside
    [[a, b]]; those proofs are propositions, so two points with the same map and derivative are
    equal ([path_c1ab]).

    Sums, opposites and scalar multiples are taken pointwise, with the derivatives of
    section 5, and make [C1ab a b] a real module ([isleftmodule_c1ab]). The norm
    [c1_norm] is the sum of Topology/IntervalSup's maxima of [|y|] and [|y'|]
    ([isnormed_c1ab]). It is definite: norm zero makes [y'] zero on [[a, b]], so everywhere,
    and then [y] is constant, zero at [a].

    Original; D. Liberzon, *Calculus of Variations and Optimal Control Theory*, the author's
    preliminary copy of the Princeton book, 1.3.1, pp. 14–15 (the [1]-norm (1.31) of [C¹ ([a,
    b], Rⁿ)], p. 15), read in the author's PDF (dated August 9, 2011) on 2026-11-07, here for [n
    = 1]. The carrier is the hint's suggestion.

    Contents:
    1. The carrier
    2. The module structure
    3. The norm

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Monoid CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Analysis Require Import FunctionLimits Continuity Derivatives MeanValue.
From Quince.Topology Require Import IntervalSup.
From Quince.Functional Require Import Normed NormedInstances.
Local Open Scope hierarchy_scope.

(** * 1. The carrier *)

(** [f] is [C¹] with derivative [df], and [df] is constant outside [[a, b]]. *)
Definition IsC1ab `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R) (f df : R -> R) : Type
  := prod (prod (forall x, derivable_pt_lim f x (df x)) (forall x, continuity_pt df x))
          (prod (forall x, x ≤ a -> df x = df a) (forall x, b ≤ x -> df x = df b)).

Definition C1ab `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b : R) : Type := {fd : (R -> R) * (R -> R) & IsC1ab a b (fst fd) (snd fd)}.

Definition c1_fun `{lem : ExcludedMiddle} `{ua : Univalence}
    {a b : R} (u : C1ab a b) : R -> R := fst u.1.
Definition c1_der `{lem : ExcludedMiddle} `{ua : Univalence}
    {a b : R} (u : C1ab a b) : R -> R := snd u.1.

Example isc1ab_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b : R) : IsC1ab a b (fun _ => 0) (fun _ => 0)
  := ((fun x => derivable_pt_lim_const 0 x, fun x => continuity_pt_const 0 x),
      (fun _ _ => idpath, fun _ _ => idpath)).

Section C1Interval.

  Context `{Funext} (a b : R).

  Global Instance ishprop_isc1ab `{lem : ExcludedMiddle} `{ua : Univalence}
      (f df : R -> R) : IsHProp (IsC1ab a b f df).
  Proof. unfold IsC1ab, derivable_pt_lim, continuity_pt. exact _. Qed.

  Global Instance ishset_c1ab `{lem : ExcludedMiddle} `{ua : Univalence} : IsHSet (C1ab a b).
  Proof. unfold C1ab. exact _. Qed.

  Lemma path_c1ab `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : C1ab a b) (e1 : forall x, c1_fun u x = c1_fun v x)
    (e2 : forall x, c1_der u x = c1_der v x)
    : u = v.
  Proof.
    apply path_sigma_hprop. destruct u as [[f df] hu], v as [[g dg] hv].
    exact (path_prod' (path_forall _ _ e1) (path_forall _ _ e2)).
  Qed.

  (** * 2. The module structure *)

  Definition c1_plus `{lem : ExcludedMiddle} `{ua : Univalence} (u v : C1ab a b) : C1ab a b.
  Proof.
    refine ((fun x => c1_fun u x + c1_fun v x, fun x => c1_der u x + c1_der v x); _).
    destruct u as [[f df] [[hf cf] [lf rf]]], v as [[g dg] [[hg cg] [lg rg]]].
    unfold c1_fun, c1_der; cbn in *.
    refine ((fun x => derivable_pt_lim_plus f g x _ _ (hf x) (hg x),
             fun x => continuity_pt_plus df dg x (cf x) (cg x)), (_, _)).
    - intros x xa. rewrite (lf x xa), (lg x xa). reflexivity.
    - intros x bx. rewrite (rf x bx), (rg x bx). reflexivity.
  Defined. (* computes: the Example c1_plus_at *)

  Definition c1_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      : C1ab a b := ((fun _ => 0, fun _ => 0); isc1ab_zero a b).

  Definition c1_neg `{lem : ExcludedMiddle} `{ua : Univalence} (u : C1ab a b) : C1ab a b.
  Proof.
    refine ((fun x => - c1_fun u x, fun x => - c1_der u x); _).
    destruct u as [[f df] [[hf cf] [lf rf]]]. unfold c1_fun, c1_der; cbn in *.
    refine ((fun x => derivable_pt_lim_opp f x _ (hf x),
             fun x => continuity_pt_opp df x (cf x)), (_, _)).
    - intros x xa. rewrite (lf x xa). reflexivity.
    - intros x bx. rewrite (rf x bx). reflexivity.
  Defined. (* computes: the Example c1_neg_at *)

  Definition c1_scalar `{lem : ExcludedMiddle} `{ua : Univalence} (c : R) (u : C1ab a b) : C1ab a b.
  Proof.
    refine ((fun x => c * c1_fun u x, fun x => c * c1_der u x); _).
    destruct u as [[f df] [[hf cf] [lf rf]]]. unfold c1_fun, c1_der; cbn in *.
    refine ((fun x => derivable_pt_lim_scal c f x _ (hf x),
             fun x => continuity_pt_scal c df x (cf x)), (_, _)).
    - intros x xa. rewrite (lf x xa). reflexivity.
    - intros x bx. rewrite (rf x bx). reflexivity.
  Defined. (* computes: the Example c1_scalar_der_at *)

  Example c1_plus_at `{lem : ExcludedMiddle} `{ua : Univalence} (u v : C1ab a b) (x : R)
    : c1_fun (c1_plus u v) x = c1_fun u x + c1_fun v x
    := idpath.

  Example c1_zero_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : c1_fun c1_zero x = 0 := idpath.

  Example c1_neg_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : C1ab a b) (x : R) : c1_fun (c1_neg u) x = - c1_fun u x := idpath.

  Example c1_scalar_der_at `{lem : ExcludedMiddle} `{ua : Univalence} (c : R) (u : C1ab a b) (x : R)
    : c1_der (c1_scalar c u) x = c * c1_der u x
    := idpath.

  Global Instance plus_c1ab `{lem : ExcludedMiddle} `{ua : Univalence} : Plus (C1ab a b) := c1_plus.
  Global Instance zero_c1ab `{lem : ExcludedMiddle} `{ua : Univalence} : Zero (C1ab a b) := c1_zero.
  Global Instance neg_c1ab `{lem : ExcludedMiddle} `{ua : Univalence} : Neg (C1ab a b) := c1_neg.
  Global Instance scalar_c1ab `{lem : ExcludedMiddle} `{ua : Univalence}
      : Scalar R (C1ab a b) := c1_scalar.

  Global Instance isleftmodule_c1ab `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsLeftModule R (C1ab a b).
  Proof.
    snrefine (Build_IsLeftModule _ _ _ _ _ _ _ _ _
      (Build_IsAbGroup _ _ _ _ (Build_IsGroup _ _ _ _
         (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _) _) _ _ _ _).
    1: exact _.
    all: intros; apply path_c1ab; intro; cbn; cring_paths.
  Qed.

  (** * 3. The norm *)

  Context (hab : a ≤ b).

  Definition c1_norm `{lem : ExcludedMiddle} `{ua : Univalence} (u : C1ab a b) : R
    := sup_abs (c1_fun u) a b hab
         (fun x _ _ => derivable_continuous_pt _ x _ (fst (fst u.2) x))
       + sup_abs (c1_der u) a b hab (fun x _ _ => snd (fst u.2) x).

  (** A map whose derivative is zero on [[a, b]] has derivative zero everywhere. *)
  Lemma c1_der_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : C1ab a b) (h0 : forall x, a ≤ x -> x ≤ b -> c1_der u x = 0) (x : R)
    : c1_der u x = 0.
  Proof.
    destruct u as [[f df] [[hf cf] [lf rf]]]. unfold c1_der in *. cbn in *.
    destruct (Rle_lt_dec x a) as [xa | ax].
    { rewrite (lf x xa). exact (h0 a (Rle_refl a) hab). }
    destruct (Rle_lt_dec x b) as [xb | bx].
    { exact (h0 x (Rlt_le_incl _ _ ax) xb). }
    rewrite (rf x (Rlt_le_incl _ _ bx)). exact (h0 b hab (Rle_refl b)).
  Qed.

  Global Instance isnormed_c1ab `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsNormed (C1ab a b) c1_norm.
  Proof.
    snrefine (Build_IsNormedModule _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact _.
    - intro u. unfold c1_norm.
      pose proof (sup_abs_nonneg (c1_fun u) a b hab
                    (fun x _ _ => derivable_continuous_pt _ x _ (fst (fst u.2) x))).
      pose proof (sup_abs_nonneg (c1_der u) a b hab (fun x _ _ => snd (fst u.2) x)).
      linarith.
    - intros u hu. unfold c1_norm in hu.
      pose proof (sup_abs_nonneg (c1_fun u) a b hab
                    (fun x _ _ => derivable_continuous_pt _ x _ (fst (fst u.2) x))) as n1.
      pose proof (sup_abs_nonneg (c1_der u) a b hab (fun x _ _ => snd (fst u.2) x)) as n2.
      assert (z1 : sup_abs (c1_fun u) a b hab
                     (fun x _ _ => derivable_continuous_pt _ x _ (fst (fst u.2) x)) = 0)
        by (apply Rle_antisym; linarith).
      assert (z2 : sup_abs (c1_der u) a b hab (fun x _ _ => snd (fst u.2) x) = 0)
        by (apply Rle_antisym; linarith).
      pose proof (c1_der_zero u (sup_abs_zero _ a b hab _ z2)) as d0.
      pose proof (sup_abs_zero _ a b hab _ z1 a (Rle_refl a) hab) as fa.
      assert (D : forall x, derivable_pt_lim (c1_fun u) x 0)
        by (intro x; rewrite <- (d0 x); exact (fst (fst u.2) x)).
      pose proof (deriv_zero_const (c1_fun u) D) as C.
      apply path_c1ab; intro x; cbn.
      + rewrite (C x), <- (C a). exact fa.
      + exact (d0 x).
    - intros c u. unfold c1_norm. cbn.
      rewrite (sup_abs_scal c (c1_fun u) a b hab
                 (fun x _ _ => derivable_continuous_pt _ x _ (fst (fst u.2) x))).
      rewrite (sup_abs_scal c (c1_der u) a b hab (fun x _ _ => snd (fst u.2) x)).
      cring_paths.
    - intros u v. unfold c1_norm.
      refine (Rle_trans _ _ _ (Rplus_le_compat _ _ _ _
                (sup_abs_plus (c1_fun u) (c1_fun v) a b hab
                   (fun x _ _ => derivable_continuous_pt _ x _ (fst (fst u.2) x))
                   (fun x _ _ => derivable_continuous_pt _ x _ (fst (fst v.2) x)) _)
                (sup_abs_plus (c1_der u) (c1_der v) a b hab
                   (fun x _ _ => snd (fst u.2) x) (fun x _ _ => snd (fst v.2) x) _)) _).
      linarith.
  Qed.

  Example c1_norm_zero `{lem : ExcludedMiddle} `{ua : Univalence} : c1_norm 0 = 0.
  Proof. exact (normed_norm_zero Rabs c1_norm). Qed.

End C1Interval.
