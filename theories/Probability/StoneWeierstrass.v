(** The Stone-Weierstrass theorem: on a compact metric space [X], a
    function algebra [A] of continuous real functions that separates
    points is uniformly dense in the continuous functions. Every
    continuous [f : X -> R] lies in the uniform closure of [A]
    ([stone_weierstrass]).

    The proof is Rudin's. The uniform closure of [A] is closed under
    maxima and minima ([Probability/ClosureLattice], through the
    Weierstrass approximation theorem). For a point [x], the members of
    [A] that agree with [f] at [x] each exceed [f - e] near a point
    where they agree with [f] too, and by two-point interpolation every
    point is such a point; finitely many of them cover [X], and their
    maximum [g_x] is continuous, in the closure, at most [f x] at [x],
    and above [f - e] everywhere ([lower_envelope]). Each [g_x] is
    below [f + e] near [x]; finitely many of these neighbourhoods cover
    [X], and the minimum of the corresponding [g_x] is within [e] of
    [f] everywhere.

    The functions on [X] need not be bounded in advance; the closure is
    defined pointwise ([Topology/FunctionAlgebra]). The excluded middle
    decides whether two points are equal in the two-point
    interpolation; the Weierstrass approximation theorem takes it too.

    Original, following Rudin, Principles of Mathematical Analysis,
    7.32, and Bourbaki, General Topology, X.4.2, for the statement. The
    file sits in Probability with ClosureLattice, which uses the
    Weierstrass approximation theorem proved there.

    Contents:
    1. Finite maxima and minima of functions
    2. The lower envelope at a point
    3. The Stone-Weierstrass theorem
    4. Examples

    Layer: Probability.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType
  ExcludedMiddle.
From Quince.Hierarchy Require Import List ListTheory Operations Notations
  Orders HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space Metric RealMetric Compact RealContinuous RealSpace
  FunctionAlgebra.
From Quince.Probability Require Import ClosureLattice.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Finite maxima and minima of functions *)

Section ListExtrema.

  Context {X I : Type} (h : I -> X -> R) (b : X -> R).

  Fixpoint list_fmax `{lem : ExcludedMiddle} `{ua : Univalence} (l : list I) : X -> R
    := match l with
       | nil => b
       | i :: l => fun t => Rmax (h i t) (list_fmax l t)
       end.

  Fixpoint list_fmin `{lem : ExcludedMiddle} `{ua : Univalence} (l : list I) : X -> R
    := match l with
       | nil => b
       | i :: l => fun t => Rmin (h i t) (list_fmin l t)
       end.

  Lemma list_fmax_closed `{lem : ExcludedMiddle} `{ua : Univalence} (P : (X -> R) -> Type)
    (pm : forall f g, P f -> P g -> P (fun t => Rmax (f t) (g t))) (pb : P b)
    (ph : forall i, P (h i)) (l : list I) : P (list_fmax l).
  Proof. induction l as [| i l IH]; [exact pb | exact (pm _ _ (ph i) IH)]. Qed.

  Lemma list_fmin_closed `{lem : ExcludedMiddle} `{ua : Univalence} (P : (X -> R) -> Type)
    (pm : forall f g, P f -> P g -> P (fun t => Rmin (f t) (g t))) (pb : P b)
    (ph : forall i, P (h i)) (l : list I) : P (list_fmin l).
  Proof. induction l as [| i l IH]; [exact pb | exact (pm _ _ (ph i) IH)]. Qed.

  Lemma list_fmax_ge `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : I) (l : list I) (k : InList i l) (t : X) : h i t ≤ list_fmax l t.
  Proof.
    induction l as [| j l IH]; [destruct k | destruct k as [e | k]].
    - destruct e. exact (Rmax_l _ _).
    - exact (Rle_trans _ _ _ (IH k) (Rmax_r _ _)).
  Qed.

  Lemma list_fmin_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : I) (l : list I) (k : InList i l) (t : X) : list_fmin l t ≤ h i t.
  Proof.
    induction l as [| j l IH]; [destruct k | destruct k as [e | k]].
    - destruct e. exact (Rmin_l _ _).
    - exact (Rle_trans _ _ _ (Rmin_r _ _) (IH k)).
  Qed.

  Lemma list_fmax_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : X) (c : R) (pb : b t ≤ c) (ph : forall i, h i t ≤ c) (l : list I)
    : list_fmax l t ≤ c.
  Proof. induction l as [| i l IH]; [exact pb | exact (Rmax_lub _ _ _ (ph i) IH)]. Qed.

  Lemma list_fmin_gt `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : X) (c : R) (pb : c < b t) (ph : forall i, c < h i t) (l : list I)
    : c < list_fmin l t.
  Proof. induction l as [| i l IH]; [exact pb | exact (Rmin_glb_lt _ _ _ (ph i) IH)]. Qed.

End ListExtrema.

Section StoneWeierstrass.

  Context {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X' : Open X := open_metric d.
  #[local] Existing Instance open_R.

  (** * 2. The lower envelope at a point

      The members of [A] agreeing with [f] at [x], each with the open
      set where it exceeds [f - e], cover [X]; the maximum over a finite
      subcover, with the constant [f x] as the base, is the envelope. *)

  Lemma lower_envelope `{lem : ExcludedMiddle} `{ua : Univalence}
      (cK : IsCompact (⊤ : X -> HProp)) (A : (X -> R) -> HProp)
      `{IsFunctionAlgebra0 : !IsFunctionAlgebra A} (hA : forall g, A g -> IsContinuous g)
      (sep : separates_points A) (f : X -> R) (cf : IsContinuous f) (e : R) (p : 0 < e) (x : X)
    : merely {g : X -> R & (uniform_closure A g * IsContinuous g * (g x ≤ f x)
                            * forall t, f t - e < g t)%type}.
  Proof.
    pose (I := {h : X -> R & (A h * (h x = f x))%type}).
    pose (U := fun (i : I) t => Build_HProp (f t - e < i.1 t)).
    assert (oU : forall i, is_open (U i)).
    { intros i. exact (open_lt d (fun t => f t - e) i.1
                         (continuous_space_minus (H0 := istopology_metric d) f _ cf
                            (continuous_const (IsTopology0 := istopology_metric d) e))
                         (hA _ (fst i.2))). }
    assert (cov : covers U ⊤).
    { intros t _. pose proof (falg_interpolate A sep f x t) as k. strip_truncations.
      destruct k as [h [[hh hx] ht]]. refine (tr ((h; (hh, hx)); _)). cbn.
      rewrite ht. linarith. }
    pose proof (cK I U oU cov) as c. strip_truncations. destruct c as [l c].
    refine (tr (list_fmax (fun i : I => i.1) (fun _ => f x) l; (_, _, _, _))).
    - apply (list_fmax_closed _ _ (uniform_closure A) (uniform_closure_max d cK A hA)).
      + exact (uniform_closure_member A _ (falg_const _)).
      + intros i. exact (uniform_closure_member A _ (fst i.2)).
    - apply (list_fmax_closed _ _ IsContinuous (continuous_real_max d)).
      + exact (continuous_const (IsTopology0 := istopology_metric d) _).
      + intros i. exact (hA _ (fst i.2)).
    - apply list_fmax_le; [exact (Rle_refl _) |]. intros i. rewrite (snd i.2).
      exact (Rle_refl _).
    - intros t. pose proof (c t tt) as k. strip_truncations. destruct k as [i [k u]].
      exact (Rlt_le_trans _ _ _ u (list_fmax_ge _ _ i l k t)).
  Qed.

  (** * 3. The Stone-Weierstrass theorem

      The envelopes, each with the open set where it is below [f + e],
      cover [X]; the minimum over a finite subcover, with a constant
      above [f + e] as the base, is within [e] of [f]. *)

  Theorem stone_weierstrass `{lem : ExcludedMiddle} `{ua : Univalence}
      (cK : IsCompact (⊤ : X -> HProp)) (A : (X -> R) -> HProp)
      `{IsFunctionAlgebra0 : !IsFunctionAlgebra A} (hA : forall g, A g -> IsContinuous g)
      (sep : separates_points A) (f : X -> R) (cf : IsContinuous f) : uniform_closure A f.
  Proof.
    refine (uniform_closure_closed A f _). intros e p.
    pose proof (continuous_bounded d f cf cK) as b. strip_truncations. destruct b as [M b].
    pose (J := {g : X -> R & (uniform_closure A g * IsContinuous g
                              * forall t, f t - e < g t)%type}).
    pose (V := fun (j : J) t => Build_HProp (j.1 t < f t + e)).
    assert (oV : forall j, is_open (V j)).
    { intros j. exact (open_lt d j.1 (fun t => f t + e) (snd (fst j.2))
                         (continuous_space_plus (H0 := istopology_metric d) f _ cf
                            (continuous_const (IsTopology0 := istopology_metric d) e))). }
    assert (cov : covers V ⊤).
    { intros x _. pose proof (lower_envelope cK A hA sep f cf e p x) as k. strip_truncations.
      destruct k as [g [[[hg cg] gx] gl]]. refine (tr ((g; (hg, cg, gl)); _)). cbn.
      linarith. }
    pose proof (cK J V oV cov) as c. strip_truncations. destruct c as [l c].
    refine (tr (list_fmin (fun j : J => j.1) (fun _ => M + e) l; (_, fun t => _))).
    - apply (list_fmin_closed _ _ (uniform_closure A) (uniform_closure_min d cK A hA)).
      + exact (uniform_closure_member A _ (falg_const _)).
      + intros j. exact (fst (fst j.2)).
    - pose proof (c t tt) as k. strip_truncations. destruct k as [j [k v]].
      pose proof (list_fmin_le (fun j : J => j.1) (fun _ => M + e) j l k t) as h1.
      cbn in v. cbn beta in h1.
      assert (h2 : f t - e < list_fmin (fun j : J => j.1) (fun _ => M + e) l t).
      { apply list_fmin_gt; [| intros i; exact (snd i.2 t)].
        pose proof (b t). pose proof (Rle_abs (f t)). cbn. linarith. }
      apply Rabs_def1; linarith.
  Qed.

End StoneWeierstrass.

(** * 4. Examples *)

Example list_fmax_cons `{lem : ExcludedMiddle} `{ua : Univalence}
    {X I : Type} (h : I -> X -> R) (b : X -> R) (i : I) (t : X)
  : list_fmax h b [i] t = Rmax (h i t) (b t) := idpath.

Example list_fmin_cons `{lem : ExcludedMiddle} `{ua : Univalence}
    {X I : Type} (h : I -> X -> R) (b : X -> R) (i : I) (t : X)
  : list_fmin h b [i] t = Rmin (h i t) (b t) := idpath.
