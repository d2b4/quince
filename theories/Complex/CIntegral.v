(** The integral of a map [g : R -> C] over [[a, b]], taken by parts, as a
    relation that carries no integrability proofs in its statements: it is
    unique, linear, adds over adjacent intervals and exists for a continuous
    map. Its modulus is at most the integral of a bound of [|g|], and at most
    [M (b - a)] when [M] bounds [|g|].

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course
    in Complex Analysis, edition 1.6 (August 2025), section 4.1, equation
    (4.1) (p. 60) and Proposition 4.1.8 (a) and (d) (p. 63), read in the
    authors' PDF on the rendered pages. The book takes [g] continuous, and
    states (a) and (d) along a path; here they are on an interval, and
    CPathIntegral states (a) along a path, CPathPrimitive (d). The proof of
    the bound is this file's: [u = conj I / |I|] turns [|I|] into the real
    integral of [Re (u g)], and [Re (u g) ≤ |g|] pointwise.

    Contents:
    1. The integral
    2. Uniqueness and linearity
    3. Adjacent intervals
    4. Continuous maps
    5. The bound

    Layer: Complex/ (above Analysis/).

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field
  CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences FunctionLimits Continuity ExtremeValue Integral
  IntegralLinear IntegralAdditive IntegralPiecewise IntegralContinuous Complex ComplexModulus.
From Quince.Complex Require Import CLimit.
Local Open Scope hierarchy_scope.

(** * 1. The integral *)

Definition C_integrable (g : R -> C) (a b : R) : Type
  := Riemann_integrable (fun t => Re (g t)) a b * Riemann_integrable (fun t => Im (g t)) a b.

(** The value of the integral, from a proof that it exists. *)
Definition C_RiemannInt `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : R -> C) (a b : R) (pr : C_integrable g a b) : C
  := Build_C (RiemannInt _ a b (fst pr)) (RiemannInt _ a b (snd pr)).

Definition C_has_integral `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : R -> C) (a b : R) (I : C) : Type
  := {pr : C_integrable g a b & C_RiemannInt g a b pr = I}.

Definition C_continuous_on `{lem : ExcludedMiddle} `{ua : Univalence} (g : R -> C) (a b : R) : Type
  := continuous_on (fun t => Re (g t)) a b * continuous_on (fun t => Im (g t)) a b.

(** Each part squeezed gives the integral, and the integral gives each part
    squeezed. The rules below work on the squeezed form, which carries no
    choice of integrability proof. *)
Lemma C_has_integral_of_squeezed `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : R -> C) (a b : R) (I : C)
  (hr : squeezed (fun t => Re (g t)) a b (Re I)) (hi : squeezed (fun t => Im (g t)) a b (Im I))
  : C_has_integral g a b I.
Proof.
  unshelve eexists.
  - exact (squeeze_integrable _ a b _ hr, squeeze_integrable _ a b _ hi).
  - apply path_C; apply RiemannInt_squeeze; assumption.
Qed.

Lemma C_has_integral_squeezed `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : R -> C) (a b : R) (I : C) (h : C_has_integral g a b I)
  : squeezed (fun t => Re (g t)) a b (Re I) * squeezed (fun t => Im (g t)) a b (Im I).
Proof.
  destruct h as [[p q] E]. destruct E. exact (integrable_squeezed _ a b p, integrable_squeezed _ a b q).
Qed.

(** The integral of a constant, by parts. *)
Lemma C_has_integral_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : C) (a b : R) (hab : a ≤ b)
  : C_has_integral (fun _ => c) a b (c * C_of_R (b - a)).
Proof.
  unshelve eexists.
  - exact (Riemann_integrable_const _ a b hab, Riemann_integrable_const _ a b hab).
  - apply path_C; cbn; rewrite RiemannInt_const; cring_paths.
Qed.

Example C_has_integral_Ci `{lem : ExcludedMiddle} `{ua : Univalence}
  : C_has_integral (fun _ => Ci) 0 1 (Ci * C_of_R (1 - 0)).
Proof. exact (C_has_integral_const Ci 0 1 (Rlt_le_incl _ _ Rlt_0_1)). Qed.

(** * 2. Uniqueness and linearity *)

Lemma C_has_integral_unique `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : R -> C) (a b : R) (I J : C)
  (hI : C_has_integral g a b I) (hJ : C_has_integral g a b J) : I = J.
Proof.
  destruct hI as [p ep], hJ as [q eq]. rewrite <- ep, <- eq.
  apply path_C; apply RiemannInt_P_indep.
Qed.

(** Pointwise equal maps have the same integral. *)
Lemma C_has_integral_ext `{lem : ExcludedMiddle} `{ua : Univalence}
  (g h : R -> C) (a b : R) (I : C) (e : forall t, g t = h t)
  (hg : C_has_integral g a b I) : C_has_integral h a b I.
Proof.
  destruct (C_has_integral_squeezed _ a b I hg) as [r i].
  apply C_has_integral_of_squeezed.
  - exact (squeezed_ext _ _ a b _ (fun t => ap Re (e t)) r).
  - exact (squeezed_ext _ _ a b _ (fun t => ap Im (e t)) i).
Qed.

(** Maps that agree off the ends have the same integral. *)
Lemma C_has_integral_agree_open `{lem : ExcludedMiddle} `{ua : Univalence}
  (g h : R -> C) (a b : R) (I : C) (hab : a ≤ b)
  (e : forall t, a < t -> t < b -> g t = h t)
  (hh : C_has_integral h a b I) : C_has_integral g a b I.
Proof.
  destruct hh as [[p q] E].
  assert (er : forall t, a < t -> t < b -> Re (g t) = Re (h t))
    by (intros t t1 t2; exact (ap Re (e t t1 t2))).
  assert (ei : forall t, a < t -> t < b -> Im (g t) = Im (h t))
    by (intros t t1 t2; exact (ap Im (e t t1 t2))).
  unshelve eexists.
  - exact (Riemann_integrable_agree_open _ _ a b hab er p,
           Riemann_integrable_agree_open _ _ a b hab ei q).
  - rewrite <- E. apply path_C; apply RiemannInt_agree_open; assumption.
Qed.

Lemma C_has_integral_plus `{lem : ExcludedMiddle} `{ua : Univalence}
  (g h : R -> C) (a b : R) (I J : C)
  (hg : C_has_integral g a b I) (hh : C_has_integral h a b J)
  : C_has_integral (fun t => g t + h t) a b (I + J).
Proof.
  destruct (C_has_integral_squeezed _ a b I hg) as [r1 i1].
  destruct (C_has_integral_squeezed _ a b J hh) as [r2 i2].
  apply C_has_integral_of_squeezed.
  - exact (squeezed_plus _ _ a b _ _ r1 r2).
  - exact (squeezed_plus _ _ a b _ _ i1 i2).
Qed.

(** Multiplication by a constant mixes the two parts. *)
Lemma C_has_integral_scal `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : C) (g : R -> C) (a b : R) (I : C)
  (hg : C_has_integral g a b I) : C_has_integral (fun t => k * g t) a b (k * I).
Proof.
  destruct (C_has_integral_squeezed _ a b I hg) as [r i].
  apply C_has_integral_of_squeezed.
  - assert (e : Re (k * I) = Re k * Re I + - Im k * Im I) by (cbn; cring_paths).
    rewrite e.
    refine (squeezed_ext _ _ a b _ (fun t => _)
              (squeezed_plus _ _ a b _ _ (squeezed_scal (Re k) _ a b _ r)
                 (squeezed_scal (- Im k) _ a b _ i))).
    cbn. cring_paths.
  - assert (e : Im (k * I) = Re k * Im I + Im k * Re I) by (cbn; cring_paths).
    rewrite e.
    refine (squeezed_ext _ _ a b _ (fun t => _)
              (squeezed_plus _ _ a b _ _ (squeezed_scal (Re k) _ a b _ i)
                 (squeezed_scal (Im k) _ a b _ r))).
    cbn. cring_paths.
Qed.

Lemma C_has_integral_linear `{lem : ExcludedMiddle} `{ua : Univalence}
  (g h : R -> C) (k : C) (a b : R) (I J : C)
  (hg : C_has_integral g a b I) (hh : C_has_integral h a b J)
  : C_has_integral (fun t => g t + k * h t) a b (I + k * J).
Proof. exact (C_has_integral_plus _ _ a b _ _ hg (C_has_integral_scal k h a b J hh)). Qed.

(** * 3. Adjacent intervals *)

Lemma C_has_integral_Chasles `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : R -> C) (a c b : R) (I J : C)
  (h1 : C_has_integral g a c I) (h2 : C_has_integral g c b J)
  : C_has_integral g a b (I + J).
Proof.
  destruct (C_has_integral_squeezed _ a c I h1) as [r1 i1].
  destruct (C_has_integral_squeezed _ c b J h2) as [r2 i2].
  apply C_has_integral_of_squeezed.
  - exact (squeezed_concat _ a c b _ _ r1 r2).
  - exact (squeezed_concat _ a c b _ _ i1 i2).
Qed.

(** * 4. Continuous maps *)

Section Continuous.

  Lemma C_continuous_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : R -> C) (a b : R) (hab : a ≤ b)
    (hc : C_continuous_on g a b) : C_integrable g a b.
  Proof.
    exact (continuity_implies_RiemannInt _ a b hab (fst hc),
           continuity_implies_RiemannInt _ a b hab (snd hc)).
  Qed.

  Lemma C_continuous_integral `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : R -> C) (a b : R) (hab : a ≤ b)
    (hc : C_continuous_on g a b) : {I : C & C_has_integral g a b I}.
  Proof.
    pose proof (C_continuous_integrable g a b hab hc) as pr.
    exact (C_RiemannInt g a b pr; (pr; idpath)).
  Qed.
End Continuous.

(** * 5. The bound *)

(** A nonzero complex number rotated onto its modulus. *)
Lemma C_rotate `{lem : ExcludedMiddle} `{ua : Univalence} (I : C) (n : I <> 0)
  : {u : C & prod (Cmod u = 1) (u * I = C_of_R (Cmod I))}.
Proof.
  pose proof (Cmod_pos I n) as P.
  assert (nm : Cmod I <> 0) by (intro e; rewrite e in P; exact (Rlt_irrefl _ P)).
  exists (C_of_R (Cmod I) * / I). split.
  - rewrite Cmod_mult, Cmod_C_of_R, (Cmod_inv I n), (Rabs_right _ (Cmod_nonneg I)).
    exact (decfield_mult_inv _ nm).
  - pose proof (decfield_mult_inv I n) as e.
    transitivity (C_of_R (Cmod I) * (I * / I)); [cring_paths | rewrite e; cring_paths].
Qed.

(** The modulus of an integral is at most the integral of a bound of [|g|]. *)
Theorem C_has_integral_mod_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : R -> C) (a b : R) (I : C) (hg : C_has_integral g a b I)
  (w : R -> R) (pw : Riemann_integrable w a b) (hab : a ≤ b)
  (hw : forall t, a ≤ t -> t ≤ b -> Cmod (g t) ≤ w t)
  : Cmod I ≤ RiemannInt w a b pw.
Proof.
  destruct (C_decpaths I 0) as [e | n].
  - rewrite e, Cmod_0.
    pose proof (Riemann_integrable_const 0 a b hab) as p0.
    assert (e0 : RiemannInt (fun _ => 0) a b p0 = 0).
    { refine (RiemannInt_const 0 a b p0 @ _). cring_paths. }
    refine (Rle_rewrite_l e0 (RiemannInt_le _ _ a b p0 pw (fun t h1 h2 => _))).
    exact (Rle_trans _ _ _ (Cmod_nonneg _) (hw t h1 h2)).
  - destruct (C_rotate I n) as [u [mu eu]].
    destruct (C_has_integral_scal u g a b I hg) as [[p q] E].
    assert (eI : Cmod I = RiemannInt _ a b p).
    { transitivity (Re (u * I)); [rewrite eu; reflexivity | rewrite <- E; reflexivity]. }
    rewrite eI. refine (RiemannInt_le _ _ a b p pw (fun t h1 h2 => _)).
    refine (Rle_trans _ _ _ (Rle_abs _) (Rle_trans _ _ _ (Rabs_Re_le _) _)).
    rewrite Cmod_mult, mu. refine (Rle_rewrite_l _ (hw t h1 h2)). cring_paths.
Qed.

Theorem C_has_integral_bound `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : R -> C) (a b M : R) (hab : a ≤ b) (I : C)
  (h : C_has_integral g a b I) (hM : forall t, a ≤ t -> t ≤ b -> Cmod (g t) ≤ M)
  : Cmod I ≤ M * (b - a).
Proof.
  pose proof (Riemann_integrable_const M a b hab) as pM.
  refine (Rle_rewrite_r (RiemannInt_const M a b pM) _).
  exact (C_has_integral_mod_le g a b I h _ pM hab hM).
Qed.
