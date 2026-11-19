(** The remainder of the linearization of a solution in its initial value. Let [f] be
    [L]-Lipschitz in its second argument on [[a, b] × Rⁿ], with solutions [φ y] of
    [x' = f (t, x)] from every [y], and let [A (t)] be linear maps bounded by [K] that
    approximate [f t] along [φ x₀] within [r] up to [e] times the distance
    ([linearizes_along]), uniformly in [t]. If [Ψ v] solves the variational equation
    [Ψ' = A (t) Ψ] from [v], then [θ t = φ (x₀ + h) t - φ x₀ t - Ψ h t] satisfies
    [‖θ t‖ ≤ n e ‖h‖ e^{n L (b - a)} (b - a) e^{n K (t - a)}] once
    [‖h‖ e^{n L (b - a)} ≤ r] ([dep_remainder_le]).

    The proof is Teschl's. By Differential/PicardUnique each of the three solutions is a fixed
    point of its Picard map, so [θ] is the integral of
    [f (s, φ (x₀ + h) s) - f (s, φ x₀ s) - A (s) (Ψ h s)], which is [A (s) θ s] plus the error
    of the linearization at [φ (x₀ + h) s] ([dep_integrand_le]). Lipschitz dependence
    (Differential/PicardDependence) keeps that point within [‖h‖ e^{n L (b - a)}] of
    [φ x₀ s] ([dep_close]), where the error is at most [e] times the distance. So
    [‖θ t‖ ≤ n e ‖h‖ e^{n L (b - a)} (b - a) + n K ∫ₐᵗ ‖θ‖] ([dep_theta_le]), and
    Analysis/Gronwall gives the bound.

    Original; G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, the author's
    preliminary version of the AMS book (preface dated April 2012), section 2.4, the case
    [k = 1] of the proof of Theorem 2.10, pp. 46–47, with the remainder bound after (2.52)
    taken as the hypothesis [linearizes_along]; here with [n L] and [n K] for Teschl's [L] and
    [‖A‖].

    Contents:
    1. Uniform linearization along a solution
    2. The remainder estimate
    3. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations OrderedRing OrderedField CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import FreeModule ModuleHom.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Exp Continuity Integral IntegralLinear
  ParamContinuity Primitive Gronwall.
From Quince.Topology Require Import RealMetric CompactSubspace ContinuousMap InnerNorm
  Hilbert.
From Quince.Functional Require Import NormedInstances ContinuousMaps.
From Quince.Differential Require Import PicardMap PicardBounds PicardUnique PicardDependence
  VariationalEquation.

Local Open Scope hierarchy_scope.

(** * 1. Uniform linearization along a solution *)

(** Within distance [r] of [X t], [f t] is [A t] up to [e] times the distance, for every [t] in
    [[a, b]]. *)
Definition linearizes_along `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n : nat} (f A : R -> fvec (R := R) n -> fvec (R := R) n)
  (X : R -> fvec (R := R) n) (a b e r : R) : Type
  := forall t u, a ≤ t -> t ≤ b -> inner_norm dot (u - X t) ≤ r
     -> inner_norm dot (f t u - f t (X t) - A t (u - X t)) ≤ e * inner_norm dot (u - X t).

Definition uniformly_linearized `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} {n : nat}
  (f A : R -> fvec (R := R) n -> fvec (R := R) n) (X : R -> fvec (R := R) n) (a b : R) : Type
  := forall e, 0 < e -> merely {r : R & prod (0 < r) (linearizes_along f A X a b e r)}.

Section DependenceRemainder.

  Context `{Funext} {n : nat} (a b : R) (hab : a ≤ b).

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).

  Context (f : R -> V -> V) (L : R) (L0 : 0 ≤ L) (A : R -> V -> V) (hA : forall t, IsModuleHom (A t))
    (K : R) (K0 : 0 ≤ K) (phi : V -> R -> V) (x0 : V) (Psi : V -> R -> V).

  Local Notation E := (exp (of_nat n * L * (b - a))).

  (** * 2. The remainder estimate *)

  Section Remainder.

    Context (e r : R) (e0 : 0 ≤ e) (h : V).

    Local Notation Y := (phi (x0 + h)).
    Local Notation X := (phi x0).
    Local Notation xY hphi := (sol_cmap a b hab f (x0 + h) Y (hphi (x0 + h))).
    Local Notation xX hphi := (sol_cmap a b hab f x0 X (hphi x0)).
    Local Notation xP hPsi := (sol_cmap a b hab A h (Psi h) (hPsi h)).
    Local Notation th hphi hPsi := (ext_dist a b hab ((xY hphi) - (xX hphi)) (xP hPsi)).
    Local Notation cth hphi hPsi := (ext_dist_continuous a b hab ((xY hphi) - (xX hphi)) (xP hPsi)).

    Lemma dep_close `{lem : ExcludedMiddle} `{ua : Univalence}
        (cf : IsContinuousField f)
        (hL : forall t y z, a ≤ t -> t ≤ b -> nV (f t y - f t z) ≤ L * nV (y - z))
        (hphi : forall y, solves_ivp f a b y (phi y)) (hh : nV h * E ≤ r)
        (s : R) (s1 : a ≤ s) (s2 : s ≤ b) : nV (Y s - X s) ≤ nV h * E.
    Proof.
      pose proof (lipschitz_dependence a b hab f L L0 (x0 + h) x0 Y X cf hL (hphi _) (hphi _)
                    s s1 s2) as k.
      assert (e1 : (x0 + h) - x0 = h).
      { apply path_forall. intro i. change (x0 i + h i + - x0 i = h i). cring_paths. }
      rewrite e1 in k.
      assert (q : of_nat n * L * (s - a) ≤ of_nat n * L * (b - a)).
      { refine (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ (of_nat_nonneg n) L0) _). linarith. }
      exact (Rle_trans _ _ _ k (Rmult_le_compat_l _ _ _ (inner_norm_nonneg dot h) (exp_le _ _ q))).
    Qed.

    Lemma dep_integrand_le `{lem : ExcludedMiddle} `{ua : Univalence}
        (cf : IsContinuousField f)
        (hL : forall t y z, a ≤ t -> t ≤ b -> nV (f t y - f t z) ≤ L * nV (y - z))
        (hK : forall t v, a ≤ t -> t ≤ b -> nV (A t v) ≤ K * nV v)
        (hphi : forall y, solves_ivp f a b y (phi y)) (hPsi : forall v, solves_ivp A a b v (Psi v))
        (hr : linearizes_along f A (phi x0) a b e r) (hh : nV h * E ≤ r)
        (s : R) (s1 : a ≤ s) (s2 : s ≤ b)
      : nV (integrand a b hab f (xY hphi) s - integrand a b hab f (xX hphi) s - integrand a b hab A (xP hPsi) s)
        ≤ e * (nV h * E) + K * (th hphi hPsi) s.
    Proof.
      rewrite (ext_dist_at a b hab ((xY hphi) - (xX hphi)) (xP hPsi) s s1 s2).
      unfold integrand.
      rewrite (ext_at a b hab (xY hphi) (s; (s1, s2))), (ext_at a b hab (xX hphi) (s; (s1, s2))),
        (ext_at a b hab (xP hPsi) (s; (s1, s2))).
      change (nV (f s (Y s) - f s (X s) - A s (Psi h s))
              ≤ e * (nV h * E) + K * nV (Y s - X s - Psi h s)).
      assert (q : f s (Y s) - f s (X s) - A s (Psi h s)
                  = (f s (Y s) - f s (X s) - A s (Y s - X s)) + A s (Y s - X s - Psi h s)).
      { rewrite !(linfield_minus A hA). apply path_forall. intro i.
        change (f s (Y s) i + - f s (X s) i + - A s (Psi h s) i
                = f s (Y s) i + - f s (X s) i + - (A s (Y s) i + - A s (X s) i)
                  + (A s (Y s) i + - A s (X s) i + - A s (Psi h s) i)).
        cring_paths. }
      rewrite q. refine (Rle_trans _ _ _ (inner_norm_triangle dot _ _) _).
      pose proof (dep_close cf hL hphi hh s s1 s2) as c.
      pose proof (hr s (Y s) s1 s2 (Rle_trans _ _ _ c hh)) as k1.
      pose proof (Rmult_le_compat_l _ _ _ e0 c) as k2.
      pose proof (hK s (Y s - X s - Psi h s) s1 s2) as k3.
      linarith.
    Qed.

    Lemma dep_coord_le `{lem : ExcludedMiddle} `{ua : Univalence}
        (cf : IsContinuousField f)
        (hL : forall t y z, a ≤ t -> t ≤ b -> nV (f t y - f t z) ≤ L * nV (y - z))
        (cA : IsContinuousField A) (hK : forall t v, a ≤ t -> t ≤ b -> nV (A t v) ≤ K * nV v)
        (hphi : forall y, solves_ivp f a b y (phi y)) (hPsi : forall v, solves_ivp A a b v (Psi v))
        (hr : linearizes_along f A (phi x0) a b e r) (hh : nV h * E ≤ r)
        (t : R) (t1 : a ≤ t) (t2 : t ≤ b) (i : Fin n)
      : Rabs (picard_int a b hab f cf (xY hphi) t i - picard_int a b hab f cf (xX hphi) t i
              - picard_int a b hab A cA (xP hPsi) t i)
        ≤ e * (nV h * E) * (t - a) + K * primitive (th hphi hPsi) (cth hphi hPsi) a t.
    Proof.
      set (c := e * (nV h * E)).
      set (G := integrand a b hab f). set (GA := integrand a b hab A).
      assert (cb : forall s, continuity_pt (fun s => c + K * (th hphi hPsi) s) s).
      { intro s. exact (continuity_pt_plus _ _ s (continuity_pt_const c s)
                          (continuity_pt_scal K _ s ((cth hphi hPsi) s))). }
      assert (cnb : forall s, continuity_pt (fun s => - (c + K * (th hphi hPsi) s)) s).
      { intro s. exact (continuity_pt_opp _ s (cb s)). }
      pose proof (cont_integrable _ (cth hphi hPsi) a t t1) as pth.
      pose proof (cont_integrable _ (fun s => continuity_pt_const c s) a t t1) as pc.
      pose proof (cont_integrable _ (fun s => continuity_pt_scal K _ s ((cth hphi hPsi) s)) a t t1) as pK.
      pose proof (cont_integrable _ cb a t t1) as pb.
      pose proof (cont_integrable _ cnb a t t1) as pnb.
      pose proof (cont_integrable _ (integrand_coord_continuous a b hab f cf (xY hphi) i) a t t1) as py.
      pose proof (cont_integrable _ (integrand_coord_continuous a b hab f cf (xX hphi) i) a t t1) as px.
      pose proof (cont_integrable _ (integrand_coord_continuous a b hab A cA (xP hPsi) i) a t t1) as pp.
      rewrite (picard_int_riemann a b hab f cf (xY hphi) i t t1 py),
        (picard_int_riemann a b hab f cf (xX hphi) i t t1 px),
        (picard_int_riemann a b hab A cA (xP hPsi) i t t1 pp), (primitive_le _ (cth hphi hPsi) a t t1 pth).
      assert (eb : RiemannInt (fun s => c + K * (th hphi hPsi) s) a t pb = c * (t - a) + K * RiemannInt (th hphi hPsi) a t pth).
      { rewrite (RiemannInt_plus _ _ a t pc pK pb), (RiemannInt_const c a t pc),
          (RiemannInt_scal K (th hphi hPsi) a t pth pK). reflexivity. }
      assert (hb : forall s, a ≤ s -> s ≤ t -> Rabs (G (xY hphi) s i - G (xX hphi) s i - GA (xP hPsi) s i) ≤ c + K * (th hphi hPsi) s).
      { intros s s1 s2.
        refine (Rle_trans _ _ _ (coord_le_norm (G (xY hphi) s - G (xX hphi) s - GA (xP hPsi) s) i) _).
        exact (dep_integrand_le cf hL hK hphi hPsi hr hh s s1 (Rle_trans _ _ _ s2 t2)). }
      pose proof (Riemann_integrable_minus _ _ a t (Riemann_integrable_minus _ _ a t py px) pp)
        as pg.
      pose proof (RiemannInt_le _ _ a t pg pb
                    (fun s s1 s2 => Rle_trans _ _ _ (Rle_abs _) (hb s s1 s2))) as k1.
      pose proof (RiemannInt_le _ _ a t pnb pg
                    (fun s s1 s2 => ltac:(cbn beta; unfold G, GA in hb; pose proof (hb s s1 s2);
                       pose proof (Rabs_opp_le (integrand a b hab f (xY hphi) s i
                                                - integrand a b hab f (xX hphi) s i
                                                - integrand a b hab A (xP hPsi) s i)); linarith))) as k2.
      rewrite (RiemannInt_opp _ a t pb pnb) in k2.
      rewrite (RiemannInt_minus _ _ a t (Riemann_integrable_minus _ _ a t py px) pp),
        (RiemannInt_minus _ _ a t py px) in k1, k2.
      rewrite eb in k1, k2.
      apply Rabs_le; linarith.
    Qed.

    Lemma dep_theta_le `{lem : ExcludedMiddle} `{ua : Univalence}
        (cf : IsContinuousField f)
        (hL : forall t y z, a ≤ t -> t ≤ b -> nV (f t y - f t z) ≤ L * nV (y - z))
        (cA : IsContinuousField A) (hK : forall t v, a ≤ t -> t ≤ b -> nV (A t v) ≤ K * nV v)
        (hphi : forall y, solves_ivp f a b y (phi y)) (hPsi : forall v, solves_ivp A a b v (Psi v))
        (hr : linearizes_along f A (phi x0) a b e r) (hh : nV h * E ≤ r)
        (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
      : (th hphi hPsi) t ≤ of_nat n * (e * (nV h * E)) * (b - a) + of_nat n * K * primitive (th hphi hPsi) (cth hphi hPsi) a t.
    Proof.
      rewrite (ext_dist_at a b hab ((xY hphi) - (xX hphi)) (xP hPsi) t t1 t2).
      pose proof (picard_sol_at a b hab f (x0 + h) cf (xY hphi)
                    (sol_fixed a b hab f cf (x0 + h) Y (hphi _)) (t; (t1, t2))) as eY.
      pose proof (picard_sol_at a b hab f x0 cf (xX hphi) (sol_fixed a b hab f cf x0 X (hphi _))
                    (t; (t1, t2))) as eX.
      pose proof (picard_sol_at a b hab A h cA (xP hPsi) (sol_fixed a b hab A cA h (Psi h) (hPsi h))
                    (t; (t1, t2))) as eP.
      change (nV ((xY hphi) (t; (t1, t2)) - (xX hphi) (t; (t1, t2)) - (xP hPsi) (t; (t1, t2)))
              ≤ of_nat n * (e * (nV h * E)) * (b - a) + of_nat n * K * primitive (th hphi hPsi) (cth hphi hPsi) a t).
      rewrite <- eY, <- eX, <- eP. unfold picard_sol.
      set (PY := picard_int a b hab f cf (xY hphi) t). set (PX := picard_int a b hab f cf (xX hphi) t).
      set (PP := picard_int a b hab A cA (xP hPsi) t).
      assert (q : x0 + h + PY - (x0 + PX) - (h + PP) = PY - PX - PP).
      { apply path_forall. intro i.
        change (x0 i + h i + PY i + - (x0 i + PX i) + - (h i + PP i) = PY i + - PX i + - PP i).
        cring_paths. }
      rewrite q. refine (Rle_trans _ _ _ (norm_le_sum_coord _) _).
      assert (sc : sum_fin n (fun i => Rabs ((PY - PX - PP) i))
                   ≤ sum_fin n (fun _ => e * (nV h * E) * (t - a) + K * primitive (th hphi hPsi) (cth hphi hPsi) a t)).
      { apply sum_fin_le. intro i. exact (dep_coord_le cf hL cA hK hphi hPsi hr hh t t1 t2 i). }
      refine (Rle_trans _ _ _ sc _). rewrite sum_fin_const.
      pose proof (Rmult_le_compat_l _ _ _
                    (Rmult_le_pos _ _ (of_nat_nonneg n)
                       (Rmult_le_pos _ _ e0 (Rmult_le_pos _ _ (inner_norm_nonneg dot h)
                                                (Rlt_le_incl _ _
                                                   (exp_pos (of_nat n * L * (b - a)))))))
                    (ltac:(linarith) : t - a ≤ b - a)) as k.
      assert (z : of_nat n * (e * (nV h * E) * (t - a) + K * primitive (th hphi hPsi) (cth hphi hPsi) a t)
                  = of_nat n * (e * (nV h * E)) * (t - a) + of_nat n * K * primitive (th hphi hPsi) (cth hphi hPsi) a t)
        by cring_paths.
      rewrite z. linarith.
    Qed.

    Theorem dep_remainder_le `{lem : ExcludedMiddle} `{ua : Univalence}
        (cf : IsContinuousField f)
        (hL : forall t y z, a ≤ t -> t ≤ b -> nV (f t y - f t z) ≤ L * nV (y - z))
        (cA : IsContinuousField A) (hK : forall t v, a ≤ t -> t ≤ b -> nV (A t v) ≤ K * nV v)
        (hphi : forall y, solves_ivp f a b y (phi y)) (hPsi : forall v, solves_ivp A a b v (Psi v))
        (hr : linearizes_along f A (phi x0) a b e r) (hh : nV h * E ≤ r)
        (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
      : nV (Y t - X t - Psi h t)
        ≤ of_nat n * (e * (nV h * E)) * (b - a) * exp (of_nat n * K * (t - a)).
    Proof.
      pose proof (gronwall (th hphi hPsi) a b _ (of_nat n * K) (Rmult_le_pos _ _ (of_nat_nonneg n) K0) (cth hphi hPsi)
                    (dep_theta_le cf hL cA hK hphi hPsi hr hh) t t1 t2) as g.
      rewrite (ext_dist_at a b hab ((xY hphi) - (xX hphi)) (xP hPsi) t t1 t2) in g. exact g.
    Qed.

  End Remainder.
End DependenceRemainder.

(** * 3. Examples *)

(** * 4. Examples *)

Example linearizes_along_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n : nat} (f A : R -> fvec (R := R) n -> fvec (R := R) n)
  (X : R -> fvec (R := R) n) (a b e r : R)
  : linearizes_along f A X a b e r
    = forall t u, a ≤ t -> t ≤ b -> inner_norm dot (u - X t) ≤ r
      -> inner_norm dot (f t u - f t (X t) - A t (u - X t)) ≤ e * inner_norm dot (u - X t)
  := idpath.

Example uniformly_linearized_at `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} {n : nat}
  (f A : R -> fvec (R := R) n -> fvec (R := R) n) (X : R -> fvec (R := R) n) (a b : R)
  : uniformly_linearized f A X a b
    = forall e, 0 < e -> merely {r : R & prod (0 < r) (linearizes_along f A X a b e r)}
  := idpath.
