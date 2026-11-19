(** The first variation of the action, and the Euler–Lagrange equation in integral form. A
    Lagrangian [L x u z] is differentiable in its two last slots, with partials [L_y] and [L_z]
    ([HasDeriv2]: the error of the linear approximation at [(u, z)] is small against
    [|h| + |k|]), and [L], [L_y], [L_z] are jointly continuous in all three slots ([cont3_at]).
    The action of a curve [u] with derivative [u'] is [∫ₐᵇ L (x, u, u')] ([action]).

    - [first_variation]: for a variation [η] with derivative [η'], the derivative at [s = 0]
      of the action of [y + s η] is [∫ₐᵇ (L_y η + L_z η')], along [y], [y'] (Liberzon (2.14)).
      Along a line, [s ↦ L (x, y + s η, y' + s η')] has the derivative [L_y η + L_z η']
      ([deriv2_line]), which is jointly continuous in [(s, x)]; section 5's differentiation
      under the integral sign gives the rest.
    - [euler_lagrange]: if [y] minimises the action locally along every variation, then
      [L_z (x, y, y') = L_z (a, y a, y' a) + ∫ₐˣ L_y (w, y, y')] on [[a, b]] (Liberzon (2.23)).
      The first variation vanishes at a minimum (section 5's [deriv_local_min]). Integrating
      [L_y η] by parts against [P x = ∫ₐˣ L_y] turns it into [∫ (L_z - P) η' = 0], and
      du Bois-Reymond's lemma (Differential/FundamentalLemma) makes [L_z - P] constant. This
      form needs no second derivative of [y].

    The curve [y] is [C¹] on all of [R], so that [P] is section 5's primitive. Integrability
    proofs are quantified in the minimality hypothesis, since [RiemannInt] takes one; the
    integral does not depend on it. Excluded middle enters through section 5's integral, as a
    section hypothesis.

    Original; D. Liberzon, *Calculus of Variations and Optimal Control Theory*, the author's
    preliminary copy of the Princeton book, 2.3.1, pp. 28–30, and 2.3.3, p. 33, read in the
    author's PDF (dated August 9, 2011) on 2026-11-07. Liberzon assumes [L ∈ C¹] and [y] in [C¹]
    on [[a, b]].

    The Lagrangian's calculus along curves is in Differential/Lagrangian.

    Contents:
    1. The first variation
    2. The Euler–Lagrange equation

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Derivatives ExtremeValue Integral
  IntegralLinear IntegralContinuous IntegrationRules Primitive Rolle ParamContinuity
  JointContinuity ParamDerivative.
From Quince.Differential Require Import FundamentalLemma Lagrangian.
Local Open Scope hierarchy_scope.

Section EulerLagrange.

  (** * 1. The first variation *)

  Theorem first_variation `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (hab : a < b) (Lag Ly Lz : R -> R -> R -> R)
      (hL : forall x u z, HasDeriv2 (Lag x) u z (Ly x u z) (Lz x u z))
      (hLy : forall x u z, cont3_at Ly x u z) (hLz : forall x u z, cont3_at Lz x u z)
      (y dy : R -> R) (hy : forall x, derivable_pt_lim y x (dy x))
    (hdy : continuous_on dy a b) (eta deta : R -> R) (he : IsVariation a b eta deta)
    (pr : forall s, Riemann_integrable
            (fun x => Lag x (y x + s * eta x) (dy x + s * deta x)) a b)
    (pv : Riemann_integrable
            (fun x => Ly x (y x) (dy x) * eta x + Lz x (y x) (dy x) * deta x) a b)
    : derivable_pt_lim
        (fun s => action Lag a b (fun x => y x + s * eta x) (fun x => dy x + s * deta x) (pr s))
        0 (RiemannInt (fun x => Ly x (y x) (dy x) * eta x + Lz x (y x) (dy x) * deta x) a b pv).
  Proof.
    pose proof (Rlt_le_incl _ _ hab) as ab.
    pose (g := fun t x => Ly x (y x + t * eta x) (dy x + t * deta x) * eta x
                         + Lz x (y x + t * eta x) (dy x + t * deta x) * deta x).
    assert (ce : forall x, continuity_pt eta x)
      by (intro x; exact (derivable_continuous_pt eta x _ (fst (fst he) x))).
    assert (cy : forall x, continuity_pt y x)
      by (intro x; exact (derivable_continuous_pt y x _ (hy x))).
    (* the derivative in [s] is jointly continuous at [s = 0] *)
    assert (hg : forall x, a ≤ x -> x ≤ b -> cont2_at g 0 x).
    { intros x x1 x2. pose proof (snd (fst he) x x1 x2) as cd.
      refine (cont2_plus _ _ 0 x (cont2_mult _ _ 0 x _ _) (cont2_mult _ _ 0 x _ _)).
      - exact (cont2_along Ly hLy y dy eta deta 0 x (cy x) (hdy x x1 x2) (ce x) cd).
      - exact (cont2_comp eta _ 0 x (cont2_snd 0 x) (ce x)).
      - exact (cont2_along Lz hLz y dy eta deta 0 x (cy x) (hdy x x1 x2) (ce x) cd).
      - exact (cont2_comp deta _ 0 x (cont2_snd 0 x) cd). }
    assert (pg : Riemann_integrable (g 0) a b)
      by exact (continuity_implies_RiemannInt _ a b ab
                  (fun x x1 x2 => cont2_slice _ 0 x (hg x x1 x2))).
    pose proof (param_derivative (fun s x => Lag x (y x + s * eta x) (dy x + s * deta x)) g a b 0 1
                  ab Rlt_0_1
                  (fun x t _ _ _ => deriv2_line (Lag x) (y x) (dy x) (eta x) (deta x) t _ _
                                      (hL x _ _))
                  hg pr pg) as D.
    refine (transport _ _ D). unfold g.
    apply RiemannInt_ext. intro x.
    assert (e1 : y x + 0 * eta x = y x) by cring_paths.
    assert (e2 : dy x + 0 * deta x = dy x) by cring_paths.
    rewrite e1, e2. reflexivity.
  Qed.

  (** * 2. The Euler–Lagrange equation *)

  Theorem euler_lagrange `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (hab : a < b) (Lag Ly Lz : R -> R -> R -> R)
      (hL : forall x u z, HasDeriv2 (Lag x) u z (Ly x u z) (Lz x u z))
      (hLc : forall x u z, cont3_at Lag x u z) (hLy : forall x u z, cont3_at Ly x u z)
      (hLz : forall x u z, cont3_at Lz x u z)
      (y dy : R -> R) (hy : forall x, derivable_pt_lim y x (dy x))
    (hdy : forall x, continuity_pt dy x)
    (hmin : forall eta deta, IsVariation a b eta deta
            -> merely {d : R & prod (0 < d) (forall s, Rabs s < d -> forall p0 p1,
                 action Lag a b y dy p0
                 ≤ action Lag a b (fun x => y x + s * eta x) (fun x => dy x + s * deta x) p1)})
    : forall x, a ≤ x -> x ≤ b
      -> forall p : Riemann_integrable (fun w => Ly w (y w) (dy w)) a x,
         Lz x (y x) (dy x) = Lz a (y a) (dy a) + RiemannInt (fun w => Ly w (y w) (dy w)) a x p.
  Proof.
    pose proof (Rlt_le_incl _ _ hab) as ab.
    assert (cy : forall x, continuity_pt y x)
      by (intro x; exact (derivable_continuous_pt y x _ (hy x))).
    assert (cLy : forall x, continuity_pt (fun w => Ly w (y w) (dy w)) x)
      by (intro x; exact (continuity_along Ly hLy y dy x (cy x) (hdy x))).
    assert (cLz : forall x, continuity_pt (fun w => Lz w (y w) (dy w)) x)
      by (intro x; exact (continuity_along Lz hLz y dy x (cy x) (hdy x))).
    (* the first variation vanishes along every variation *)
    assert (V0 : forall eta deta, IsVariation a b eta deta -> forall pv,
              RiemannInt (fun x => Ly x (y x) (dy x) * eta x + Lz x (y x) (dy x) * deta x) a b pv
              = 0).
    { intros eta deta hv pv.
      assert (ce : forall x, continuity_pt eta x)
        by (intro x; exact (derivable_continuous_pt eta x _ (fst (fst hv) x))).
      pose (pr := fun s => continuity_implies_RiemannInt _ a b ab
                    (fun x x1 x2 => cont2_slice _ s x (cont2_along Lag hLc y dy eta deta s x (cy x)
                                     (hdy x) (ce x) (snd (fst hv) x x1 x2)))).
      pose proof (first_variation a b hab Lag Ly Lz hL hLy hLz y dy hy (fun x _ _ => hdy x) eta deta hv pr pv) as D.
      refine (Trunc_rec _ (hmin eta deta hv)). intros [d [pd hd]].
      refine (deriv_local_min _ 0 _ d D pd (fun s hs => _)).
      pose (p0 := continuity_implies_RiemannInt (fun x => Lag x (y x) (dy x)) a b ab
                    (fun x _ _ => continuity_along Lag hLc y dy x (cy x) (hdy x))).
      refine (Rle_rewrite_l _ (hd s (Rlt_rewrite_l (Rdist_0_r s) hs) p0 (pr s))).
      unfold action. apply RiemannInt_ext. intro x.
      assert (e1 : y x + 0 * eta x = y x) by cring_paths.
      assert (e2 : dy x + 0 * deta x = dy x) by cring_paths.
      rewrite e1, e2. reflexivity. }
    pose (P := primitive _ cLy a).
    pose proof (derivable_pt_lim_primitive _ cLy a) as hP.
    assert (cP : forall x, continuity_pt P x)
      by (intro x; exact (derivable_continuous_pt P x _ (hP x))).
    assert (hxi : continuous_on (fun x => Lz x (y x) (dy x) - P x) a b)
      by (intros x _ _; exact (continuity_pt_minus _ _ x (cLz x) (cP x))).
    (* [∫ (L_z - P) η' = ∫ (L_y η + L_z η') = 0], by parts, so [L_z - P] is constant *)
    assert (hD : forall x, a ≤ x -> x ≤ b
              -> Lz x (y x) (dy x) - P x = Lz a (y a) (dy a) - P a).
    { refine (du_bois_reymond a b hab _ hxi _). intros eta deta hv pr.
      assert (ce : forall x, continuity_pt eta x)
        by (intro x; exact (derivable_continuous_pt eta x _ (fst (fst hv) x))).
      pose (cint := fun f (hf : continuous_on f a b) => continuity_implies_RiemannInt f a b ab hf).
      assert (c1 : continuous_on (fun x => P x * deta x) a b)
        by (intros x x1 x2; exact (continuity_pt_mult _ _ x (cP x) (snd (fst hv) x x1 x2))).
      assert (c2 : continuous_on (fun x => Ly x (y x) (dy x) * eta x) a b)
        by (intros x _ _; exact (continuity_pt_mult _ _ x (cLy x) (ce x))).
      assert (c3 : continuous_on
                     (fun x => Ly x (y x) (dy x) * eta x + Lz x (y x) (dy x) * deta x) a b)
        by (intros x x1 x2; exact (continuity_pt_plus _ _ x (c2 x x1 x2)
              (continuity_pt_mult _ _ x (cLz x) (snd (fst hv) x x1 x2)))).
      assert (c4 : continuous_on (fun x => P x * deta x + Ly x (y x) (dy x) * eta x) a b)
        by (intros x x1 x2; exact (continuity_pt_plus _ _ x (c1 x x1 x2) (c2 x x1 x2))).
      assert (c5 : continuous_on
                     (fun x => (Ly x (y x) (dy x) * eta x + Lz x (y x) (dy x) * deta x)
                               - (P x * deta x + Ly x (y x) (dy x) * eta x)) a b)
        by (intros x x1 x2; exact (continuity_pt_minus _ _ x (c3 x x1 x2) (c4 x x1 x2))).
      rewrite (RiemannInt_ext _ _ a b pr (cint _ c5) (fun x => ltac:(cbv beta; cring_paths))).
      rewrite (RiemannInt_minus _ _ a b (cint _ c3) (cint _ c4)).
      rewrite (RiemannInt_plus _ _ a b (cint _ c1) (cint _ c2)).
      rewrite (RiemannInt_by_parts P _ eta deta a b (fun x _ _ => hP x)
                 (fun x _ _ => fst (fst hv) x) (cint _ c1) (cint _ c2)).
      rewrite (V0 eta deta hv), (fst (snd hv)), (snd (snd hv)). cring_paths. }
    intros x x1 x2 p.
    pose proof (hD x x1 x2) as Ex.
    assert (Pa : P a = 0) by exact (primitive_a _ cLy a).
    assert (Px : P x = RiemannInt (fun w => Ly w (y w) (dy w)) a x p)
      by exact (primitive_le _ cLy a x x1 p).
    clearbody P. linarith.
  Qed.

End EulerLagrange.
