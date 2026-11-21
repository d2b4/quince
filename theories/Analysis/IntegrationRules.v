(** Integration by parts and by substitution, under [ExcludedMiddle].
    By parts: if [u] and [v] have derivatives [u'] and [v'] on
    [[a, b]] and [u' v], [u v'] are integrable there, the integral of
    [u v'] is [u b v b - u a v a] minus the integral of [u' v], by the
    product rule and the second form of the fundamental theorem. By
    substitution: for [f] continuous and [phi] with derivative [phi']
    on [[a, b]], the integral of [f (phi t) phi' t] over [[a, b]] is
    the oriented integral of [f] from [phi a] to [phi b], the primitive
    of Analysis/Primitive, by the chain rule. Both take the integrals'
    existence as hypotheses; for by parts, continuous derivatives
    discharge them ([RiemannInt_by_parts_continuous]), and substitution
    keeps them.

    Original: the two rules are the textbook ones, written fresh.
    Neither is stated in Rocq Stdlib's RiemannInt.v or NewtonInt.v
    (rocq-stdlib 9.1.0); RiemannInt.v gives only the interface they are
    stated over, [Riemann_integrable], [RiemannInt], [FTC_Riemann] and a
    [primitive] on [[a, b]]. Nothing is copied.

    Contents:
    1. Integration by parts
    2. Integration by substitution
    3. Examples

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Analysis Require Import Continuity Derivatives ChainRule ExtremeValue Integral.
From Quince.Analysis Require Import IntegralContinuous IntegralLinear Primitive FTC.
Local Open Scope hierarchy_scope.

Section Rules.

  (** * 1. Integration by parts *)

  Theorem RiemannInt_by_parts `{lem : ExcludedMiddle} `{ua : Univalence}
    (u u' v v' : R -> R) (a b : R)
    (hu : forall x, a ≤ x -> x ≤ b -> derivable_pt_lim u x (u' x))
    (hv : forall x, a ≤ x -> x ≤ b -> derivable_pt_lim v x (v' x))
    (p1 : Riemann_integrable (fun x => u x * v' x) a b)
    (p2 : Riemann_integrable (fun x => u' x * v x) a b)
    : RiemannInt (fun x => u x * v' x) a b p1
      = u b * v b - u a * v a - RiemannInt (fun x => u' x * v x) a b p2.
  Proof.
    pose proof (Riemann_integrable_plus _ _ a b p2 p1) as p.
    pose proof (FTC_Riemann (fun x => u x * v x) (fun x => u' x * v x + u x * v' x) a b p
                  (fun x h1 h2 => derivable_pt_lim_mult u v x _ _ (hu x h1 h2) (hv x h1 h2)))
      as e.
    rewrite (RiemannInt_plus _ _ a b p2 p1 p) in e.
    refine (_ @ ap (fun w => w - RiemannInt (fun x => u' x * v x) a b p2) e). cring_paths.
  Qed.

  (** With continuous derivatives on [[a, b]]. *)
  Corollary RiemannInt_by_parts_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
    (u u' v v' : R -> R) (a b : R) (hab : a ≤ b)
    (hu : forall x, a ≤ x -> x ≤ b -> derivable_pt_lim u x (u' x))
    (hv : forall x, a ≤ x -> x ≤ b -> derivable_pt_lim v x (v' x))
    (cu : continuous_on u' a b) (cv : continuous_on v' a b)
    : { p1 : Riemann_integrable (fun x => u x * v' x) a b &
      { p2 : Riemann_integrable (fun x => u' x * v x) a b &
        RiemannInt (fun x => u x * v' x) a b p1
        = u b * v b - u a * v a - RiemannInt (fun x => u' x * v x) a b p2 } }.
  Proof.
    pose (p1 := continuity_implies_RiemannInt _ a b hab (fun x h1 h2 =>
                  continuity_pt_mult _ _ x (derivable_continuous_pt u x _ (hu x h1 h2))
                    (cv x h1 h2))).
    pose (p2 := continuity_implies_RiemannInt _ a b hab (fun x h1 h2 =>
                  continuity_pt_mult _ _ x (cu x h1 h2)
                    (derivable_continuous_pt v x _ (hv x h1 h2)))).
    exact (p1; (p2; RiemannInt_by_parts u u' v v' a b hu hv p1 p2)).
  Qed.

  (** * 2. Integration by substitution *)

  Theorem RiemannInt_substitution `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (hc : forall x, continuity_pt f x)
    (phi phi' : R -> R) (a b : R)
    (hphi : forall t, a ≤ t -> t ≤ b -> derivable_pt_lim phi t (phi' t))
    (p : Riemann_integrable (fun t => f (phi t) * phi' t) a b)
    : RiemannInt (fun t => f (phi t) * phi' t) a b p = primitive f hc (phi a) (phi b).
  Proof.
    pose proof (FTC_Riemann (fun t => primitive f hc (phi a) (phi t)) _ a b p
                  (fun t h1 h2 => derivable_pt_lim_comp phi (primitive f hc (phi a)) t _ _
                     (hphi t h1 h2) (derivable_pt_lim_primitive f hc (phi a) (phi t))))
      as e.
    refine (e @ _). rewrite (primitive_a f hc (phi a)). cring_paths.
  Qed.

  (** When [phi a ≤ phi b] the right side is the integral over
      [[phi a, phi b]]. *)
  Corollary RiemannInt_substitution_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (hc : forall x, continuity_pt f x)
    (phi phi' : R -> R) (a b : R)
    (hphi : forall t, a ≤ t -> t ≤ b -> derivable_pt_lim phi t (phi' t))
    (p : Riemann_integrable (fun t => f (phi t) * phi' t) a b)
    (le : phi a ≤ phi b) (q : Riemann_integrable f (phi a) (phi b))
    : RiemannInt (fun t => f (phi t) * phi' t) a b p = RiemannInt f (phi a) (phi b) q.
  Proof.
    exact (RiemannInt_substitution f hc phi phi' a b hphi p
           @ primitive_le f hc (phi a) (phi b) le q).
  Qed.

  (** * 3. Examples *)

  (** By parts with [u = v = id]: the integral of [x] over [[0, 1]]
      is [1] minus itself. *)
  Example RiemannInt_id_by_parts `{lem : ExcludedMiddle} `{ua : Univalence}
    (p1 : Riemann_integrable (fun x => x * 1) 0 1)
    (p2 : Riemann_integrable (fun x => 1 * x) 0 1)
    : RiemannInt (fun x => x * 1) 0 1 p1 = 1 * 1 - 0 * 0 - RiemannInt (fun x => 1 * x) 0 1 p2
    := RiemannInt_by_parts (fun x => x) (fun _ => 1) (fun x => x) (fun _ => 1) 0 1
         (fun x _ _ => derivable_pt_lim_id x) (fun x _ _ => derivable_pt_lim_id x) p1 p2.

  (** Substitution along the identity is the primitive. *)
  Example RiemannInt_substitution_id `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (hc : forall x, continuity_pt f x)
    (a b : R) (p : Riemann_integrable (fun t => f t * 1) a b)
    : RiemannInt (fun t => f t * 1) a b p = primitive f hc a b
    := RiemannInt_substitution f hc (fun t => t) (fun _ => 1) a b
         (fun t _ _ => derivable_pt_lim_id t) p.

End Rules.
