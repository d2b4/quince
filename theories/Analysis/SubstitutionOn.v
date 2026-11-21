(** Integration by substitution with [f] continuous only on an
    interval [[c, d]], under [ExcludedMiddle]. Let [phi] have the
    derivative [phi'] on [[a, b]] and take its values there in
    [[c, d]], and let [h t = f (phi t) phi' t] on [[a, b]]. Then the
    integral of [h] over [[a, b]] is the integral of [f] from [phi a]
    to [phi b], or minus the integral from [phi b] to [phi a] when
    [phi] decreases. [IntegrationRules.RiemannInt_substitution] asks
    [f] to be continuous everywhere; here [f] is replaced by
    [f ∘ clamp c d], which is, and which agrees with [f] on [[c, d]].
    So integrands such as [t ↦ tᵖ⁻¹ (1 - t)^(q-1)], continuous only on
    [(0, 1)], can be substituted on each closed interval inside it.

    Original, over Analysis/IntegrationRules and Analysis/Primitive.
    [continuity_pt_clamped] moved here from Differential/FundamentalLemma
    on 2026-11-12, so that the Analysis layer can use it.

    Contents:
    1. The clamped integrand
    2. Substitution against the primitive
    3. Increasing and decreasing substitutions
    4. Example

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Clamp.
From Quince.Analysis Require Import Continuity Derivatives ChainRule ExtremeValue Integral.
From Quince.Analysis Require Import Primitive FTC ImproperShift.
Local Open Scope hierarchy_scope.

(** * 1. The clamped integrand *)

(** A map continuous on [[a, b]], read through the clamp onto [[a, b]], is continuous
    everywhere, and agrees with the map on [[a, b]]. *)
Lemma continuity_pt_clamped `{lem : ExcludedMiddle} `{ua : Univalence}
    (xi : R -> R) (a b : R) (hab : a ≤ b) (hc : continuous_on xi a b)
  (x : R) : continuity_pt (fun t => xi (clamp a b t)) x.
Proof.
  exact (continuity_pt_comp (clamp a b) xi x (continuity_pt_clamp a b x)
           (hc _ (clamp_lo a b x) (clamp_hi a b x hab))).
Qed.

Section SubstitutionOn.

  Context (f phi phi' h : R -> R) (a b c d : R) (cd : c ≤ d) (hc : forall t, a ≤ t -> t ≤ b -> c ≤ phi t)
    (hd : forall t, a ≤ t -> t ≤ b -> phi t ≤ d)
    (hh : forall t, a ≤ t -> t ≤ b -> h t = f (phi t) * phi' t).

  Local Notation g := (fun t => f (clamp c d t)).
  Local Notation hg hf := (continuity_pt_clamped f c d cd hf).

  (** * 2. Substitution against the primitive *)

  Theorem RiemannInt_subst_primitive `{lem : ExcludedMiddle} `{ua : Univalence}
      (hf : forall t, c ≤ t -> t ≤ d -> continuity_pt f t)
      (hphi : forall t, a ≤ t -> t ≤ b -> derivable_pt_lim phi t (phi' t))
      (p : Riemann_integrable h a b)
    : RiemannInt h a b p = primitive g (hg hf) (phi a) (phi b).
  Proof.
    refine (FTC_Riemann (fun t => primitive g (hg hf) (phi a) (phi t)) h a b p (fun t h1 h2 => _)
            @ _).
    - refine (transport (derivable_pt_lim _ t) _
                (derivable_pt_lim_comp phi (primitive g (hg hf) (phi a)) t _ _ (hphi t h1 h2)
                   (derivable_pt_lim_primitive g (hg hf) (phi a) (phi t)))).
      exact (ap (fun z => f z * phi' t) (clamp_id c d (phi t) (hc t h1 h2) (hd t h1 h2))
             @ (hh t h1 h2)^).
    - rewrite (primitive_a g (hg hf) (phi a)). cring_paths.
  Qed.

  (** [g] and [f] agree on [[c, d]], so on any interval inside it. *)
  Lemma RiemannInt_clamped `{lem : ExcludedMiddle} `{ua : Univalence}
      (hf : forall t, c ≤ t -> t ≤ d -> continuity_pt f t)
      (u v : R) (uv : u ≤ v) (cu : c ≤ u) (vd : v ≤ d)
    (q : Riemann_integrable f u v)
    : RiemannInt g u v (cont_integrable g (hg hf) u v uv) = RiemannInt f u v q.
  Proof.
    refine (RiemannInt_ext_on g f u v _ q (fun y h1 h2 => _)).
    exact (ap f (clamp_id c d y (Rle_trans _ _ _ cu h1) (Rle_trans _ _ _ h2 vd))).
  Qed.

  (** * 3. Increasing and decreasing substitutions *)

  Context (ab : a ≤ b).

  (** When [phi a ≤ phi b], the integral of [f] over [[phi a, phi b]]. *)
  Theorem RiemannInt_subst_on `{lem : ExcludedMiddle} `{ua : Univalence}
      (hf : forall t, c ≤ t -> t ≤ d -> continuity_pt f t)
      (hphi : forall t, a ≤ t -> t ≤ b -> derivable_pt_lim phi t (phi' t))
      (al be : R) (ea : phi a = al) (eb : phi b = be) (le : al ≤ be)
    (p : Riemann_integrable h a b) (q : Riemann_integrable f al be)
    : RiemannInt h a b p = RiemannInt f al be q.
  Proof.
    destruct ea, eb.
    refine (RiemannInt_subst_primitive hf hphi p
            @ primitive_le g (hg hf) (phi a) (phi b) le (cont_integrable g (hg hf) _ _ le) @ _).
    exact (RiemannInt_clamped hf _ _ le (hc a (Rle_refl a) ab) (hd b ab (Rle_refl b)) q).
  Qed.

  (** When [phi b ≤ phi a], minus the integral over [[phi b, phi a]]. *)
  Theorem RiemannInt_subst_on_rev `{lem : ExcludedMiddle} `{ua : Univalence}
      (hf : forall t, c ≤ t -> t ≤ d -> continuity_pt f t)
      (hphi : forall t, a ≤ t -> t ≤ b -> derivable_pt_lim phi t (phi' t))
      (al be : R) (ea : phi a = al) (eb : phi b = be) (le : be ≤ al)
    (p : Riemann_integrable h a b) (q : Riemann_integrable f be al)
    : RiemannInt h a b p = - RiemannInt f be al q.
  Proof.
    destruct ea, eb.
    pose proof (primitive_increment g (hg hf) (phi a) (phi b) (phi a) le (cont_integrable g (hg hf) _ _ le))
      as e.
    rewrite (primitive_a g (hg hf) (phi a)) in e.
    rewrite (RiemannInt_subst_primitive hf hphi p), <- (RiemannInt_clamped hf _ _ le
               (hc b ab (Rle_refl b)) (hd a (Rle_refl a) ab) q), <- e.
    cring_paths.
  Qed.

End SubstitutionOn.

(** * 4. Example *)

(** The clamp itself, as [f ∘ clamp 0 1] with [f] the identity. *)
Example continuity_clamp_01 `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : continuity_pt (fun t => clamp 0 1 t) x
  := continuity_pt_clamped (fun t => t) 0 1 (Rlt_le_incl _ _ Rlt_0_1) (fun t _ _ => continuity_pt_id t) x.
