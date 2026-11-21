(** Almost everywhere. A property [P] of the points of a measure space
    holds almost everywhere, [ae mu P], when it holds off a measurable
    set of measure zero; the record carries the null set. Such
    properties are closed under consequence, under pairs and under
    finite conjunctions ([ae_forall_fin], [ae_forall_finite]), so
    almost-everywhere equality is an equivalence relation. A simple
    function's integral over a null set is zero; restricting a simple
    function below [f] to the complement of the null set therefore keeps
    its integral and puts it below [g] when [f ≤ g] almost everywhere.
    So the integral in [[0, ∞]] is monotone along almost-everywhere
    inequalities, equal for almost-everywhere equal functions, and zero
    for a function that vanishes almost everywhere. No measurability of
    [f] or [g] is needed.

    Original; Folland, *Real Analysis*, section 2.2 (Proposition 2.16,
    and the discussion of null sets after Theorem 1.9), for the
    statements.

    Contents:
    1. Almost everywhere
    2. Simple functions on null sets
    3. Integrals of almost everywhere related functions

    Layer: Measure.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets Fin.
From Quince.Combinatorics Require Import FiniteType.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra ExtendedReal Measure
  SimpleIntegral SimpleRep Integral.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section AlmostEverywhere.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal).

  (** * 1. Almost everywhere *)

  Record ae (P : X -> Type) : Type := Build_ae {
    ae_null : X -> HProp ;
    ae_measurable : is_measurable ae_null ;
    ae_zero : mu ae_null = 0 ;
    ae_holds : forall x, ~ ae_null x -> P x }.

  Arguments Build_ae {P} ae_null ae_measurable ae_zero ae_holds.
  Arguments ae_null {P} _ _.
  Arguments ae_measurable {P} _.
  Arguments ae_zero {P} _.
  Arguments ae_holds {P} _ _ _.

  Definition ae_of_all `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (P : X -> Type) (h : forall x, P x) : ae P
    := Build_ae ⊥ measurable_bot emeasure_bot (fun x _ => h x).

  Example ae_unit `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    : ae (fun _ => Unit) := ae_of_all _ (fun _ => tt).

  Definition ae_mono (P Q : X -> Type) (h : forall x, P x -> Q x) (a : ae P) : ae Q
    := Build_ae (ae_null a) (ae_measurable a) (ae_zero a) (fun x n => h x (ae_holds a x n)).

  Lemma null_join `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (N M : X -> HProp) (mN : is_measurable N) (mM : is_measurable M)
    (zN : mu N = 0) (zM : mu M = 0)
    : mu (N ⊔ M) = 0.
  Proof.
    apply le_zero_eq. refine (transitivity (emeasure_join_le mu N M mN mM) _).
    rewrite zN, zM, ennreal_plus_zero_l. exact (reflexivity _).
  Qed.

  Definition ae_and `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (P Q : X -> Type) (a : ae P) (b : ae Q) : ae (fun x => P x * Q x)
    := Build_ae (ae_null a ⊔ ae_null b)
         (measurable_join _ _ (ae_measurable a) (ae_measurable b))
         (null_join _ _ (ae_measurable a) (ae_measurable b) (ae_zero a) (ae_zero b))
         (fun x n => (ae_holds a x (fun u => n (tr (inl u))),
                      ae_holds b x (fun v => n (tr (inr v))))).

  (** Finitely many properties that each hold almost everywhere hold
      together almost everywhere; over a finite type, merely, since the
      enumeration is. *)
  Lemma ae_forall_fin `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (m : nat) (P : Fin m -> X -> Type) (h : forall i, ae (P i))
    : ae (fun x => forall i, P i x).
  Proof.
    induction m as [| m IH].
    - exact (ae_of_all _ (fun x i => Empty_rec i)).
    - refine (ae_mono _ _ _ (ae_and _ _ (IH (fun i => P (inl i)) (fun i => h (inl i))) (h (inr tt)))).
      intros x [a b] [i | []]; [exact (a i) | exact b].
  Qed.

  Lemma ae_forall_finite `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    {I : Type} `{Finite I} (P : I -> X -> Type) (h : forall i, ae (P i))
    : merely (ae (fun x => forall i, P i x)).
  Proof.
    pose proof (merely_equiv_fin I) as e. strip_truncations. apply tr.
    refine (ae_mono _ _ _ (ae_forall_fin _ (fun k => P (e^-1 k)) (fun k => h _))).
    intros x a i. exact (transport (fun j => P j x) (eissect e i) (a (e i))).
  Qed.

  (** A property with values in sets holds almost everywhere in a set of
      ways, so choice applies to families of such statements. *)
  Local Definition issig_ae (P : X -> Type) : _ <~> ae P := ltac:(issig).

  Global Instance ishset_ae `{ua : Univalence}
    (P : X -> Type) `{forall x, IsHSet (P x)} : IsHSet (ae P)
    := istrunc_equiv_istrunc _ (issig_ae P).

  Definition ae_eq {Y : Type} (f g : X -> Y) : Type := ae (fun x => f x = g x).

  Definition ae_eq_refl `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    {Y : Type} (f : X -> Y) : ae_eq f f := ae_of_all _ (fun x => idpath).

  Definition ae_eq_sym {Y : Type} (f g : X -> Y) (a : ae_eq f g) : ae_eq g f
    := ae_mono _ _ (fun x e => e^) a.

  Definition ae_eq_trans `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    {Y : Type} (f g h : X -> Y) (a : ae_eq f g) (b : ae_eq g h)
    : ae_eq f h
    := ae_mono _ _ (fun x e => fst e @ snd e) (ae_and _ _ a b).

  (** * 2. Simple functions on null sets *)

  Lemma srep_integral_on_null `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} (l : srep X) (ml : srep_measurable l) (S : X -> HProp)
    (mS : is_measurable S) (z : mu S = 0)
    : srep_integral_on mu S l = 0.
  Proof.
    induction l as [| [c A] l IH]; [reflexivity |].
    destruct ml as [mA ml]. cbn [srep_integral_on]. rewrite (IH ml).
    assert (e : mu (A ⊓ S) = 0).
    { apply le_zero_eq. rewrite <- z.
      exact (emeasure_mono mu _ _ (measurable_meet _ _ mA mS) mS (fun x w => snd w)). }
    rewrite e, ennreal_mult_zero_r. exact (ennreal_plus_zero_l 0).
  Qed.

  (** * 3. Integrals of almost everywhere related functions *)

  Theorem lintegral_ae_le `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (f g : X -> ennreal) (h : ae (fun x => f x ≤ g x))
    : lintegral mu f ≤ lintegral mu g.
  Proof.
    destruct h as [N mN zN hN].
    apply lintegral_le. intros l ml hl.
    pose (l' := srep_restrict (complement N) l).
    pose proof (srep_measurable_restrict (complement N) (measurable_compl _ mN) l ml) as ml'.
    assert (hv : forall x, srep_value l' x ≤ g x).
    { intros x. destruct (LEM (N x) _) as [n | n].
      - unfold l'. rewrite (srep_value_restrict_out (complement N) l x (fun c => c n)).
        exact (zero_le _).
      - unfold l'. rewrite (srep_value_restrict_in (complement N) l x n).
        exact (transitivity (hl x) (hN x n)). }
    refine (transitivity _ (le_lintegral mu g l' ml' hv)).
    pose proof (measurable_meet _ _ measurable_top mN) as mTN.
    pose proof (measurable_meet _ _ measurable_top (measurable_compl _ mN)) as mTC.
    assert (z1 : mu (⊤ ⊓ N) = 0).
    { apply le_zero_eq. rewrite <- zN. exact (emeasure_mono mu _ _ mTN mN (fun x w => snd w)). }
    unfold srep_integral.
    rewrite (srep_integral_split mu l ml ⊤ N measurable_top mN),
      (srep_integral_split mu l' ml' ⊤ N measurable_top mN),
      (srep_integral_on_null l ml _ mTN z1), ennreal_plus_zero_l.
    refine (transitivity _ (transport (fun t => _ ≤ t) (ennreal_plus_comm _ _)
                              (ennreal_le_plus_r _ _))).
    pose proof (srep_le_on mu l l' ml ml' _ mTC 0 0
                  (fun x s => transport (fun t => 0 + srep_value l x ≤ 0 + t)
                                (srep_value_restrict_in (complement N) l x (snd s))^
                                (reflexivity _))) as p.
    rewrite ennreal_mult_zero_l, !ennreal_plus_zero_l in p. exact p.
  Qed.

  Corollary lintegral_ae_eq `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (f g : X -> ennreal) (h : ae_eq f g)
    : lintegral mu f = lintegral mu g.
  Proof.
    apply (antisymmetry (≤)).
    - exact (lintegral_ae_le f g (ae_mono _ _ (fun x e => transport (fun t => f x ≤ t) e
                                                           (reflexivity _)) h)).
    - exact (lintegral_ae_le g f (ae_mono _ _ (fun x e => transport (fun t => t ≤ f x) e
                                                           (reflexivity _)) h)).
  Qed.

  Corollary lintegral_ae_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} (f : X -> ennreal) (h : ae (fun x => f x = 0))
    : lintegral mu f = 0.
  Proof.
    refine (lintegral_ae_eq f (fun _ => 0) h @ _). exact (lintegral_zero mu).
  Qed.

End AlmostEverywhere.

#[global] Arguments Build_ae {X _} mu {P} ae_null ae_measurable ae_zero ae_holds.
#[global] Arguments ae_null {X _ mu P} a _.
#[global] Arguments ae_measurable {X _ mu P} a.
#[global] Arguments ae_zero {X _ mu P} a.
#[global] Arguments ae_holds {X _ mu P} a x _.
