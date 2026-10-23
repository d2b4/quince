(** Locators for limits. In a constructive ordered field, the limit
    of a Cauchy approximation whose terms have locators has a locator:
    to place [q < r], locate the term at a sixth of [r - q], which is
    within a third of [r - q] of the limit.

    Re-proved from Coq-HoTT Analysis.Locator ([locator_limit]; the
    module names no author). Coq-HoTT's limits are of sequences with a
    modulus of Cauchy convergence; here they are of the Cauchy
    approximations of Numbers/Premetric, in the closeness
    [closeness_cof] of Numbers/ConstructiveReals.

    Layer: Numbers.
    Dependencies: Locator, LocatorArith, Int, Rationals, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsMinMax,
    RationalsConstructive, RationalsTactic, QPos, OfQConstructive,
    ConstructiveReals, Linarith; Hierarchy Operations, Notations,
    Orders, Apartness, Monoid, Group, Ring, ApartRing, Field,
    ConstructiveField, PseudoOrder, PseudoOrderedRing, LatticeOfOrder,
    ConstructiveOrderedField, OrderedRing, OrderedField; HoTT Basics,
    Types.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Group Ring
  ApartRing Field ConstructiveField PseudoOrder PseudoOrderedRing LatticeOfOrder
  ConstructiveOrderedField OrderedRing OrderedField.
From Quince.Numbers Require Import Int Rationals RationalsField RationalsOrder
  RationalsOrderedField RationalsMinMax RationalsConstructive RationalsTactic QPos
  OfQConstructive ConstructiveReals Premetric Linarith Locator LocatorArith.
Local Open Scope hierarchy_scope.

Section Limits.

  Context `{Funext} {F : Type} `{IsConstructiveOrderedField F}.

  (** With [ε] a third of [r - q] and [δ] half of [ε], [x δ] is within
      [ε] of the limit; locate [x δ] at [q + ε < r - ε]. *)
  Definition locator_limit (xs : Approximation F) (ls : forall e, locator (xs e)) (y : F)
    (lim : IsApproxLimit xs y)
    : locator y.
  Proof.
    intros q r p.
    pose (e := qpos_third (qpos_diff q r p)).
    pose (d := qpos_half e).
    destruct (lim d d) as [c1 c2].
    assert (de : (qpos_plus d d).1 = e.1) by exact (ap pr1 (qpos_split2 e))^.
    rewrite de in c1, c2.
    assert (s : q + e.1 < r - e.1).
    { cbn. unfold Q_three. linarith. }
    destruct (ls d _ _ s) as [a | b].
    - left. refine (plus_lt_cancel_r _ _ (cof_of_Q e.1) _).
      rewrite <- cof_of_Q_plus. exact (transitivity a c1).
    - right. refine (transitivity c2 _).
      pose proof (pseudo_plus_lt_r _ _ (cof_of_Q e.1) b) as h.
      rewrite <- cof_of_Q_plus in h.
      assert (eq : r - e.1 + e.1 = r) by q_ring.
      rewrite eq in h. exact h.
  Defined. (* data: the choice is computed with *)

End Limits.

(** At [Q], the constant approximation at [1/2] has the limit [1/2]. *)
Section Examples.

  Context `{Funext}.
  #[local] Existing Instances recip_Q isconstructiveorderedfield_Q.

  Example locator_limit_Q
    : locator (F := Q) (cof_of_Q (frac 1 2 tt))
    := locator_limit (@const_approximation Q _ (ispremetric_cof iscofarchimedean_Q) _)
         (fun _ => locator_of_Q _) _
         (@approx_limit_const Q _ (ispremetric_cof iscofarchimedean_Q) _).

End Examples.
