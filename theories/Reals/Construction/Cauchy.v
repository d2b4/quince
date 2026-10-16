(** Cauchy completion of the rationals — work in progress.

    Status: Q is constructed as FracField.F(NatPair.Z(nat)) with
    IsDecField and DecidablePaths. To proceed with the Cauchy
    completion, we need:

    1. ORDER ON Q: FracField does not provide Le/Lt instances.
       We must define Fle/Flt on the quotient, prove they form
       a FullPseudoSemiRingOrder, and register Q as satisfying
       the Rationals typeclass.

    2. PREMETRIC ON Q: Once Q has order, instantiate Q_close
       (premetric.v provides this for any Rationals Q) and prove
       PreMetric Q.

    3. CAUCHY COMPLETION: Define R := a separated/completed version
       of Approximation Q. The premetric framework provides limits,
       uniqueness, and Lipschitz extension infrastructure.

    4. RING OPERATIONS: Lift +, *, -, / from Q to R via Lipschitz
       extension (map2 from premetric.v).

    5. ORDERED FIELD: Prove R is a complete Archimedean ordered field.

    The blocking step is (1): defining order on FracField.F.
    This requires:
    - Define Fle (a,b) (c,d) := a*d <= c*b (when b,d > 0)
    - Prove this respects the quotient equivalence
    - Prove FullPseudoSemiRingOrder
    - This is ~200-400 lines of work, referencing NatPair's Zle
      construction as a pattern.

    Reference: submodules/coq-hott/theories/Classes/implementations/
    natpair_integers.v lines 492-700 (Zle, Zlt, order proofs).

    License: MIT (this repository's LICENSE). Original; the plan follows
    Coq-HoTT's natpair_integers.v and premetric.v (BSD 2-clause, notice
    kept in docs/sources/licenses/Coq-HoTT.md). *)

From HoTT Require Import Basics Types HIT.quotient.
From HoTT.Classes Require Import interfaces.canonical_names.
From HoTT.Classes Require Import interfaces.abstract_algebra.
From HoTT.Classes Require Import interfaces.orders.
From HoTT.Classes Require Import theory.premetric.
From HoTT.Classes.implementations Require Import peano_naturals.
From HoTT.Classes.implementations Require Import natpair_integers.
From HoTT.Classes.implementations Require Import field_of_fractions.
From Quince.Reals.Construction Require Import Rationals.

Section CauchyReals.
Context `{Funext} `{Univalence}.

(** Step 1 placeholder: order on Q.
    TODO: Define Fle, Flt on FracField.F Z that respect the quotient. *)

(** Step 2 placeholder: premetric on Q.
    Once order exists, Q_close and PreMetric Q follow from premetric.v. *)

(** Step 3 placeholder: R as Cauchy completion.
    R := Approximation Q (with Separated quotient from PreMetric). *)

End CauchyReals.
