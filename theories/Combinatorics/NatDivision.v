(** Division of natural numbers, whole: a facade that re-exports the
    eight files re-proving Coq-HoTT's Spaces.Nat.Division, for the files
    that used the kernel's module whole. It declares nothing.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Nat.Division; the Coq-HoTT contributors. The parts, in
    upstream's order: NatDivides (divisibility), NatDivMod and
    NatDivModLaws (quotient and remainder), NatDivModCancel (further
    laws), NatGcd (greatest common divisor), NatBezoutLcm (Bezout's
    identity, least common multiple), NatPrime (primes) and NatComposite
    (composites, the fundamental theorem of arithmetic).

    Layer: Combinatorics.
    Dependencies: Combinatorics NatDivides, NatDivMod, NatDivModLaws,
    NatDivModCancel, NatGcd, NatBezoutLcm, NatPrime, NatComposite.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From Quince.Combinatorics Require Export NatDivides NatDivMod NatDivModLaws
  NatDivModCancel NatGcd NatBezoutLcm NatPrime NatComposite.
