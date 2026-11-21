(** Division of natural numbers, whole: a facade that re-exports the
    files re-proving Coq-HoTT's Spaces.Nat.Division. It declares
    nothing.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Nat.Division; the Coq-HoTT contributors. The parts, in
    upstream's order: NatDivides (divisibility), NatDivMod and
    NatDivModLaws (quotient and remainder), NatDivModCancel (further
    laws), NatGcd (greatest common divisor), NatBezoutLcm (Bezout's
    identity, least common multiple), NatPrime (primes) and NatComposite
    (composites, the fundamental theorem of arithmetic).

    Layer: Combinatorics.

    Provenance: Coq-HoTT; module HoTT.Spaces.Nat.Division (whole,
    re-exported); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 0 upstream
    lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From Quince.Combinatorics Require Export NatDivides NatDivMod NatDivModLaws
  NatDivModCancel NatGcd NatBezoutLcm NatPrime NatComposite.
