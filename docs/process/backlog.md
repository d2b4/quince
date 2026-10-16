# Backlog

Open work, dated when added. Remove a line when it lands; do not
maintain status columns.

- 2026-10-16: `Dockerfile` and `.github/workflows/verify.yml` were
  written but have not been run; confirm the clean-machine build passes
  (`docker build .`) and that the CI cache key works, then remove this
  line.
- 2026-10-16: `theories/Reals/Construction/QOrder.v` leaves two
  quotient-respect proofs as axioms; the rationals' order is the
  blocker for a constructive `R`.
- 2026-10-16: Foundation gaps that block further StatProofBook ports:
  finite sums over lists, `ln`/`exp`/`sqrt`/`pow` as axiomatic stubs.
- 2026-10-16: Port the remaining StatProofBook ring/field proofs (about
  85 Stdlib proofs kept outside the repository, judged mechanical by the
  original experiment).
- 2026-10-16: Next UniMath batch candidates, by what they unlock:
  `OrderTheory.DCPOs.Basis.Continuous` (541) then `Basis.Basis` (620),
  which unlock the basis sections of the Unit, Discrete and
  BinaryProducts examples, ScottTopology section 6, and the
  continuous-DCPO parts of IntrinsicApartness; `OrderTheory.DCPOs.Examples.Sums`
  (442) and `BinarySums` (755); `OrderTheory.DCPOs.FixpointTheorems.Pataraia`
  (295); `Combinatorics.Lists` (411) now that Maybe and DecSet are in.
