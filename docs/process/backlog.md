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
  `Combinatorics.Lists` (411), `OrderTheory.DCPOs.Examples.BinaryProducts`
  (939, needed before Exponentials and the rest of LeastFixpoint),
  `OrderTheory.DCPOs.Core.ScottTopology` (491, unlocks ScottContinuous
  sections 8-9), `OrderTheory.DCPOs.Basis.Basis` (620, unlocks the
  basis sections of the Unit and Discrete examples).
