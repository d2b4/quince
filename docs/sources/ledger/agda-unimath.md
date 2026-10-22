# agda-unimath

- Upstream: <https://github.com/UniMath/agda-unimath>
- License: MIT, `LICENSE.md` in the repository, read 2026-10-22 at the
  commit below; kept verbatim in `docs/sources/licenses/agda-unimath.md`.
  It permits derivative work; the one obligation is that the copyright
  and permission notice accompany copies and substantial portions. No
  share-alike, no `NOTICE` file. Adapted files are MIT, each header
  naming the notice file and the upstream modules and authors.
- Commit the first port read from: `75518656f287c203b41cb7f71df46e02b987a084`
  (2026-10-18).
- Route: the Agda proofs are read for statements and proof plans and
  written onto Quince's hierarchy and the kernel's notions
  (`IsSurjection`, `HProp`, `merely`); a decidable subtype is a map to
  `Bool`.

| agda-unimath module | Quince file | Upstream lines | Port kind |
| --- | --- | --- | --- |
| foundation.lawveres-fixed-point-theorem, foundation.cantors-theorem, set-theory.cantors-diagonal-argument | `theories/Combinatorics/Cantor.v` | 65, 223, 195 | adapted (restated: double-negation density as `IsNotNotDense`, Lawvere's theorem also for dense maps; the decidable, double-negation-stable and De Morgan subtype variants become the one `A → Bool` case; the diagonal endomap by case analysis, without upstream's computation lemmas) |
