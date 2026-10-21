# How much choice the analysis rows need

Excluded middle and choice are hypotheses in Quince, named where used
([../vision.md](../vision.md)). This file says which principle each
classical theorem in the new rows needs, so a session states the right
hypothesis.

- † Bolzano–Weierstrass is equivalent to the limited principle of
  omniscience over Bishop's constructive mathematics (Mandelkern; Ishihara,
  CDMTCS report 229), so its row takes `ExcludedMiddle`.
- † The Baire category theorem for complete metric spaces is equivalent
  to dependent choice over ZF (Blair, 1977; Goldblatt, 1985). The uniform
  boundedness, open mapping and closed graph theorems inherit it.
- † Tychonoff's theorem implies the axiom of choice over ZF (Kelley,
  1950); for Hausdorff spaces it is equivalent to the Boolean prime ideal
  theorem. Finite products need no choice.
- † Hahn–Banach follows from the Boolean prime ideal theorem (Luxemburg,
  1962) and is strictly weaker (Pincus, 1974). For separable spaces,
  dependent choice suffices (Bishop and Bridges).
- † The Kock–Lawvere axiom contradicts excluded middle, so a file that
  assumes it takes neither `ExcludedMiddle` nor a decidable order on its
  line.
- Urysohn's lemma for normal spaces chooses an open set for each dyadic
  rational; for metric spaces distance functions give it with no choice.
  Its row works under propositional resizing, as section 12's general
  topology rows do.
