# Backlog

Open work, dated when added. Remove a line when it lands; do not
maintain status columns.

- 2026-10-16: `Dockerfile` and `.github/workflows/verify.yml` were
  written but have not been run; confirm the clean-machine build passes
  (`docker build .`) and that the CI cache key works, then remove this
  line.
- 2026-10-16: Next UniMath batch candidates, by what they unlock:
  `OrderTheory.DCPOs.Examples.IdealCompletion` (745), the last DCPO
  module apart from AlternativeDefinitions, which needs a treatment of
  the universe of ideals (upstream uses propositional resizing);
  `Combinatorics.Lists` (411), `Vectors` (358) and `MoreLists` (441),
  which need a port of `StandardFiniteSets` or a restatement over
  Coq-HoTT's `Fin`; `Combinatorics.CGraph` (287), now over the ported
  `Combinatorics/Graph`; `Combinatorics.WellFoundedRelations` (277),
  heavy on function-extensionality path algebra.
- 2026-10-17: The `PartialOrder` and `DCPO` records of `OrderTheory/`
  were refounded on `Hierarchy/Orders` the same day; the remaining
  restatements of hierarchy laws in `OrderTheory/` are the explicit
  `PreOrder`/`IsHProp` contexts of `DirectedSets`, `Preorders` and
  the `Lub` sections of `DCPOs`, which quantify over the kernel's
  classes rather than `IsPreOrder` and are not duplicates.
- 2026-10-16: `scripts/check_standards.sh` lacks the checks the new
  standards name: duplicate structure definitions, packed carriers in
  records, and a generated `Print Assumptions` table for the
  audited-assumptions measure. (Its kernel-line check, added as a
  warning on 2026-10-17, became an error the same day.)
- 2026-10-17: `R` rests on ten axioms; the Dedekind cuts of section 2
  satisfy all ten under `ExcludedMiddle` and `Univalence`
  (`Numbers/CutsField`, `CutsComplete`), but nothing yet states the
  model as one record matching `Reals/Axioms` and `Reals/Completeness`
  field by field. Add that statement when a consumer needs it.
- 2026-10-18: `Analysis/ExpModel.v` proves that the exponential series
  `exps` satisfies the four axioms of `Analysis/Exp` (`exp_series_model`).
  Retiring those axioms, by defining `exp` as `exps` and the stated
  lemmas from the model, is a separate decision not taken here: it
  changes the trust base of every file that imports `Analysis/Exp` and
  should be made together with the logarithm row of section 5.
- 2026-10-18: `Analysis/LnModel.v` gives the matching model of the two
  `Analysis/Ln` axioms over `exp_series_model` (`ln_series_model`), so
  both stubs now have a model; retiring them remains the decision above.
- 2026-10-18: `linarith` now runs in `Analysis/` and the layers above
  it, and nineteen small inequality lemmas of `Analysis/` use it. The
  inequality chains inside larger proofs there (`Rle_rewrite_l _
  (Rle_rewrite_r _ (Rplus_le_compat ...))` and the like) are still
  written by hand; replace them when a file is next touched. `Reals/`
  may not import `Numbers/`, so `Reals/Inequalities` keeps its proofs.
- 2026-10-18: `Topology/NearestExists` takes countable choice for
  families of sets (the kernel's `HasTrChoice 0 nat`) as a section
  hypothesis, to choose a minimising sequence; `IsComplete` speaks of
  sequences, so some choice is needed with it. Since the nearest point
  is unique, a completeness notion for Cauchy filters or nested closed
  sets of shrinking diameter would give it without choice; consider it
  when section 6's conditional expectation, which inherits the
  hypothesis through `Topology/OrthoProjection`, is built.
  `Measure/LpSpaceComplete` (2026-10-19) takes the same hypothesis to
  pick representatives of a Cauchy sequence in `Lp` and `Linf`, and
  `Measure/L2Hilbert` inherits it for `L²` complete. `Measure/L2Sub` and
  `Measure/CondExpL2` (2026-10-19) inherit it too: the closedness of the
  sub-σ-algebra's classes picks representatives the same way, so a
  choice-free completeness would have to replace both uses.
- 2026-10-19: `Probability/Filtration`'s `stop_le` and `stop_gt` are
  universe polymorphic, and a lemma whose statement mentions them
  without the filtration has its universes minimised to `Set`; using it
  where the measure-theory universe is needed then fails with "no
  subterm matching" or "Unable to unify" (and `~ (tau x <= n)` from `dec`
  is `not@{Set}`, so it must be eta-expanded to `~ stop_le tau n x`).
  `Probability/OptionalStopping` proves its complement identity inline
  for this reason. Pinning the two families to the universe of the
  filtration would let the identity live in `StoppedProcess`.
- 2026-10-19: the product σ-algebra is generated, so its measurable
  subsets quantify over the universe below, and `swap_pair` measurable
  from `Y × X` to `X × Y` puts the source's σ-algebra a universe above
  the target's. A proof that swaps and swaps back (a pushforward along
  the swap and `f ∘ swap`) states `∫ f d(μ × ν)` at a universe instance
  that does not unify with the unswapped one, so its results cannot be
  chained with the unswapped ones. `Measure/Tonelli` therefore takes
  both orders from `Measure/IteratedIntegral` along a pairing
  `g : X -> Y -> Z`, with no swap, and `Measure/Fubini` does the same.
  Separately, a section-level `Let` whose body mentions `lintegral`
  (about forty universe parameters) made each lemma using it take tens
  of seconds to check; a `Local Notation` costs nothing.
- 2026-10-19: map batch requested by Dan Blick, to land as its own
  batch after the broken-table defect in the concept map: add
  reinforcement-learning and deep-learning theory rows. Each row is
  "original, following" the references named, split into sub-nodes
  before work starts, and kept short like its neighbours; Lean and
  Isabelle developments named are for statement shapes only unless a
  batch passes the license gate (Apache-2.0 and BSD are allowed).
  Section 6: Concentration (a), sub-Gaussian variables, Hoeffding's
  lemma and inequality, the union bound; (b), Azuma-Hoeffding over the
  martingale rows and McDiarmid's inequality (Boucheron, Lugosi and
  Massart 2013; Vershynin 2018). Section 14: gradient descent on `R`ⁿ,
  L-smoothness and the descent lemma, O(1/t) for smooth convex, linear
  rates for strongly convex and under Polyak-Łojasiewicz; then SGD,
  rates in expectation and almost-sure convergence through section 15's
  Robbins-Monro rows (Garrigos and Gower, arXiv 2301.11235; Nesterov
  2018); needs section 5's calculus on `R`ⁿ. Section 15, after
  Q-learning (c): tabular TD(0) almost surely, as a corollary of
  Jaakkola, Jordan and Singh; the performance difference lemma (Kakade
  and Langford 2002) and the simulation lemma; sample complexity with a
  generative model by Hoeffding and the union bound, Azar, Munos and
  Kappen (2013) as far target, needs concentration (a); softmax policy
  gradient, the policy gradient theorem (Sutton et al. 2000) and global
  convergence (Agarwal, Kakade, Lee and Mahajan 2021; Mei et al. 2020),
  needs gradient descent; linear TD (Tsitsiklis and Van Roy 1997), i.i.d.
  then Markovian, Zhang arXiv 2511.03618 (Lean) for shapes; general
  reference Agarwal, Jiang, Kakade and Sun, *RL: Theory and Algorithms*.
  New section 20, statistical learning theory (`theories/Learning/`):
  PAC learning of finite classes by ERM, realizable and agnostic
  (Shalev-Shwartz and Ben-David 2014; Tassarotti et al. CPP 2021 for
  measurability); VC dimension, Sauer-Shelah, uniform convergence for
  finite VC dimension; Rademacher complexity, symmetrisation, the bound
  through McDiarmid, Massart's lemma, linear predictors (Sonoda et al.
  arXiv 2503.19605 for shapes), needs concentration (b); online learning
  and bandits, Hedge, explore-then-commit and UCB (Lattimore and
  Szepesvári 2020; LeanBandits for shapes); PAC-Bayes (McAllester 1999)
  as a later row over section 6's KL rows. New section 21, theory of
  deep networks (`theories/DeepLearning/`): feedforward networks over
  section 16's tensor rows, ReLU networks in one dimension exactly the
  continuous piecewise-linear functions and dense on an interval;
  universal approximation by sigmoidal networks on an interval,
  constructively (Costarelli and Spigler, as in the AFP entry
  Sigmoid_Universal_Approximation, BSD, arXiv 2512.03635), several
  variables through Stone-Weierstrass later; depth separation (Telgarsky,
  COLT 2016); generalisation of norm-bounded networks by Rademacher
  complexity (Bartlett and Mendelson 2002; Golowich, Rakhlin and Shamir
  2018); implicit bias of gradient descent on separable logistic
  regression (Soudry et al., JMLR 2018); far targets in one row, Du et
  al. (ICLR 2019) and the neural tangent kernel (Jacot et al. 2018).
  General references: Telgarsky's lecture notes; Bach, *Learning Theory
  from First Principles* (2024). Searches on 2026-10-19 found the Lean
  and Isabelle developments above and none in Rocq.
