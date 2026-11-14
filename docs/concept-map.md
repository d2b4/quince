# Concept map

The library's table of contents, written ahead of its content. Each
node is a subject Quince intends to cover, with its state, the
`theories/` directory it lands in, and the sources it draws on. Work is
chosen by walking this map; see
[process/selecting-sources.md](process/selecting-sources.md).

States: **present** (the node's files exist and follow the standards),
**partial** (some files exist), **defect** (files exist but violate a
standard and must be refounded before the node grows), **absent**.
Order within a section is the intended build order; later nodes depend
on earlier ones.

A node whose sources begin with "original" has no upstream proof. Its
statement list comes from the reference it names, which need not be
checked out: a session writes the statements from that reference and
proves them fresh, as the HoTT Book rows of section 2 did. Such a node is
not blocked for want of a checkout.

A row naming FormalML is re-proved: FormalML's proofs are classical and
built on Coquelicot, so a session restates them over Quince's reals and
hierarchy, with `ExcludedMiddle` as a section hypothesis where they need
it. Its license gate and ledger section are done by the first batch
that reads it.

A row's Sources cell names the node's upstream sources and the Quince
files it landed in. It does not list declarations: the files hold them,
and the ledger records each file's origin. Planning reads this map
often, so a row stays short enough to compare with its neighbours. A
Sources cell does not explain how a proof goes; the file header does.
Nor has a row a field for what is proved: the file's header says that,
under the citation check, and the row names the file.
An absent row may end with a link to its hint in [hints/](hints/README.md),
which gives a planning session the statements, a route and the
declarations to reuse. A present row keeps its link only when file
headers cite the hint as their route's record.

The map holds current state only: open defects, open foundation gaps
and each node's state. A fix deletes its defect's entry and a closed gap
its paragraph; what was fixed or closed, a review that found nothing,
and the map's revision history are recorded in commit messages, which
`git log` reads.

Revise the map when a node changes state, not on a schedule: update
the node's row. The batch's commit message records what changed.

## 0. Kernel (imported, not built)

Coq-HoTT `Basics`, `Types`, `Truncations`, `HIT`, `Colimits`,
`Modalities`, `Universes`, `Spaces`. The line is
[standards/kernel.md](standards/kernel.md). Nothing to fill.

## 1–32. The sections, one file each

Each section is one file under [concept-map/](concept-map/), so that the
map grows by small files and a session reads only the section it
works in. Every file follows the states, order and row rules above. The
reading lists of sections 22–32, with proof ideas, are under
[literature/](literature/README.md).

| Section | Directory | File |
| --- | --- | --- |
| 1. Hierarchy | `theories/Hierarchy/` | [01-hierarchy.md](concept-map/01-hierarchy.md) |
| 2. Numbers | `theories/Numbers/` | [02-numbers.md](concept-map/02-numbers.md) |
| 3. Order theory and domains | `theories/OrderTheory/` | [03-order-theory.md](concept-map/03-order-theory.md) |
| 4. Combinatorics | `theories/Combinatorics/` | [04-combinatorics.md](concept-map/04-combinatorics.md) |
| 5. Analysis | `theories/Analysis/` | [05-analysis.md](concept-map/05-analysis.md) |
| 6. Probability and statistics | `theories/StatsBook/` | [06-probability.md](concept-map/06-probability.md) |
| 7. Category theory | `theories/Categories/` | [07-category-theory.md](concept-map/07-category-theory.md) |
| 8. Experiments | `theories/Experiments/` | [08-experiments.md](concept-map/08-experiments.md) |
| 9. Algebra | `theories/Algebra/` | [09-algebra.md](concept-map/09-algebra.md) |
| 10. Number theory | `theories/NumberTheory/` | [10-number-theory.md](concept-map/10-number-theory.md) |
| 11. Linear algebra | `theories/LinearAlgebra/` | [11-linear-algebra.md](concept-map/11-linear-algebra.md) |
| 12. Topology and metric spaces | `theories/Topology/` | [12-topology.md](concept-map/12-topology.md) |
| 13. Measure theory | `theories/Measure/` | [13-measure-theory.md](concept-map/13-measure-theory.md) |
| 14. Optimisation | `theories/Optimization/` | [14-optimisation.md](concept-map/14-optimisation.md) |
| 15. Markov decision processes and reinforcement learning | `theories/MDP/` | [15-mdp.md](concept-map/15-mdp.md) |
| 16. Multilinear algebra and tensors | `theories/Tensor/` | [16-tensors.md](concept-map/16-tensors.md) |
| 17. Rewriting and the metatheory of dependent type theory | `theories/TypeTheory/` | [17-type-theory.md](concept-map/17-type-theory.md) |
| 18. Computational complexity | `theories/Complexity/` | [18-complexity.md](concept-map/18-complexity.md) |
| 19. Categorical logic and proof theory | `theories/Logic/` | [19-logic.md](concept-map/19-logic.md) |
| 20. Statistical learning theory | `theories/Learning/` | [20-learning.md](concept-map/20-learning.md) |
| 21. Theory of deep networks | `theories/DeepLearning/` | [21-deep-networks.md](concept-map/21-deep-networks.md) |
| 22. Mathematical statistics | `theories/Statistics/` | [22-statistics.md](concept-map/22-statistics.md) |
| 23. Differential calculus in normed spaces | `theories/Differential/` | [23-differential-calculus.md](concept-map/23-differential-calculus.md) |
| 24. Calculus on manifolds | `theories/Differential/` | [24-manifolds.md](concept-map/24-manifolds.md) |
| 25. Complex analysis | `theories/Complex/` | [25-complex-analysis.md](concept-map/25-complex-analysis.md) |
| 26. Fourier and harmonic analysis | `theories/Fourier/` | [26-fourier.md](concept-map/26-fourier.md) |
| 27. Functional analysis and operator theory | `theories/Functional/` | [27-functional-analysis.md](concept-map/27-functional-analysis.md) |
| 28. Partial differential equations | `theories/PDE/` | [28-pde.md](concept-map/28-pde.md) |
| 29. Synthetic and categorical differential geometry | `theories/Synthetic/` | [29-synthetic-differential-geometry.md](concept-map/29-synthetic-differential-geometry.md) |
| 30. Analytic combinatorics | `theories/AnalyticCombinatorics/` | [30-analytic-combinatorics.md](concept-map/30-analytic-combinatorics.md) |
| 31. Synthetic homotopy theory | `theories/SyntheticHomotopy/` | [31-synthetic-homotopy.md](concept-map/31-synthetic-homotopy.md) |
| 32. Coq-HoTT outside the closed core | by subject, under `theories/` | [32-coq-hott-outside-core.md](concept-map/32-coq-hott-outside-core.md) |

## Open foundation gaps, taken after defects and before new nodes

## Known defects, in the order the process takes them

IDs are stable ([reviewing.md](process/reviewing.md)).

**S9-9.** `Algebra/OrderProduct`'s order lemmas for a finite abelian group are
special cases of `CommuteOrder` and `MonoidOrder`, which came later and work in any
(commutative) monoid. `OrderProduct.pow_unit_mul_l` (`zʲ = e → z^(m j) = e`) is
`MonoidOrder.pow_unit_mul` with the arguments renamed; `elem_order_op_prime`
(`p ∤ ord x`, `ord y = pᵏ` give `ord (x y) = ord x · pᵏ`) is
`CommuteOrder.isorderof_op_coprime` with coprimality from the prime power; and
`common_order` (some `c` with `ord a | ord c` and `ord b | ord c`), with its steps
`common_order_le` and `common_order_step`, is `CommuteOrder.common_multiple_order`
read through `isorderof_elem_order`, and copies the induction of
`common_multiple_order_step`. What it costs: two proofs of the same induction,
and a third order lemma about products is easy to add in either file. Builds on it:
`CommuteOrder` imports `OrderProduct` (for `prime_pow_cancel`, `prime_split`,
`prime_split_lt`); `CyclicUnits` and `DomainCyclic` use `exponent_element` and
`pow_exponent_element`, whose statements stay. Fix, in one batch: move the three
prime lemmas to `Combinatorics/` (beside `NatPrime` or `NatCoprime`), make
`OrderProduct` import `CommuteOrder` and `MonoidOrder`, derive `common_order` from
`common_multiple_order`, and delete `pow_unit_mul_l`, `pow_op_unit_l`,
`elem_order_op_prime`, `common_order_le` and `common_order_step`, none used outside
`OrderProduct`.

**S9-10.** `Algebra/SecondIsomorphism` is the normal case of
`NormaliserSecondIso`, with the same proof. `NormaliserSecondIso.second_iso_normalising`
assumes only that `H` normalises `N` and takes any subgroup `K` with the elements of
`products H N`; `SecondIsomorphism.second_isomorphism` is the case `K := products H N`
with `N` normal, and its proof is line for line the other's. The two `Global Instance`s
`issubgroup_products_normalising` and `SecondIsomorphism.issubgroup_products` are
for the same predicate, and `FactorSecondIso.second_factor_isequiv` repeats the
surjective-and-embedding proof a third time over subgroups as maps to `Bool`. What it
costs: three proofs to keep in step, and two instances for one predicate, which
instance search may pick either way. Builds on it: `FactorSecondIso`,
`CommutatorSubgroup`, `FactorAnyGroup` and `UASecondIso` import
`SecondIsomorphism`; `NormaliserSecondIso` imports it for `products`. Fix, in one
batch: move `products`, `products_in` and the instance into `NormaliserSecondIso`
(or `Normaliser`), make `SecondIsomorphism` import it and state `issubgroup_products`,
`isnormal_restrict` and `second_isomorphism` as instances of the normaliser form,
and, if it fits, derive `second_factor_isequiv` from it too.

**S9-11.** `Algebra/CyclicUnits.units_cyclic` (the units of a finite decidable
field form a cyclic group) is a special case of `DomainCyclic.domain_units_cyclic`
(the units of an integral domain, when finite), which `Field.isintegraldomain_isdecfield`
and `CyclicUnits.finite_units` supply; `CyclicUnits.unit_root` and `units_power`
repeat `DomainCyclic.embedded_root` and `embedded_power`, as `DomainCyclic`'s header
says it reuses the proof. What it costs: two copies of the counting argument.
Builds on it: `DomainCyclic` imports `CyclicUnits` (for `pow_minus_one` and
`pow_list`); `EulerCriterion` and `NumberTheory/PrimitiveRoot` use `units_cyclic`
and `field_generator`, whose statements stay. Fix, in one batch: move
`pow_minus_one` and `pow_list` (`CyclicUnits` sections 1–2) to a file both can
import, make `CyclicUnits` import `DomainCyclic`, derive `units_cyclic` from
`domain_units_cyclic`, and delete `unit_root` and `units_power`.

**S9-12.** The permutation of composition factors up to isomorphism is defined
three times, and the isomorphism of factors twice. `JordanHolderAnyGroup.PermFactorAny`
and `permfactor_of_permiso_any` are constructor for constructor
`FactorSecondIso.PermFactor` and `permfactor_of_permiso`, and both repeat the
shape of `CompositionSeries.PermIso` with another relation;
`FactorAnyGroup.FactorIsoAny` with `factoriso_refl_any`, `_symm_any`, `_trans_any`
has the text of `SubgroupFactor.FactorIso` and its three lemmas, over `SG` for `SB`.
What it costs: a fourth Jordan–Hölder variant (modules, (c5)) would copy them
again. Builds on it: `JordanHolderGroup` and `JordanHolderAnyGroup` state their
theorems with them. Fix, in one batch: in `CompositionSeries`, define the
permutation of lists up to any relation `R` with a lemma mapping it along
`R → R'`, make `PermIso`, `PermFactor` and `PermFactorAny` instances, and define
one factor-isomorphism relation over a normality relation and a factor map, with
its reflexivity, symmetry and transitivity, of which `FactorIso` and
`FactorIsoAny` are instances.

**S9-13.** `Algebra/SimpleModule`'s `qm_class_merely_surj` (`merely {m & cls m = q}`)
and `qm_class_path` (`cls m = cls m' → N (-m + m')`) restate
`QuotientGroup.issurj_qclass` and `QuotientGroup.qclass_path_coset` at `op := plus`,
since `coset N x y` is `N (op (inv x) y)`. What it costs: little, two lemmas only
`SimpleModule` uses; but a module file that misses the group lemmas proves them a
third time. Builds on it: nothing outside `SimpleModule`. Fix, in a small batch
(it may ride with S9-14): use the `QuotientGroup` lemmas at their use sites and
delete the two.

**S9-14.** `Algebra/CommuteOrder.pow_op_commute` (`x y = y x` gives
`(x y)ⁿ = xⁿ yⁿ` in any monoid) generalises `Hierarchy/Power.npow_mult_distrib`,
stated for a commutative monoid, and its helpers `commute_pow_r` and `commute_pow`
are about powers, not orders. What it costs: a session wanting the commuting form
looks in `Power` and does not find it. Builds on it: `npow_mult_distrib`'s users
keep its statement. Fix, in a small batch: move `commute_pow_r`, `commute_pow` and
`pow_op_commute` to `Hierarchy/Power` (its `Mult`/`One` classes against `CommuteOrder`'s
`op` and `e` may need a restatement there) and derive `npow_mult_distrib` from them.
