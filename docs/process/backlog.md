# Backlog

Open work, dated when added. Remove a line when it lands; do not
maintain status columns. Pitfalls met while proving are in
[pitfalls.md](pitfalls.md), not here.

- 2026-10-22: `Combinatorics/Forests` defines `IsAcyclic` as every
  edge a bridge, Mathlib's `isAcyclic_iff_forall_isBridge` form. Prove
  it equivalent to having no cycle, as Mathlib defines it, over the
  list walks of `Combinatorics/GraphWalks` (since 2026-10-22; a cycle
  is a closed trail of `GraphTrails` with no repeated vertex but its
  ends).
- 2026-10-22: Coq-HoTT's `WildCat/SetoidRewrite` (rewriting with
  2-cells through `Proper` instances) needs `CMorphisms` and
  `CRelationClasses`, which are not on the Stdlib allow-list of
  `docs/standards/imports-and-layers.md`; port it once the owner adds
  `CMorphisms` there, or rewrite it on the kernel's own classes.
- 2026-10-22: `Algebra/AbSESPullbackFiber` leaves out Coq-HoTT
  `AbSES.Pullback`'s four instances (`is0functor_abses'10` to
  `is1functor_abses10`) making sequences a functor of `B` on
  `AbGroup^op`, and `Algebra/AbSESPushoutLaws` leaves out
  `AbSES.Pushout`'s four (`is0functor_abses'01` to
  `is1functor_abses01`) making them a functor of `A`: Quince had no
  wild category of abelian groups and their homomorphisms. Since
  2026-10-22 `Algebra/AlgebraPrecategory`'s `abgroup_precategory` is
  the precategory of abelian groups; the wild category is it through
  `Categories/WildPreCategory`, and the instances can land on it.
  `AbSESPullbackLaws` and `AbSESPushoutLaws` have the laws they
  package.
  The same holds for `AbSES.BaerSum`'s bifunctor instances
  (`is0bifunctor_abses'` to `is1bifunctor_abses`, left out of
  `Algebra/AbSESBaerSum` and `AbSESBaerAssoc`) and `AbSES.Ext`'s
  (`is0bifunctor_ext` to `is1bifunctor_abext`; `Algebra/AbExt` has
  their laws as `ab_ext_pushout_id` to `ab_ext_pushout_pullback`).
- 2026-10-22: `Algebra/OoGroup` leaves out Coq-HoTT's wild-category
  instances on `ooGroup` (they need pointed homotopies as the 2-cells
  of pointed maps, which `Categories/Wild*` does not yet state over
  Quince's classes; `Categories/WildPointed` is the class to land
  them on) and `group_to_oogroup`, 1-groups as ∞-groups, which needs a
  classifying space of Quince's groups; the kernel's
  `Homotopy.ClassifyingSpace` takes Coq-HoTT's `Group`.
- 2026-10-22: `NumberTheory/Wilson`'s `wilson_mod_11` computes `10!`
  modulo `11` by `idpath` and takes over 3 GB to check, the rest of the
  file under 200 MB; a `make verify` at `-j8` beside other builds was
  killed (signal KILL) while compiling it, and passed when rerun.
  Compute it with `vm_compute` or a smaller prime.
- 2026-10-21: measure and probability universes, two traps still
  worked around (known defect S6-16, fixed 2026-10-21, left them). The
  product σ-algebra's `swap_pair` puts the source's σ-algebra a
  universe above the target's, so `Measure/Tonelli` and `Fubini` take
  both orders from `IteratedIntegral` along a pairing with no swap; and
  `Probability/IndependentProduct` keeps `Rabs_Rmax_pos_le` and
  `Rabs_Rmax_neg_le` (`Reals/Parts`' `pos_part_abs` and `neg_part_abs`
  through `Rmax`), since citing `Parts` made `independent_product`'s
  universe constraints stricter; removing them needs the file written
  with `pos_part`/`neg_part` throughout, or the constraint's cause
  found. `Probability/IndependentSelection`, and `IndependentLeaveOut`
  over it, still take `HasTrChoice 0 nat` for Dynkin's theorem at every
  universe; a leave-one-out product by `IndependentBlock`'s route (an
  induction over the maps `h k`, not over new sequences) might remove
  it from `IndependentLeaveOut`.
- 2026-10-18: design note on countable choice (owner decision,
  2026-10-21: no batch). `Topology/NearestExists` takes `HasTrChoice 0
  nat` to choose a minimising sequence; since the nearest point is
  unique, completeness for Cauchy filters or nested closed sets of
  shrinking diameter might give it without choice. The `Lp` classes
  (`Measure/LpSpaceComplete`, `L2Sub`, `CondExpL2` and everything built
  on them) pick representatives and need choice by design.
- 2026-10-20: two planning notes for section 17's universe row ("Glue
  types and a univalent universe"), kept until it is split into
  sub-nodes (owner request). Licata, Orton, Pitts and Spitters show
  that a universe of fibrations cannot be built in the internal
  language of the presheaf topos alone; it needs a step about global
  elements. So the universe row builds the universe on presheaves
  directly, as Hofmann and Streicher's lifting does, rather than from
  Orton and Pitts's axioms. And in the Coq-HoTT foundation the type of
  small sets is a groupoid, not a set, so the lifted universe is not
  directly a presheaf of sets; the universe row's first sub-node
  decides how to handle this, and records the choice.
- 2026-10-21: sections 22 to 30 of the concept map, their reading lists
  under `docs/literature/` and seven layers (`Complex/`, `Functional/`,
  `Differential/`, `Fourier/`, `PDE/`, `Synthetic/`,
  `AnalyticCombinatorics/`) were added at the owner's request, with
  rows appended to sections 5, 6, 7, 11, 12 and 13. Their chapter and
  section numbers not marked † in `docs/literature/` are from memory:
  check each against the work before a file header cites it.
- 2026-10-21: `Probability/CentralLimit` (293 lines) and
  `LindebergBound` (268) pass the 250-line guideline a little, since the
  fix of S6-17 (2026-10-22) shares the one-term bounds in `SteinRow`: `CentralLimit`'s `abs_moment_le` (`E |X| ≤ 1` when
  `E X² = 1`) and `LindebergBound`'s `abs_le_tail` and
  `taylor_remainder_split` are the parts that could move out.
- 2026-10-21: `make verify` runs `dune build -j8`; under a session
  memory cap, after a change to `Hierarchy/Ring`'s imports rebuilt most
  of the library, one compile was killed (`Command got signal KILL`).
  A full `dune build -j3` first, then `make verify`, passed. A `JOBS`
  variable in the Makefile would let a capped session lower it.
  It recurred on 2026-10-22 after `Hierarchy/Monoid` gained a lemma,
  and again that day after `Hierarchy/Group` gained the trivial group,
  and after `Algebra/AbHom` gained two homomorphism lemmas, and after
  `Numbers/Int`'s group instance gained a universe, with the same
  remedy.
